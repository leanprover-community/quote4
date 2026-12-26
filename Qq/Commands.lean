module

public import Qq.Macro
public meta import Lean.Meta.Eval

public section
/-!
# `run_tacq` and `by_elabq`

This file provides Qq analogues to `by_elab` and `run_tac`.
-/

namespace Qq
open Lean Meta Elab Tactic

/--
Build a let expression, similarly to `mkLetFVars`.
The array of `values` will be assigned to the current local context,
which is expected to consist of `cdecl`s.
-/
private meta def mkLetFVarsFromValues (values : Array Expr) (body : Expr) : MetaM Expr := do
  let ctx ← getLCtx
  let ctxLet := ctx.foldl (init := LocalContext.empty) fun part decl =>
    part.addDecl (.ldecl decl.index decl.fvarId decl.userName
      decl.type values[decl.index]! false decl.kind)
  let fvars : Array Expr := ctx.foldl (init := #[]) fun part decl =>
    part.push (.fvar decl.fvarId)
  withLCtx ctxLet #[] <| mkLetFVars fvars body

/--
A local declaration that `dropMVarDecls` omitted from the quoted context
because it cannot be quoted.
-/
private meta structure OmittedDecl where
  userName : Name
  /-- The instantiated type or let-value that contains the unassigned metavariables. -/
  bad : Expr
  /-- `true` if `bad` is the let-value, `false` if it is the type. -/
  isLetValue : Bool

/--
Drop declarations whose types or values contain unassigned metavariables. Such
declarations cannot be quoted, and skipping them is preferable to failing the
whole command when they are not used by the quoted code. Also returns the omitted
declarations, so that referencing one of them can be reported with a useful error
(see `matchOmittedDeclUse?`).
-/
private meta def dropMVarDecls (lctx : LocalContext) : MetaM (LocalContext × Array OmittedDecl) := do
  let mut result := LocalContext.empty
  let mut omitted := #[]
  for decl in lctx do
    -- `Impl.quoteLCtx` skips non-`default` declarations, so those are never "omitted" here.
    if decl.kind != .default then
      result := result.addDecl decl
      continue
    let type ← instantiateMVars decl.type
    let mut decl := decl.setType type
    let mut omit? : Option OmittedDecl := none
    if decl.isLet then
      let value ← instantiateMVars decl.value
      decl := decl.setValue value
      if value.hasMVar then
        omit? := some { userName := decl.userName, bad := value, isLetValue := true }
    if type.hasMVar then
      omit? := some { userName := decl.userName, bad := type, isLetValue := false }
    match omit? with
    | some d => omitted := omitted.push d
    | none => result := result.addDecl decl
  return (result, omitted)

/--
If `msg` is an "unknown identifier" error naming one of the omitted declarations, return it.
Antiquotations `$h` reference the declaration under the name `«$h»` (see `addDollar`).
-/
private meta partial def matchOmittedDeclUse? [Monad m] [MonadLiftT BaseIO m]
    (omitted : Array OmittedDecl) (msg : MessageData) : m (Option OmittedDecl) := do
  unless msg.hasTag (· == unknownIdentifierMessageTag) do return none
  let text ← liftM (msg.toString : BaseIO String)
  return omitted.find? fun d =>
    text.contains s!"`{d.userName}`" || text.contains s!"`{Impl.addDollar d.userName}`"

/--
Scan `msgs` for an "unknown identifier" error naming one of the omitted declarations.
-/
private meta partial def findOmittedDeclUse? [Monad m] [MonadLiftT BaseIO m]
    (omitted : Array OmittedDecl) (msgs : List Message) : m (Option OmittedDecl) := do
  for msg in msgs do
    if msg.severity == .error then
      if let some d ← matchOmittedDeclUse? omitted msg.data then
        return some d
  return none

/--
Report that the omitted declaration `d` cannot be used in the quoted code: it was dropped
from the quoted context because its type or let-value contains unassigned metavariables.
-/
private meta def throwOmittedDeclUse [Monad m] [MonadLiftT MetaM m] [MonadError m]
    [MonadWithOptions m] (d : OmittedDecl) : m α := do
  let kind := if d.isLetValue then "let-value" else "type"
  -- Print metavariables as `?_`; their internal names are meaningless here.
  let bad ← withOptions (·.set `pp.mvars false) <| liftM (ppExpr d.bad : MetaM _)
  throwError m!"cannot use the local variable `{d.userName}` here: its {kind} contains unassigned metavariables, so it was omitted from the quoted context:{indentD bad}\nGeneralize the metavariables before the quotation, or clear `{d.userName}` from the context."

/--
`by_elabq` is the Qq analogue to `by_elab` which allows executing arbitrary `TermElabM` code in
place of a term. In contrast to `by_elab`, the local context can be directly accessed as quoted
expressions and the return type is Q-annotated.
Example:
```
def f (x : Prop) [Decidable x] : Int :=
  by_elabq
    Lean.logInfo x
    Lean.logInfo x.ty
    return q(if $x then 2 else 3)
```
See also: `run_tacq`.
-/
scoped
elab "by_elabq" e:doSeq : term <= expectedType => do
  let (lctx, omitted) ← dropMVarDecls (← getLCtx)
  let levelNames := (← Term.getLevelNames).reverse -- these are backwards!
  let (quotedCtx, assignments, quotedGoal) ← liftMetaM <| StateT.run'
        (s := { mayPostpone := false }) do
    let (quotedCtx, assignments) ← Impl.quoteLCtx lctx levelNames
    let expectedType ← instantiateMVars expectedType
    let quotedGoal : Q(Type) ←
      if expectedType.hasMVar then pure q(TermElabM Expr)
      else
        let expectedTypeQ : Q(Expr) ← Qq.Impl.quoteExpr expectedType
        pure <| q(TermElabM (Quoted $expectedTypeQ))
    return (quotedCtx, assignments, quotedGoal)
  let msgCount₀ := (← Core.getMessageLog).toList.length
  try
    let codeExpr : Expr ← withLCtx quotedCtx #[] do
      let body ← Term.elabTermEnsuringType (← `(do $e)) quotedGoal
      Term.synthesizeSyntheticMVarsNoPostponing
      let body ← instantiateMVars body
      if (← Term.logUnassignedUsingErrorInfos (← getMVars body)) then throwAbortTerm
      mkLetFVarsFromValues assignments body
    -- Using a declaration that was omitted by `dropMVarDecls` fails with a plain
    -- "unknown identifier" error, which elaboration may recover from silently;
    -- explain the real cause instead.
    if let some d ← findOmittedDeclUse? omitted ((← Core.getMessageLog).toList.drop msgCount₀) then
      throwOmittedDeclUse d
    let code ← unsafe evalExpr (TermElabM Expr) q(TermElabM Expr) codeExpr
    code
  catch ex =>
    -- Same as above, for the case where the error is thrown rather than logged.
    if let some d ← matchOmittedDeclUse? omitted ex.toMessageData then
      throwOmittedDeclUse d
    else if let some d ← findOmittedDeclUse? omitted ((← Core.getMessageLog).toList.drop msgCount₀) then
      throwOmittedDeclUse d
    else
      throw ex

/--
`run_tacq` is the Qq analogue to `run_tac` which allows executing arbitrary `TacticM` code.
In contrast to `run_tac`, the local context of the main goal can be directly accessed as quoted
expressions. Optionally, the annotated goal can also be saved using the syntax `run_tacq $g =>`.
Example:
```
example (a b : Nat) (h : a = b) : True := by
  run_tacq goal =>
    let p : Q(Prop) := q($a = $b)
    let t ← Lean.Meta.inferType h
    Lean.logInfo p
    Lean.logInfo <| toString (← Lean.Meta.isDefEq t p)
    Lean.logInfo <| toString (← Lean.Meta.isDefEq h.ty p)
    Lean.logInfo goal
    Lean.logInfo goal.ty
  trivial
```
See also: `by_elabq`.
-/
scoped syntax "run_tacq" (atomic(ident "=>"))? doSeq : tactic

elab_rules : tactic
| `(tactic| run_tacq $[$gi:ident =>]? $seq:doSeq) => do
  let goal ← try
    getMainGoal
  catch _ =>
    throwError "no open goal, run_tacq requires main goal"
  goal.withContext do
    let (lctx, omitted) ← dropMVarDecls (← getLCtx)
    let levelNames := (← Term.getLevelNames).reverse -- these are backwards!
    let target ← instantiateMVars (← goal.getType)
    let (quotedCtx, assignments, goalInfo?) ← liftMetaM <| StateT.run'
          (s := { mayPostpone := false }) do
      let (quotedCtx, assignments) ← Impl.quoteLCtx lctx levelNames
      match gi with
      | none => return (quotedCtx, assignments, none)
      | some goalName =>
        let quotedTarget : Q(Expr) ← Qq.Impl.quoteExpr target
        let goalFid ← mkFreshFVarId
        let quotedCtx := quotedCtx.mkLocalDecl goalFid goalName.getId
          q(Quoted $quotedTarget) .default
        let assignments := assignments.push (toExpr (Expr.mvar goal))
        return (quotedCtx, assignments, some (goalName, goalFid))
    let msgCount₀ := (← Core.getMessageLog).toList.length
    try
      let codeExpr : Expr ← withLCtx quotedCtx #[] do
        if let .some (goalName, goalFid) := goalInfo? then
          discard <| Term.addTermInfo' (isBinder := true) goalName (Expr.fvar goalFid)
        let body ← Term.elabTermEnsuringType (← `(discard do $seq)) q(TacticM Unit)
        Term.synthesizeSyntheticMVarsNoPostponing
        let body ← instantiateMVars body
        if (← Term.logUnassignedUsingErrorInfos (← getMVars body)) then throwAbortTerm
        mkLetFVarsFromValues assignments body
      -- Using a declaration that was omitted by `dropMVarDecls` fails with a plain
      -- "unknown identifier" error, which elaboration may recover from silently;
      -- explain the real cause instead.
      if let some d ← findOmittedDeclUse? omitted ((← Core.getMessageLog).toList.drop msgCount₀) then
        throwOmittedDeclUse d
      let code ← unsafe evalExpr (TacticM Unit) q(TacticM Unit) codeExpr
      code
    catch ex =>
      -- Same as above, for the case where the error is thrown rather than logged.
      if let some d ← matchOmittedDeclUse? omitted ex.toMessageData then
        throwOmittedDeclUse d
      else if let some d ← findOmittedDeclUse? omitted ((← Core.getMessageLog).toList.drop msgCount₀) then
        throwOmittedDeclUse d
      else
        throw ex

end Qq
