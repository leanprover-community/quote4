module

public meta import Qq.ForLean.ReduceEval
public meta import Qq.ForLean.ToExpr
public meta import Qq.Typ
public meta import Lean.Meta.CollectFVars
public meta import Lean.Meta.Tactic.FVarSubst
meta import Std.Data.HashMap.AdditionalOperations
public meta import Lean.Elab.SyntheticMVars

public section
/-!
# The `q( )` and `Q( )` macros

This file provides the main feature of `Qq`; the `q( )` and `Q( )` macros,
which are available with `open scoped Qq`.
-/

open Lean Meta

namespace Qq

namespace Impl

meta inductive ExprBackSubstResult
  | quoted (e : Expr)
  | unquoted (e : Expr)

inductive MVarSynth
  | term (quotedType : Expr) (unquotedMVar : MVarId) --> Quoted.unsafeMk _ _
  | type (unquotedMVar : MVarId) --> Quoted _
  | level (unquotedMVar : LMVarId) --> Level

meta structure UnquoteState where
  /--
  Quoted mvars in the outside lctx (of type `Level`, `Quoted _`, or `Type`).
  The outside mvars can also be of the form `?m x y z`.
  -/
  mvars : List (Expr × MVarSynth) := []

  /-- Maps quoted expressions (of type Level) in the old context to level parameter names in the new context -/
  levelSubst : Std.HashMap Expr Level := {}

  /-- Maps quoted expressions (of type Expr) in the old context to expressions in the new context -/
  exprSubst : Std.HashMap Expr Expr := {}

  /-- Renamings of outer locals that keep their original types inside `ToExpr` arguments.
  In particular, an outer `x : Q(Nat)` here still denotes an expression of type `Q(Nat)`. -/
  copiedSubst : FVarSubst := {}

  /-- New unquoted local context -/
  unquoted := LocalContext.empty

  /-- Maps free variables in the new context to expressions in the old context (of type Expr) -/
  exprBackSubst : Std.HashMap Expr ExprBackSubstResult := {}

  /-- Maps free variables in the new context to levels in the old context (of type Level) -/
  levelBackSubst : Std.HashMap Level Expr := {}

  /-- New free variables in the new context that were newly introduced for irreducible expressions. -/
  abstractedFVars : Array FVarId := #[]

  levelNames : List Name := []

  mayPostpone : Bool

abbrev UnquoteM := StateT UnquoteState MetaM

abbrev QuoteM := ReaderT UnquoteState MetaM

meta instance : MonadLift QuoteM UnquoteM where
  monadLift k := do k (← get)

meta def determineLocalInstances (lctx : LocalContext)
    (isCandidate : LocalDecl → Bool := fun _ => true) : MetaM LocalInstances :=
  withLCtx lctx #[] do
    let mut localInsts : LocalInstances := {}
    for ldecl in lctx do
      unless isCandidate ldecl do continue
      match (← isClass? ldecl.type) with
        | some c => localInsts := localInsts.push { className := c, fvar := ldecl.toExpr }
        | none => pure ()
    pure localInsts

/-- Dependencies copied solely to keep `ToExpr` values well-scoped have no
back-substitution. Anonymous instance binders do, even when marked as implementation details. -/
meta def UnquoteState.localInstances (s : UnquoteState) : MetaM LocalInstances :=
  determineLocalInstances s.unquoted fun d => s.exprBackSubst.contains d.toExpr

meta def withUnquotedLCtx [MonadControlT MetaM m] [Monad m] [MonadLiftT QuoteM m] (k : m α) : m α := do
  let s ← (read : QuoteM _)
  withLCtx s.unquoted (← (s.localInstances : QuoteM _)) k

open Name in
meta def addDollar : Name → Name
  | anonymous => str anonymous "$"
  | str anonymous s => str anonymous ("$" ++ s)
  | str n s => str (addDollar n) s
  | num n i => num (addDollar n) i

open Name in
meta def removeDollar : Name → Option Name
  | anonymous => none
  | str anonymous "$" => some anonymous
  | str anonymous s =>
    if s.startsWith "$" then str anonymous (s.drop 1).copy else none
  | str n s => (removeDollar n).map (str . s)
  | num n i => (removeDollar n).map (num . i)

open Name in
meta def stripDollars : Name → Name
  | anonymous => anonymous
  | str n "$" => stripDollars n
  | str anonymous s =>
    let s := s.dropWhile '$'
    if s.isEmpty then anonymous else str anonymous s.copy
  | str n s => str (stripDollars n) s
  | num n i => num (stripDollars n) i

meta def addSyntaxDollar : Syntax → Syntax
  | .ident info rawVal            val  preresolved =>
    .ident info rawVal (addDollar val) preresolved
  | stx => panic! s!"addSyntaxDollar {stx}"

meta def mkAbstractedLevelName (e : Expr) : MetaM Name :=
  return e.getAppFn.constName?.getD `udummy ++ (← mkFreshId)

meta def isAssignablePattern (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars (← whnf e)
  let .mvar mvarId := e.getAppFn | return false
  unless ← mvarId.isAssignable do return false
  if (← mvarId.getKind) matches .synthetic then return false
  return e.getAppArgs.all (·.isFVar) && e.getAppArgs.allDiff

meta def isBad (e : Expr) : Bool := Id.run do
  if let .const (.str _ "rec") _ := e.getAppFn then
    return true
  return false

-- https://leanprover.zulipchat.com/#narrow/stream/270676-lean4/topic/How.20to.20WHNF.20without.20exposing.20recursors.3F/near/249743042
meta partial def whnf (e : Expr) (e0 : Expr := e) : MetaM Expr := do
  let e ← whnfCore e
  let e0 := if isBad e then e0 else e
  match ← unfoldDefinition? e with
    | some e => whnf e (if isBad e then e0 else e)
    | none => pure e0

meta def whnfR (e : Expr) : MetaM Expr :=
  withReducible (whnf e)

mutual

meta partial def unquoteLevel (e : Expr) : UnquoteM Level := do
  let e ← whnf e
  if let some l := (← get).levelSubst[e]? then
    return l
  if e.isAppOfArity ``Level.zero 0 then pure .zero
  else if e.isAppOfArity ``Level.succ 1 then return .succ (← unquoteLevel (e.getArg! 0))
  else if e.isAppOfArity ``Level.max 2 then return .max (← unquoteLevel (e.getArg! 0)) (← unquoteLevel (e.getArg! 1))
  else if e.isAppOfArity ``Level.imax 2 then return .imax (← unquoteLevel (e.getArg! 0)) (← unquoteLevel (e.getArg! 1))
  else if e.isAppOfArity ``Level.param 1 then return .param (← reduceEval (e.getArg! 0))
  else if e.isAppOfArity ``Level.mvar 1 then return .mvar (← reduceEval (e.getArg! 0))
  else
    if ← isAssignablePattern e then
      return ← unquoteLevelMVar e
    if (← get).mayPostpone && e.getAppFn.isMVar then
      Elab.throwPostpone
    let name ← mkAbstractedLevelName e
    let l := .param name
    modify fun s => { s with
      levelSubst := s.levelSubst.insert e l
      levelBackSubst := s.levelBackSubst.insert l e
    }
    pure l

meta partial def unquoteLevelMVar (mvar : Expr) : UnquoteM Level := do
  let newMVar ← mkFreshLevelMVar
  modify fun s => { s with
    levelSubst := s.levelSubst.insert mvar newMVar
    levelBackSubst := s.levelBackSubst.insert newMVar mvar
    mvars := (mvar, .level newMVar.mvarId!) :: s.mvars
  }
  return newMVar

end

meta partial def unquoteLevelList (e : Expr) : UnquoteM (List Level) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else if e.isAppOfArity ``List.cons 3 then
    return (← unquoteLevel (e.getArg! 1)) :: (← unquoteLevelList (e.getArg! 2))
  else
    throwFailedToEval e

meta def mkAbstractedName (e : Expr) : UnquoteM Name := do
  have base : Name :=
    match e.getAppFn.constName? with
    | some (.str _ s) => .mkSimple s!"${s}"
    | _ => `unknown
  let mut i := 0
  repeat
    i := i + 1
    let n := base.appendIndexAfter i
    unless (← get).unquoted.usesUserName n do
      return n
  unreachable!

@[inline] meta opaque betaRev' (e : Expr) (revArgs : List Expr) : Expr :=
  e.betaRev revArgs.toArray

private meta def addRenamedDecl (lctx : LocalContext) (decl : LocalDecl) (id : FVarId)
    (subst : FVarSubst) : LocalContext :=
  match decl.applyFVarSubst subst with
  | .cdecl _ _ n t bi k => lctx.mkLocalDecl id n t bi k
  | .ldecl _ _ n t v nd k => lctx.mkLetDecl id n t v nd k

/-- Give `a` the value `b`. The resulting let and its dependents have fresh IDs
since reductions involving the original variables may already be cached. -/
meta def makeZetaReduce (a : FVarId) (b : Expr) : MetaM (Option (LocalContext × FVarSubst)) := do
  let decl ← a.getDecl
  if decl.isLet then
    return none
  let deps ← collectForwardDeps #[.fvar a] (preserveOrder := true)
  -- Include dependencies through the local contexts of unassigned metavariables.
  if ← findExprDependsOn b (fun id => deps.contains (.fvar id)) then return none
  -- Unassigned metavariables may still refer to the original locals. Keep them
  -- in scope, hidden from name and instance lookup, until the quotation is complete.
  let old ← getLCtx
  let decls ← deps.mapM fun y => instantiateLocalDeclMVars (old.getFVar! y)
  let retain := decls.any (·.hasExprMVar)
  let mut lctx := old
  for d in decls do
    if retain then
      lctx := (lctx.setKind d.fvarId .implDetail).setUserName d.fvarId (← mkFreshUserName d.userName)
    else
      lctx := lctx.erase d.fvarId
  let id ← mkFreshFVarId
  lctx := lctx.mkLetDecl id decl.userName decl.type b (kind := decl.kind)
  let mut subst := FVarSubst.empty.insert a (.fvar id)
  for d in decls[1:] do
    let id ← mkFreshFVarId
    lctx := addRenamedDecl lctx d id subst
    -- Each dependent occurs once and all images are fresh, so no earlier entry needs rewriting.
    subst := { map := subst.map.insertNew d.fvarId (.fvar id) }
  return some (lctx, subst)

meta def makeDefEq (a b : Expr) : MetaM (Option (LocalContext × FVarSubst)) := do
  if let .fvar a ← whnf a then if let some r ← makeZetaReduce a b then return r
  if let .fvar b ← whnf b then return ← makeZetaReduce b a
  return none

/-- Only rename the unquoted side of each substitution. Quoted expressions
still refer to the original context. -/
private meta def renameUnquoted (lctx : LocalContext) (subst : FVarSubst) : UnquoteM Unit := do
  let outer ← getLCtx
  let mut copiedSubst : FVarSubst := { map := (← get).copiedSubst.map.mapVal subst.apply }
  for (baseId, fv) in subst.map do
    let id := fv.fvarId!
    if outer.contains baseId then
      copiedSubst := copiedSubst.insert baseId fv
    Elab.pushInfoLeaf <| .ofFVarAliasInfo { id, baseId, userName := (lctx.get! id).userName }
  modify fun s => { s with
    unquoted := lctx
    copiedSubst
    exprSubst := s.exprSubst.map fun _ v => subst.apply v
    exprBackSubst := s.exprBackSubst.fold (init := {}) fun m k v =>
      let v := match v with
        | .quoted e => .quoted e
        | .unquoted e => .unquoted (subst.apply e)
      m.insert (subst.apply k) v
    abstractedFVars := s.abstractedFVars.map fun id => (subst.get id).fvarId!
  }

/-- Keep editor and linter references to the quoted binder. -/
private meta def mkUnquotedId (decl : LocalDecl) : MetaM FVarId := do
  let id ← mkFreshFVarId
  Elab.pushInfoLeaf <| .ofFVarAliasInfo { id, baseId := decl.fvarId, userName := decl.userName }
  return id

mutual

private meta partial def copyDependencies (ids : Array FVarId) : UnquoteM Unit := do
  for id in ids do
    let s ← get
    unless s.unquoted.contains (s.copiedSubst.get id).fvarId! do
      let dep ← id.getDecl
      discard <| copyLocal ((dep.setKind .implDetail).setUserName (← mkFreshUserName dep.userName))

/-- A copied let such as `n := x.approxDepth` needs the original `x : Q(Nat)` in scope.
Keep these dependencies hidden from name and instance lookup. When a quoted equality
changes a dependency, give the copied declaration a fresh ID as well. -/
private meta partial def copyLocal (decl : LocalDecl) : UnquoteM Expr := do
  -- A have-bound value is opaque and may even mention out-of-scope variables.
  let isHave := decl.isNondep
  let decl := if isHave then
      LocalDecl.cdecl decl.index decl.fvarId decl.userName decl.type decl.binderInfo decl.kind
    else decl
  let (_, deps) ← decl.collectFVars.run {}
  copyDependencies deps.fvarIds
  let s ← get
  if isHave || deps.fvarIds.any s.copiedSubst.contains then
    let id ← mkUnquotedId decl
    let lctx := addRenamedDecl s.unquoted (← instantiateLocalDeclMVars decl) id s.copiedSubst
    set { s with unquoted := lctx, copiedSubst := s.copiedSubst.insert decl.fvarId (.fvar id) }
    return .fvar id
  set { s with unquoted := s.unquoted.addDecl decl }
  return decl.toExpr

end

mutual

meta partial def unquoteExprList (e : Expr) : UnquoteM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    pure []
  else if e.isAppOfArity ``List.cons 3 then
    return (← unquoteExpr (e.getArg! 1)) :: (← unquoteExprList (e.getArg! 2))
  else
    throwFailedToEval e

meta partial def unquoteExprMVar (mvar : Expr) : UnquoteM Expr := do
  let ty ← instantiateMVars (← whnfR (← inferType mvar))
  unless ty.isAppOf ``Quoted do throwError "not of type Q(_):{indentExpr ty}"
  have et := ty.getArg! 0
  let newET ← unquoteExpr et
  let newMVar ← withUnquotedLCtx do mkFreshExprMVar newET
  modify fun s => { s with
    exprSubst := s.exprSubst.insert mvar newMVar
    exprBackSubst := s.exprBackSubst.insert newMVar (.quoted mvar)
    mvars := (mvar, .term et newMVar.mvarId!) :: s.mvars
  }
  return newMVar

meta partial def unquoteExpr (e : Expr) : UnquoteM Expr := do
  if e.isAppOfArity ``Quoted.unsafeMk 2 then return ← unquoteExpr (e.getArg! 1)
  if e.isAppOfArity ``toExpr 3 then
    let arg ← instantiateMVars (e.getArg! 2)
    if !arg.hasFVar then return arg
    copyDependencies (collectFVars {} arg).fvarIds
    return (← get).copiedSubst.apply arg
  let e ← instantiateMVars (← whnf e)
  let eTy ← whnfR (← inferType e)
  if eTy.isAppOfArity ``Quoted 1 then
    if let some e' := (← get).exprSubst[e]? then
      return e'
    if ← isAssignablePattern e then
      return ← unquoteExprMVar e
    if (← get).mayPostpone && e.getAppFn.isMVar then
      Elab.throwPostpone
    let ty ← unquoteExpr (eTy.getArg! 0)
    let fvarId := FVarId.mk (← mkFreshId)
    let name ← mkAbstractedName e
    let fv := .fvar fvarId
    modify fun s => { s with
      unquoted := s.unquoted.mkLocalDecl fvarId name ty
      exprSubst := s.exprSubst.insert e fv
      exprBackSubst := s.exprBackSubst.insert fv (.quoted e)
      abstractedFVars := s.abstractedFVars.push fvarId
    }
    return fv
  let e ← whnf e
  let .const c _ := e.getAppFn | throwError "unquoteExpr: {e} : {eTy}"
  let nargs := e.getAppNumArgs
  match c, nargs with
    | ``betaRev', 2 => return betaRev' (← unquoteExpr (e.getArg! 0)) (← unquoteExprList (e.getArg! 1))
    | ``Expr.bvar, 1 => return .bvar (← reduceEval (e.getArg! 0))
    | ``Expr.sort, 1 => return .sort (← unquoteLevel (e.getArg! 0))
    | ``Expr.const, 2 => return .const (← reduceEval (e.getArg! 0)) (← unquoteLevelList (e.getArg! 1))
    | ``Expr.app, 2 => return .app (← unquoteExpr (e.getArg! 0)) (← unquoteExpr (e.getArg! 1))
    | ``Expr.lam, 4 =>
      return .lam (← reduceEval (e.getArg! 0))
        (← unquoteExpr (e.getArg! 1))
        (← unquoteExpr (e.getArg! 2))
        (← reduceEval (e.getArg! 3))
    | ``Expr.forallE, 4 =>
      return .forallE (← reduceEval (e.getArg! 0))
        (← unquoteExpr (e.getArg! 1))
        (← unquoteExpr (e.getArg! 2))
        (← reduceEval (e.getArg! 3))
    | ``Expr.letE, 5 =>
      return .letE (← reduceEval (e.getArg! 0)) (← unquoteExpr (e.getArg! 1)) (← unquoteExpr (e.getArg! 2))
        (← unquoteExpr (e.getArg! 3)) (← reduceEval (e.getArg! 4))
    | ``Expr.lit, 1 => return .lit (← reduceEval (e.getArg! 0))
    | ``Expr.proj, 3 =>
      return .proj (← reduceEval (e.getArg! 0)) (← reduceEval (e.getArg! 1)) (← unquoteExpr (e.getArg! 2))
    | _, _ => throwError "unquoteExpr: {e} : {eTy}"

end

meta def substLevel (a : Name) (b : Level) : UnquoteM Unit :=
  modify fun s => { s with
    levelSubst := .ofList <| s.levelSubst.toList
      |>.map fun (x, u) => (x, u.instantiateParams [a] [b])
  }

meta def unquoteLevelLCtx (addDefEqs := true) : UnquoteM Unit := do
  for ldecl in (← getLCtx) do
    let fv := ldecl.toExpr
    let ty := ldecl.type
    let whnfTy ← withReducible <| whnf ty
    if whnfTy.isAppOfArity ``Level 0 then
      modify fun s => { s with
        levelNames := ldecl.userName :: s.levelNames
        levelSubst := s.levelSubst.insert fv (.param ldecl.userName)
      }
    else if let .app (.app (.const ``QuotedLevelDefEq ..) u) v := whnfTy then
      let u' ← unquoteLevel u
      let v' ← unquoteLevel v
      if addDefEqs then
        if let .param n := u' then if !u'.occurs v' then substLevel n v'; continue
        if let .param n := v' then if !v'.occurs u' then substLevel n u'; continue

meta def unquoteLCtx : UnquoteM Unit := do
  unquoteLevelLCtx
  for ldecl in (← getLCtx) do
    let fv := ldecl.toExpr
    let ty := ldecl.type
    let whnfTy ← withReducible <| whnf ty
    if whnfTy.isAppOfArity ``QuotedLevelDefEq 2 || whnfTy.isAppOfArity ``Level 0 then
      pure () -- see above
    if whnfTy.isAppOfArity ``Quoted 1 then
      let qTy := whnfTy.appArg!
      let newTy ← unquoteExpr qTy
      -- The quoted and unquoted variables have different types. MetaM caches use
      -- free variable IDs to distinguish them, even across changes of local context.
      let id ← mkUnquotedId ldecl
      modify fun s => { s with
        unquoted := s.unquoted.mkLocalDecl
          id (addDollar ldecl.userName) newTy ldecl.binderInfo ldecl.kind
        exprBackSubst := s.exprBackSubst.insert (.fvar id) (.quoted fv)
        exprSubst := s.exprSubst.insert fv (.fvar id)
      }
    else if whnfTy.isAppOfArity ``QuotedDefEq 4 then
      let tyLevel ← unquoteLevel (whnfTy.getArg! 0)
      let ty ← unquoteExpr (whnfTy.getArg! 1)
      let lhs ← unquoteExpr (whnfTy.getArg! 2)
      let rhs ← unquoteExpr (whnfTy.getArg! 3)
      if let some (lctx, subst) ← withUnquotedLCtx do makeDefEq lhs rhs then
        renameUnquoted lctx subst
      else
        let id ← mkUnquotedId ldecl
        let eqTy := mkApp3 (.const ``Eq [tyLevel]) ty lhs rhs
        let refl := mkApp2 (.const ``Eq.refl [tyLevel]) ty lhs
        modify fun s => { s with
          unquoted := s.unquoted.mkLocalDecl
            id (addDollar ldecl.userName) eqTy ldecl.binderInfo ldecl.kind
          exprBackSubst := s.exprBackSubst.insert (.fvar id) (.unquoted refl)
        }
    else
      let .succ u ← getLevel ty | pure ()
      let LOption.some inst ← trySynthInstance (mkApp (.const ``ToExpr [u]) ty) | pure ()
      let newFv ← copyLocal (ldecl.setUserName (addDollar ldecl.userName))
      modify fun s => { s with
        exprBackSubst := s.exprBackSubst.insert newFv (.quoted (mkApp3 (.const ``toExpr [u]) ty inst fv))
        exprSubst := s.exprSubst.insert fv newFv
      }

meta def isLevelFVar (n : Name) : MetaM (Option Expr) := do
  match (← getLCtx).findFromUserName? n with
    | none => pure none
    | some decl =>
      return if ← isDefEq decl.type (.const ``Level []) then
        some decl.toExpr
      else
        none

meta def quoteLevel : Level → QuoteM Expr
  | .zero => return .const ``Level.zero []
  | .succ u => return mkApp (.const ``Level.succ []) (← quoteLevel u)
  | l@(.mvar ..) => do
    if let some e := (← read).levelBackSubst[l]? then
      return e
    throwError "cannot quote level mvar {l}"
  | .max a b => return mkApp2 (.const ``Level.max []) (← quoteLevel a) (← quoteLevel b)
  | .imax a b => return mkApp2 (.const ``Level.imax []) (← quoteLevel a) (← quoteLevel b)
  | l@(.param n) => do
    match (← read).levelBackSubst[l]? with
      | some e => return e
      | none =>
        match ← isLevelFVar n with
          | some fv => return fv
          | none =>
            throwError "universe parameter {n} not of type Level"

meta def quoteLevelList : List Level → QuoteM Expr
  | [] => return mkApp (.const ``List.nil [.zero]) (.const ``Level [])
  | l::ls => do
    return mkApp3 (.const ``List.cons [.zero]) (.const ``Level [])
      (← quoteLevel l) (← quoteLevelList ls)

meta partial def quoteExpr : Expr → QuoteM Expr
  | .bvar i => return mkApp (.const ``Expr.bvar []) (toExpr i)
  | e@(.fvar ..) => do
    let some r := (← read).exprBackSubst[e]? | throwError "unknown free variable {e}"
    match r with
    | .quoted r => return r
    | .unquoted r => quoteExpr r
  | e@(.mvar ..) => do
    if let some (.quoted r) := (← read).exprBackSubst[e]? then return r
    throwError "resulting term contains metavariable {e}"
  | .sort u => return mkApp (.const ``Expr.sort []) (← quoteLevel u)
  | .const n ls => return mkApp2 (.const ``Expr.const []) (toExpr n) (← quoteLevelList ls)
  | e@(.app _ _) => do
    let fn ← quoteExpr e.getAppFn
    let args ← e.getAppArgs.mapM quoteExpr
    if e.getAppFn.isFVar then -- TODO make configurable
      return mkApp2 (.const ``betaRev' []) fn $
        args.foldl (flip $ mkApp3 (.const ``List.cons [.zero]) (.const ``Expr []))
          (mkApp (.const ``List.nil [.zero]) (.const ``Expr []))
    else
      pure $ args.foldl (mkApp2 (.const ``Expr.app [])) fn
  | .lam n t b d => do
    return mkApp4 (.const ``Expr.lam []) (toExpr n.eraseMacroScopes)
      (← quoteExpr t) (← quoteExpr b) (toExpr d)
  | .forallE n t b d => do
    return mkApp4 (.const ``Expr.forallE []) (toExpr $ if b.hasLooseBVar 0 then n.eraseMacroScopes else Name.anonymous)
      (← quoteExpr t) (← quoteExpr b) (toExpr d)
  | .letE n t v b d => do
    return mkApp5 (.const ``Expr.letE []) (toExpr n.eraseMacroScopes) (← quoteExpr t) (← quoteExpr v) (← quoteExpr b) (toExpr d)
  | .lit l => return mkApp (.const ``Expr.lit []) (toExpr l)
  | .proj n i e => return mkApp3 (.const ``Expr.proj []) (toExpr n) (toExpr i) (← quoteExpr e)
  | .mdata _ e => quoteExpr e

/--
Translates an arbitrary local context to a context of
Q-annotated expressions. Used by `by_elabq` and `run_tacq`.
-/
meta def quoteLCtx (ctx : LocalContext) (levelNames : List Name) :
    UnquoteM (LocalContext × Array Expr) := do
  let mut quotedCtx := LocalContext.empty
  let mut assignments : Array Expr := #[]
  for nm in levelNames do
    let fid ← mkFreshFVarId
    quotedCtx := quotedCtx.mkLocalDecl fid nm (mkConst ``Level) .default .default
    modify fun s => { s with levelBackSubst := s.levelBackSubst.insert (.param nm) (.fvar fid) }
    assignments := assignments.push (toExpr (Level.param nm))
  for decl in ctx do
    if decl.kind != .default then continue
    let fid ← mkFreshFVarId
    let type ← instantiateMVars decl.type
    let quotedType ← quoteExpr type
    quotedCtx := quotedCtx.mkLocalDecl fid decl.userName
      (mkApp (mkConst ``Quoted) quotedType) decl.binderInfo
    assignments := assignments.push (toExpr (Expr.fvar decl.fvarId))
    if decl.isLet then
      let eqFid ← mkFreshFVarId
      let level ← getLevel type
      let quotedLevel ← quoteLevel (← instantiateLevelMVars level)
      let quotedValue ← quoteExpr (← instantiateMVars decl.value)
      quotedCtx := quotedCtx.mkLocalDecl eqFid (← mkFreshUserName (decl.userName.appendAfter "_eq"))
        (mkApp4 (mkConst ``QuotedDefEq) quotedLevel quotedType (.fvar fid) quotedValue)
      assignments := assignments.push
        (mkApp4 (mkConst ``QuotedDefEq.unsafeIntro) quotedLevel quotedType (.fvar fid) quotedValue)
    modify fun s => { s with
      exprBackSubst := s.exprBackSubst.insert (.fvar decl.fvarId) (.quoted (.fvar fid)) }
  return (quotedCtx, assignments)

meta def unquoteMVarCore (mvar : Expr) : UnquoteM Unit := do
  let ty ← instantiateMVars (← whnfR (← inferType mvar))
  if ty.isAppOf ``Quoted then
    _ ← unquoteExprMVar mvar
  else if ty.isAppOf ``Level then
    _ ← unquoteLevelMVar mvar
  else if ty.isSort then
    let newMVar ← withUnquotedLCtx do mkFreshTypeMVar
    modify fun s => { s with
      exprSubst := s.exprSubst.insert mvar newMVar
      exprBackSubst := s.exprBackSubst.insert newMVar (.quoted mvar)
      mvars := (mvar, .type newMVar.mvarId!) :: s.mvars
    }
  else
    throwError "unsupported expected type for quoted expression{indentExpr ty}"

meta def unquoteMVar (mvar : Expr) : UnquoteM Unit := do
  unquoteLCtx
  unquoteMVarCore mvar

meta def MVarSynth.isAssigned : MVarSynth → MetaM Bool
  | .term _ newMVar => newMVar.isAssigned
  | .type newMVar => newMVar.isAssigned
  | .level newMVar => isLevelMVarAssigned newMVar

meta def MVarSynth.synth : MVarSynth → QuoteM Expr
  | .term et newMVar => return mkApp2 (.const ``Quoted.unsafeMk []) et (← quoteExpr (← instantiateMVars (.mvar newMVar)))
  | .type newMVar => return mkApp (.const ``Quoted []) (← quoteExpr (← instantiateMVars (.mvar newMVar)))
  | .level newMVar => do quoteLevel (← instantiateLevelMVars (.mvar newMVar))

meta def lctxHasMVar : MetaM Bool := do
  (← getLCtx).anyM fun decl => return (← instantiateLocalDeclMVars decl).hasExprMVar

end Impl

open Lean.Elab Lean.Elab.Tactic Lean.Elab.Term Impl

@[specialize]
meta def withProcessPostponed [Monad m] [MonadFinally m] [MonadLiftT MetaM m] (k : m α) : m α := do
  let postponed ← getResetPostponed
  try
    k <* discard (processPostponed (mayPostpone := false) (exceptionOnFailure := true))
  finally
    setPostponed (postponed ++ (← getPostponed))

meta def Impl.UnquoteState.withLevelNames (s : UnquoteState) (k : TermElabM (α × Array Name)) : TermElabM α := do
  Term.withLevelNames s.levelNames do
    let (res, refdLevels) ← try k catch e =>
      if let some n := isAutoBoundImplicitLocalException? e then
        throwError "unsupported implicit auto-bound: {n} is not a level name"
      throw e

    for newLevelName in (← getLevelNames) do
      if let some fvar ← isLevelFVar newLevelName then
        if refdLevels.contains newLevelName then
          addTermInfo' (← getRef) fvar
      else if (← read).autoBoundImplicitContext.isSome then
        throwAutoBoundImplicitLocal newLevelName
      else
        throwError "unbound level param {newLevelName}"

    return res

/-- `ql(u)` quotes the universe level `u`. -/
scoped elab "ql(" l:level ")" : term => do
  let ((), s) ← unquoteLevelLCtx.run {mayPostpone := false}
  let l ← s.withLevelNames do
    let l ← elabLevel l
    let refdLevels := (CollectLevelParams.collect (← instantiateLevelMVars l) {}).params
    return (l, refdLevels)
  quoteLevel l s

/-- `a =QL b` says that the levels `a` and `b` are definitionally equal. -/
scoped syntax atomic(level " =QL ") level : term
macro_rules | `($a:level =QL $b) => `(QuotedLevelDefEq ql($a) ql($b))

meta def Impl.macro (t : Syntax) (expectedType : Expr) : TermElabM Expr := do
  let mainMVar ← mkFreshExprMVar expectedType
  let s ← (unquoteMVar mainMVar *> get).run' { mayPostpone := (← read).mayPostpone }

  have lastId := match s.mvars with
    | (_, .term _ lastMVar) :: _ | (_, .type lastMVar) :: _ => lastMVar
    | _ => unreachable!
  let lastDecl ← lastId.getDecl

  withRef t do s.withLevelNames do
    withLCtx lastDecl.lctx lastDecl.localInstances do
      withProcessPostponed do withSynthesize do
      let t ← Term.elabTerm t lastDecl.type
      let t ← ensureHasType lastDecl.type t
      synthesizeSyntheticMVars (postpone := .no)
      if (← logUnassignedUsingErrorInfos (← getMVars t)) then
        throwAbortTerm
      lastId.assign t

    let refdLevels ← do
      let mut lvls : CollectLevelParams.State := {}
      for (_, synth) in s.mvars do
        match synth with
        | .term _ exprMVar | .type exprMVar =>
          lvls := lvls.collect (← instantiateMVars (.mvar exprMVar))
        | _ => pure ()
      pure lvls.params

    return ((), refdLevels)

  for (mvar, synth) in s.mvars.reverse do
    if ← synth.isAssigned then
      let t ← synth.synth s
      unless ← isDefEq mvar t do
        tryPostpone
        throwError "cannot assign metavariable ({mvar} : {← inferType mvar}) with {t}"

  instantiateMVars mainMVar

/-- `q(t)` quotes the Lean expression `t` into a `Q(α)` (if `t : α`) -/
scoped syntax "q(" term Parser.Term.optType ")" : term

macro_rules | `(q($t : $ty)) => `(q(($t : $ty)))

elab_rules : term <= expectedType
  | `(q($t)) => do
    let expectedType ← instantiateMVars expectedType
    if expectedType.hasExprMVar then tryPostpone
    if ← lctxHasMVar then tryPostpone
    ensureHasType expectedType $ ← commitIfDidNotPostpone do
      let mut expectedType ← withReducible <| Impl.whnf expectedType
      if !expectedType.isAppOfArity ``Quoted 1 then
        let u ← mkFreshExprMVar (some (.const ``Level []))
        let u' := .app (.const ``Expr.sort []) u
        let t ← mkFreshExprMVar (mkApp (.const ``Quoted []) u')
        expectedType := .app (.const ``Quoted []) t
      Impl.macro t expectedType

/-- `Q(α)` is the type of Lean expressions having type `α`.  -/
scoped syntax "Q(" term Parser.Term.optType ")" : term

macro_rules | `(Q($t : $ty)) => `(Q(($t : $ty)))

elab_rules : term <= expectedType
  | `(Q($t)) => do
    let expectedType ← instantiateMVars expectedType
    unless ← isDefEq expectedType q(Type) do
      throwError "Q(.) has type Type, expected type is{indentExpr expectedType}"
    commitIfDidNotPostpone do Impl.macro t expectedType

/-- `a =Q b` says that `a` and `b` are definitionally equal. -/
scoped notation a:50 " =Q " b:51 => QuotedDefEq q(a) q(b)

namespace Impl

/-
support `Q($(foo) ∨ False)`
-/

private meta def push [Monad m] (i t l : Syntax) : StateT (Array $ Syntax × Syntax × Syntax) m Unit :=
  modify fun s => s.push (i, t, l)

meta partial def floatLevelAntiquot' [Monad m] [MonadQuotation m] (stx : Syntax) :
    StateT (Array $ Syntax × Syntax × Syntax) m Syntax :=
  if stx.isAntiquot && !stx.isEscapedAntiquot then
    withFreshMacroScope do
      push (← `(u)) (← `(Level)) (← floatLevelAntiquot' stx.getAntiquotTerm)
      `(u)
  else
    match stx with
    | Syntax.node i k args => return Syntax.node i k (← args.mapM floatLevelAntiquot')
    | stx => return stx

open TSyntax.Compat in
meta partial def floatExprAntiquot' [Monad m] [MonadQuotation m] (depth : Nat) :
    Syntax → StateT (Array $ Syntax × Syntax × Syntax) m Syntax
  | `(Q($x)) => do `(Q($(← floatExprAntiquot' (depth + 1) x)))
  | `(q($x)) => do `(q($(← floatExprAntiquot' (depth + 1) x)))
  | `(Type $term) => do `(Type $(← floatLevelAntiquot' term))
  | `(Sort $term) => do `(Sort $(← floatLevelAntiquot' term))
  | stx => do
    if let (some (kind, _pseudo), false) := (stx.antiquotKind?, stx.isEscapedAntiquot) then
      let term := stx.getAntiquotTerm
      if depth > 0 then
        return Syntax.mkAntiquotNode kind (← floatExprAntiquot' (depth - 1) term)
      else if term.isIdent && (stripDollars term.getId).isAtomic then
        return addSyntaxDollar term
      else
        withFreshMacroScope do
          push (← `(a)) (← `(Quoted _)) term
          return addSyntaxDollar <|<- `(a)
    else
      match stx with
      | Syntax.node i k args => return Syntax.node i k (← args.mapM (floatExprAntiquot' depth))
      | stx => pure stx

open TSyntax.Compat in
meta def floatExprAntiquot [Monad m] [MonadQuotation m] (depth : Nat) :
    Term → StateT (Array $ Ident × Term × Term) m Term :=
  fun t s => do
    let (t, lifts) ← floatExprAntiquot' depth t (s.map fun (a,t,l) => (a,t,l))
    return (t, lifts.map fun (a,t,l) => (a,t,l))

macro_rules
  | `(Q($t0)) => do
    let (t, lifts) ← floatExprAntiquot 0 t0 #[]
    if lifts.isEmpty && t == t0 then Macro.throwUnsupported
    let mut t ← `(Q($t))
    for (a, ty, lift) in lifts do
      t ← `(let $a:ident : $ty := $lift; $t)
    pure t
  | `(q($t0)) => do
    let (t, lifts) ← floatExprAntiquot 0 t0 #[]
    if lifts.isEmpty && t == t0 then Macro.throwUnsupported
    let mut t ← `(q($t))
    for (a, ty, lift) in lifts do
      t ← `(let $a:ident : $ty := $lift; $t)
    pure t

end Impl
