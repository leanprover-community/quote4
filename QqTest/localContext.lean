module
public meta import Qq.MetaM

/-!
Check that unquoting respects the local context used by type inference and reduction.
-/

open Lean Meta Qq Qq.Impl

private abbrev asClass (T : Type) := T

run_meta do
  let inhabitedNat := mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)
  let (lctx, inst) ← withLetDecl `T (mkSort 1) inhabitedNat fun T =>
    withLocalDeclNoLocalInstanceUpdate `inst .instImplicit (mkApp (mkConst ``asClass) T) fun inst =>
      return (← getLCtx, inst)
  -- Recognizing the class requires unfolding T in the saved context.
  let insts ← determineLocalInstances lctx
  guard (insts.any fun i => i.fvar == inst && i.className == ``Inhabited)

run_meta do
  let nat := mkConst ``Nat
  let quotedNat := mkApp (mkConst ``Quoted) (toExpr nat)
  withLocalDeclD `x quotedNat fun x => do
    let fn (v : Expr) := mkLambda `_ .default nat v
    guard ((← inferType (fn x)) == (← mkArrow nat quotedNat))
    let (_, s) ← unquoteLCtx.run { mayPostpone := false }
    let y ← (unquoteExpr x).run' s
    let infer : QuoteM Expr := withUnquotedLCtx do inferType (fn y)
    let inner ← infer.run s
    unless inner == (← mkArrow nat nat) do
      throwError "expected Nat → Nat after unquoting, got {inner}"
    guard (x != y)
    guard ((← quoteExpr y s) == x)
    guard ((← inferType (fn x)) == (← mkArrow nat quotedNat))

private def unwrap (n : Nat) := n

run_meta do
  let nat := mkConst ``Nat
  let seven := mkRawNatLit 7
  withLocalDeclD `x nat fun x =>
    withLocalDeclD `y (mkApp (mkConst ``Fin) x) fun y => do
      let e := mkApp (mkConst ``unwrap) x
      guard ((← Meta.whnf e) == x)
      let some (lctx, _) ← makeZetaReduce x.fvarId! seven | failure
      let some x' := lctx.findFromUserName? `x | failure
      let some y' := lctx.findFromUserName? `y | failure
      withLCtx lctx #[] do
        guard ((← Meta.whnf (mkApp (mkConst ``unwrap) x'.toExpr)) == seven)
        guard (x'.toExpr != x && y'.toExpr != y)
        guard (y'.type == mkApp (mkConst ``Fin) x'.toExpr)
      guard ((← Meta.whnf e) == x)

-- The equality changes the type of y and the value of z through x.
meta example (x : Q(Nat)) (y : Q(Fin $x)) (z : Q(Nat)) (_ : $z =Q $x + 1)
    (_ : $x =Q 7) : Q(Fin 7 × Fin 8) :=
  q(($y, ⟨$z - 1, by decide⟩))

run_meta do
  let quotedNat := mkApp (mkConst ``Quoted) (toExpr (mkConst ``Nat))
  withLocalDeclD `x quotedNat fun x => do
    -- The let value needs the original expression x, even though $x has type Nat.
    let depth := mkApp (mkConst ``Expr.approxDepth) x
    withLetDecl `n (← inferType depth) depth fun n => do
      let (_, s) ← unquoteLCtx.run { mayPostpone := false }
      let check : QuoteM Unit := withUnquotedLCtx do
        guard ((← inferType x) == quotedNat)
        guard ((← n.fvarId!.getValue?) == some depth)
      check.run s

-- The anonymous binder is an implementation detail, but supplies an instance in q(...).
meta example (α : Q(Type)) (a : Q($α)) : MetaM Q($α) := do
  let _ ← synthInstanceQ q(Neg $α)
  return q(-$a)

-- A use of $h inside the quotation should count as a use of h for the linter.
#guard_msgs in
meta example (n : Q(Nat)) (h : Nat.ble 1 $n =Q true) : Q(Nat.ble 1 $n = true) :=
  q($h)

-- A metavariable assignment can hide a dependency from syntactic substitution.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let type ← mkFreshExprMVar (mkSort 1)
    let value ← mkFreshExprMVar nat
    withLocalDeclD `y type fun _ => withLetDecl `z nat value fun _ => do
      type.mvarId!.assign (mkApp (mkConst ``Fin) x)
      value.mvarId!.assign (mkApp (mkConst ``Nat.succ) x)
      let some (lctx, _) ← makeZetaReduce x.fvarId! (mkRawNatLit 7) | failure
      let some x' := lctx.findFromUserName? `x | failure
      let some y' := lctx.findFromUserName? `y | failure
      let some z' := lctx.findFromUserName? `z | failure
      guard ((← instantiateMVars y'.type) == mkApp (mkConst ``Fin) x'.toExpr)
      guard ((← instantiateMVars z'.value) == mkApp (mkConst ``Nat.succ) x'.toExpr)

-- Copied values declared after the equality must refer to the new local definition.
meta example (n : Nat) (_ : $n =Q 7) : Q(Nat.succ (Nat.succ $n) = 9) :=
  let y : Nat := Nat.succ n
  let z : Nat := Nat.succ y
  q(show $z = 9 from rfl)

-- A compound argument to toExpr can also refer to the renamed local.
meta example (n : Nat) (_ : $n =Q 7) :
    Quoted (Expr.app (Expr.const ``Fin []) (toExpr (Nat.succ n))) :=
  q((⟨0, by decide⟩ : Fin 8))

-- An explicit toExpr argument can reference a quoted variable without an intervening let.
run_meta do
  let quotedNat := mkApp (mkConst ``Quoted) (toExpr (mkConst ``Nat))
  withLocalDeclD `x quotedNat fun x => do
    let depth := mkApp (mkConst ``Expr.approxDepth) x
    let e ← mkAppM ``toExpr #[depth]
    let (t, s) ← (unquoteLCtx *> unquoteExpr e).run { mayPostpone := false }
    let check : QuoteM Unit := withUnquotedLCtx do
      guard (t == depth)
      Meta.check t
    check.run s

-- A metavariable in a dependent declaration must not block the equality.
-- Its assignment can still refer to the old x, which must remain in scope.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let v ← mkFreshExprMVar nat
    guard (← makeZetaReduce x.fvarId! v).isNone
    let type ← mkFreshExprMVar (mkSort 1)
    withLocalDeclD `y type fun _ => do
      let some (lctx, _) ← makeZetaReduce x.fvarId! (mkRawNatLit 7) | failure
      let some x' := lctx.findFromUserName? `x | failure
      let some y' := lctx.findFromUserName? `y | failure
      guard (x'.value? == some (mkRawNatLit 7))
      guard (← MetavarContext.isWellFormed lctx y'.type)
      type.mvarId!.assign (mkApp (mkConst ``Fin) x)
      guard (← MetavarContext.isWellFormed lctx (← instantiateMVars y'.type))
      guard (lctx.get! x.fvarId!).isImplementationDetail

-- The type of n must use the same refined k in either binder order.
meta example (k : Nat) (_ : $k =Q 7) (n : Fin k) : Q(Fin 7) := q($n)
meta example (k : Nat) (n : Fin k) (_ : $k =Q 7) : Q(Fin 7) := q($n)

-- The opaque value of m must not introduce a cycle when defining k in terms of m.
meta example (k : Nat) : Unit :=
  have m : Nat := k + 1
  have _h : QuotedDefEq (α := q(Nat)) (Quoted.unsafeMk (toExpr k))
      (Quoted.unsafeMk (toExpr (m - 1))) := ⟨⟩
  have _ : Q($k = $m - 1) := q(rfl)
  ()
