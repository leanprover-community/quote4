import Qq

open Lean Qq

/-!
Antiquotations of generic values whose `ToExpr` instance is in scope (issue #9).

Previously the type variable `α : Type` and the local instance `[ToExpr α]` were both
dropped from the quotation's unquoted context (`unquoteLCtx`): the type variable is not
auto-quotable, so its declarations vanished, leaving dangling free variables behind and
making `q($a)` fail with `unknown free variable`. Now a type variable with a
synthesizable `ToExpr` instance is kept and quotes to `toTypeExpr α`, and a class
instance whose type only mentions variables already present in the unquoted context is
kept, so that instance projections (`toExpr`, `toTypeExpr`) and instance resolution can
use it.
-/

-- The issue's first example: antiquoting a generic value with expected type `Expr`.
-- On `master` this fails with `unknown free variable`.
example {α : Type} [ToExpr α] (a : α) : Expr :=
  q($a)

-- The generic type itself can be antiquoted as `$α`.
example {α : Type} [ToExpr α] (a : α) : Q($α) :=
  q($a)

-- Antiquoting just the type variable: `q($α)` is `toTypeExpr α`.
def typeExprOf {α : Type} [ToExpr α] : Expr := q($α)

-- The motivating example from #10: quoting generic values inside a composite quotation.
def listToExpr {α : Type} [ToExpr α] : List α → Q(List $α)
  | []       => q([])
  | a :: as  => q($a :: $(listToExpr as))

/-- `q($a)` for a generic `a` elaborates to `toExpr a`. -/
def idExpr {α : Type} [ToExpr α] (a : α) : Expr := q($a)

/-- info: "ok" -/
#guard_msgs in
#eval show MetaM String from do
  if idExpr 3 == toExpr 3 then
    return "ok"
  else
    return "got {idExpr 3}"

/-- info: "ok" -/
#guard_msgs in
#eval show MetaM String from do
  let e := listToExpr [1]
  let expected :=
    mkApp3 (.const ``List.cons [0]) (.const ``Nat []) (toExpr 1)
      (mkApp (.const ``List.nil [0]) (.const ``Nat []))
  if e == expected then
    return "ok"
  else
    return "got {e}"

/-- info: "ok" -/
#guard_msgs in
#eval show MetaM String from do
  if typeExprOf (α := Nat) == .const ``Nat [] then
    return "ok"
  else
    return "got {typeExprOf (α := Nat)}"

-- A generic type variable can also be used inside pattern quotations.
def headToExpr {α : Type} [ToExpr α] (a : α) (as : List α) : Q(List $α) :=
  q($a :: $as)

/-- info: "ok" -/
#guard_msgs in
#eval show MetaM String from do
  let e := headToExpr 1 [2]
  let expected :=
    mkApp3 (.const ``List.cons [0]) (.const ``Nat []) (toExpr 1) (toExpr [2])
  if e == expected then
    return "ok"
  else
    return "got {e}"
