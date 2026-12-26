import Qq.Commands

open Qq

-- Section variables whose types or values contain unassigned metavariables cannot
-- be quoted, but they should not break `by_elabq`/`run_tacq` when unused.

variable {_ : Fin _} in
def byElabqExprMVar : Prop := by_elabq return q(True)

variable {_ : Fin _} in
example : True := by
  run_tacq return
  trivial

variable {_ : Type _} in
def byElabqLevelMVar : Prop := by_elabq return q(True)

variable {_ : Type _} in
example : True := by
  run_tacq return
  trivial

-- Later quotable variables remain available when an earlier variable is skipped.
variable {_ : Fin _} (x : Nat) in
def byElabqUsesLaterVar : Nat := by_elabq return q($x)

variable {_ : Fin _} (x : Nat) in
example : x = x := by
  run_tacq
    let x' : Q(Nat) := q($x)
    return
  rfl

-- Using an omitted variable fails with a targeted error that names the variable and
-- explains why it was omitted, rather than a bare "unknown identifier" that looks
-- like a scoping mistake.

/-- error: Unknown identifier `«$h»`
---
error: cannot use the local variable `h` here: its type contains unassigned metavariables, so it was omitted from the quoted context:
  Fin ?_
Generalize the metavariables before the quotation, or clear `h` from the context. -/
#guard_msgs(error) in
variable (h : Fin _) in
def byElabqUsedMVarVar : Fin 3 := by_elabq return q($h)

/-- error: Unknown identifier `«$h»`
---
error: cannot use the local variable `h` here: its type contains unassigned metavariables, so it was omitted from the quoted context:
  Type _
Generalize the metavariables before the quotation, or clear `h` from the context. -/
#guard_msgs(error) in
variable (h : Type _) in
def byElabqUsedLevelMVarVar : Type 3 := by_elabq return q($h)

/-- error: cannot use the local variable `h` here: its type contains unassigned metavariables, so it was omitted from the quoted context:
  Fin ?_
Generalize the metavariables before the quotation, or clear `h` from the context. -/
#guard_msgs(error) in
variable (h : Fin _) in
example : True := by
  run_tacq Lean.logInfo h
  trivial

/-- error: cannot use the local variable `h` here: its type contains unassigned metavariables, so it was omitted from the quoted context:
  Fin ?_
Generalize the metavariables before the quotation, or clear `h` from the context. -/
#guard_msgs(error) in
variable (h : Fin _) in
example : True := by
  run_tacq
    let _x : Q(Fin 3) := q($h)
    return
  trivial

-- Errors that do not name an omitted variable are reported unchanged.

/-- error: Unknown identifier `«$zzz»` -/
#guard_msgs(error) in
variable (h : Fin _) in
def byElabqUnrelatedUnknownIdent : Fin 3 := by_elabq return q($zzz)

/-- error: Type mismatch
  True
has type
  Prop
but is expected to have type
  Nat -/
#guard_msgs(error) in
variable (h : Fin _) in
example : True := by
  run_tacq
    let _x : Q(Nat) := q(True)
    return
  trivial
