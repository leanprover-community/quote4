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
