import Lean
import Qq

open Lean Meta
open Qq

-- quote4#21: `return` inside a capture-free `if let ~q` branch must elaborate in
-- the enclosing `do` block's expected type, not in the matcher's continuation.
def foo₁ (T : Q(Type)) (t : Q($T)) : MetaM Q($T) := do
  if let ~q(Prop) := T then
    return q(True)
  return q($t)

def foo₂ (T : Q(Type)) (t : Q($T)) : MetaM Q($T) := do
  match T with
  | ~q(Prop) => return q(True)
  | _ => return q($t)

def checkIssue21 : MetaM Unit := do
  unless (← foo₁ q(Prop) q(True)) == q(True) do throwError "foo₁ Prop wrong"
  unless (← foo₁ q(Nat) q(0)) == q(0) do throwError "foo₁ Nat wrong"
  unless (← foo₂ q(Prop) q(True)) == q(True) do throwError "foo₂ Prop wrong"
  unless (← foo₂ q(Nat) q(0)) == q(0) do throwError "foo₂ Nat wrong"
  IO.println "ok"

#eval checkIssue21
