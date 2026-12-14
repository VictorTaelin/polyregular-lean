-- A small independent check of the certificate interface.
import JointProfile

namespace ProfileExample
open Words

/-- Toggle on occurrences of the designated letter. Only unmarked
    transitions are relevant to this test of the profile construction. -/
def parity (b : Bool) : DFA Bool Bool where
  count := 2
  start _ := 0
  ready _ := by decide
  step q a _ := if a == b then 1 - q else q
  legal q a _ h := by split <;> omega
  finish q := (q = 1, none, False)

def P := JointProfile.full (parity false) (parity true)
def alphabet := [false, true]
def reps := [[], [false], [true], [false, true]]

theorem closed : P.Closed alphabet reps := by
  unfold JointProfile.Closed
  decide

-- The mixed parity is reachable, so omitting it must fail.
example : ¬ P.Closed alphabet [[], [false], [true]] := by
  unfold JointProfile.Closed
  decide

-- No unmarked letters are needed to reach the identity.
example : ¬ P.Closed alphabet [] := by
  unfold JointProfile.Closed
  decide

def compact := P.ofClosed alphabet (by decide) reps closed

example : P.size = 81 := by decide
example : compact.size = 4 := rfl
example : (reps.map compact.index).Nodup := by decide

theorem exact_for_all_words (u v : List Bool) :
    compact.index u = compact.index v ↔ P.index u = P.index v :=
  (compact.spec u v).trans (P.spec u v).symm

#print axioms closed
#print axioms exact_for_all_words

end ProfileExample
