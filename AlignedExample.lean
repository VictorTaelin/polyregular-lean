-- A sharp example with a single output letter.
-- The two readers count true bits up to five. The label can be any
-- function of the saturated count, while the two slot ranks are fixed.
import RankSimulation

namespace SaturatingCounter
open Words

def slot (i : Nat) : Slot 0 := ⟨i, [], by decide⟩

theorem canonical (s : Slot 0) : s = slot s.tag := by
  obtain ⟨i,cs,h⟩ := s
  have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cs
  rfl

def view (b : Bool) : View Bool 0 where
  word := [b]
  rank s := if s.tag ≤ 1 then some s.tag else none
  valid s k h := by
    simp at h
    simp [← h.2, h.1]
  exact_pos k h := by
    have le : k ≤ 1 := h
    refine ⟨slot k, by simp [slot, le], ?_⟩
    intro s hs
    simp at hs
    exact (canonical s).trans (congrArg slot hs.2)

/-- States 0 through 5 accumulate a label query. States 6, 7 and 8
    encode the three possible answers that have no label. -/
def start : List Nat → Nat
  | [i, _] => if i = 1 then 0 else if i = 0 then 6 else 7
  | [i, _, j, _] => if j = 0 then (if i = 1 then 8 else 6) else 7
  | _ => 7

def finish (f : Nat → Bool) (q : Nat) : Answer Bool :=
  if q ≤ 5 then (True, some (f q), False) else (q ≠ 7, none, q = 8)

def reader (f : Nat → Bool) : DFA Bool Bool where
  count := 9
  start := start
  ready tags := by unfold start; split <;> grind
  step q a _ := if a && decide (q < 5) then q+1 else q
  legal q _ _ h := by split <;> simp_all <;> omega
  finish := finish f

def count (w : List Bool) := min 5 (w.count true)

theorem silent (f : Nat → Bool) (w : List Bool) (q : Nat) :
    (reader f).silent w q = max q (min 5 (q + w.count true)) := by
  induction w generalizing q with
  | nil => rw [DFA.silent]; simp; omega
  | cons a w ih =>
    rw [DFA.silent, ih]
    cases a <;> simp [reader] <;> grind

theorem scan (R : DFA Bool Bool) (bs : List (List Bool)) (i q : Nat) :
    R.scan [] bs i q = R.silent bs.flatten q := by
  induction bs generalizing i q with
  | nil => rfl
  | cons w ws ih =>
    rw [DFA.scan, R.blank_chunk _ _ _ _ _ (by simp), ih,
      List.flatten_cons, R.silent_append]

def run (f : Nat → Bool) (w : List Bool) := [f (count w)]

def program (f : Nat → Bool) : Interpretation Bool Bool 0 where
  run := run f
  view bs := view (f (count bs.flatten))
  word _ := rfl
  reader := reader f
  marked bs t := by
    have fixed (q n : Nat) (h : 5 ≤ q) : max q (min 5 (q+n)) = q := by omega
    cases t with
    | one s =>
      rw [canonical s, DFA.read, show (Test.one (slot s.tag)).coords = [] from rfl, scan, silent]
      rcases s.tag with _ | ⟨_ | i⟩ <;>
        simp [reader, start, finish, count, Test.tags, Test.observe, View.label, View.live,
          View.pos, view, slot, look, fixed, Nat.min_le_left] <;> omega
    | two s t =>
      rw [canonical s, canonical t, DFA.read,
        show (Test.two (slot s.tag) (slot t.tag)).coords = [] from rfl, scan, silent]
      rcases s.tag with _ | ⟨_ | i⟩ <;> rcases t.tag with _ | ⟨_ | j⟩ <;>
        simp [reader, start, finish, Test.tags, Test.observe, View.prev, View.less, View.live,
          View.pos, view, slot, fixed]

theorem action (f : Nat → Bool) (u v : List Bool) :
    (reader f).profile.run u = (reader f).profile.run v ↔ count u = count v := by
  constructor
  · intro h
    have eq := (reader f).code_inj u v 9 (Nat.le_refl _) h 0 (by decide)
    simpa [silent, count] using eq
  · intro h
    apply DFA.code_congr
    intro q _
    rw [silent, silent]
    unfold count at h
    omega

def joint (f g : Nat → Bool) : JointProfile (program f).reader (program g).reader where
  size := 6
  index := count
  bound w := by unfold count; omega
  spec u v := by
    change _ ↔ (reader f).profile.run u = (reader f).profile.run v ∧
      (reader g).profile.run u = (reader g).profile.run v
    rw [action, action, and_self]

-- Every index is needed. Distinct counts send state zero to distinct states.
example (i : Nat) (hi : i < 6) : count (List.replicate i true) = i := by
  simp [count]
  omega

def simulation (f g : Nat → Bool) : RankSimulation (program f).reader (program g).reader where
  rel := Eq
  start _ := rfl
  step _ _ h _ _ := by cases h; rfl
  finish p _ h := by
    cases h
    change (finish f p).1 ↔ (finish g p).1
    unfold finish
    split <;> rfl

theorem criterion (f g : Nat → Bool) :
    compare_words [false, true] 5 (run f) (run g) = true ↔ ∀ w, run f w = run g w :=
  Aligned.correct (T := program f) (U := program g) [false, true] (by decide)
    (simulation f g).aligned (joint f g)

def atFive (n : Nat) := n == 5
def overFour (n : Nat) := decide (4 < n)
def blank (_ : Nat) := false

example : (words [false, true] 5).length = 63 := by decide

-- The comparison on all 63 inputs is discharged by kernel reduction.
theorem equivalent : ∀ w, run atFive w = run overFour w := by
  apply (criterion atFive overFour).mp
  decide +kernel

-- The blank program passes every shorter test, then fails on five true bits.
theorem tight :
    (∀ w : List Bool, w.length ≤ 4 → run atFive w = run blank w) ∧
    run atFive (List.replicate 5 true) ≠ run blank (List.replicate 5 true) := by
  have h : compare_words [false, true] 4 (run atFive) (run blank) = true := by decide +kernel
  have all : ∀ b : Bool, b ∈ [false, true] := by decide
  simp only [compare_words, List.all_eq_true, decide_eq_true_eq, words_spec _ all] at h
  exact ⟨h, by decide +kernel⟩

#print axioms equivalent
#print axioms tight

end SaturatingCounter
