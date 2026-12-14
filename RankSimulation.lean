-- A sufficient condition for the aligned test stated directly on readers.
-- The first bit of an answer describes membership or immediate predecessor.
-- The letter and full order bits may be omitted from the certificate.
import Aligned

namespace Words

variable {A B : Type} {d : Nat} {R S : DFA A B}

structure RankSimulation (R S : DFA A B) where
  rel : Nat → Nat → Prop
  start : ∀ tags, rel (R.start tags) (S.start tags)
  step : ∀ p q, rel p q → ∀ a marks, rel (R.step p a marks) (S.step q a marks)
  finish : ∀ p q, rel p q → ((R.finish p).1 ↔ (S.finish q).1)

namespace RankSimulation

variable (C : RankSimulation R S)

private theorem chunk (cs : List (Nat × Nat)) (i : Nat) (w : List A) (j p q : Nat)
    (h : C.rel p q) : C.rel (R.chunk cs i w j p) (S.chunk cs i w j q) := by
  induction w generalizing p q j with
  | nil => exact h
  | cons a w ih => exact ih _ _ _ (C.step p q h _ _)

private theorem scan (cs : List (Nat × Nat)) (w : List (List A)) (i p q : Nat)
    (h : C.rel p q) : C.rel (R.scan cs w i p) (S.scan cs w i q) := by
  induction w generalizing i p q with
  | nil => exact h
  | cons a w ih => exact ih _ _ _ (C.chunk cs i a 0 _ _ h)

include C in
theorem first (w : List (List A)) (t : Test d) :
    (R.read w t).1 ↔ (S.read w t).1 :=
  C.finish _ _ (C.scan t.coords w 0 _ _ (C.start t.tags))

-- Rank zero is the unique self-predecessor. A positive rank is determined
-- by its predecessor and membership, including the transition from 0 to 1.
private theorem transfer (v u : View B d)
    (live : ∀ s, v.live s → u.live s) (prev : ∀ s t, v.prev s t ↔ u.prev s t)
    (n : Nat) (s : Slot d) (h : v.rank s = some n) : u.rank s = some n := by
  have mem := live s (by simp [View.live, h])
  induction n generalizing s with
  | zero =>
    have z := (prev s s).mp (by simp [View.prev, View.pos, h])
    unfold View.prev View.pos at z
    cases hu : u.rank s with
    | none => exact absurd hu mem
    | some j =>
      simp [hu] at z
      congr 1
      omega
  | succ n ih =>
    obtain ⟨t, ht, _⟩ := v.exact_pos n (Nat.le_of_succ_le (v.valid _ _ h))
    have there := ih t ht (live t (by simp [View.live, ht]))
    have before := (prev s t).mp (by simp [View.prev, View.pos, h, ht])
    have separate : ¬ u.prev s s := fun e => by
      have bad := (prev s s).mpr e
      simp [View.prev, View.pos, h] at bad
    unfold View.prev View.pos at before separate
    cases hu : u.rank s with
    | none => exact absurd hu mem
    | some j =>
      simp [there, hu] at before separate
      congr 1
      omega

theorem aligned {T U : Interpretation A B d} (sim : RankSimulation T.reader U.reader) :
    Aligned T U := by
  intro w
  have bits (t : Test d) :
      (Test.observe (T.view w) t).1 ↔ (Test.observe (U.view w) t).1 := by
    rw [← T.marked, ← U.marked]
    exact sim.first w t
  have live (s : Slot d) : (T.view w).live s ↔ (U.view w).live s := bits (.one s)
  have prev (s t : Slot d) : (T.view w).prev s t ↔ (U.view w).prev s t := bits (.two s t)
  funext s
  exact Option.ext fun n => ⟨transfer _ _ (fun t => (live t).mp) prev n s,
    transfer _ _ (fun t => (live t).mpr) (fun x y => (prev x y).symm) n s⟩

#print axioms aligned

end RankSimulation
end Words
