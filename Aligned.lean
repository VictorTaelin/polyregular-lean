-- Finite equivalence test for two interpretations with identical slot ranks.
-- A given output letter touches at most d blocks. Among d+1 independently
-- shrinkable blocks one can shorten a block untouched by that letter.
import JointProfile

namespace Words

variable {A B : Type} {d : Nat}

/-- This hypothesis concerns positions only. Labels may differ. -/
def Aligned (T U : Interpretation A B d) : Prop :=
  ∀ bs, (T.view bs).rank = (U.view bs).rank

namespace Aligned

-- Include the empty prefix so a block of exactly M.size letters suffices.
-- The replacement can be empty as well.
private theorem split (M : Profile A) (w : List A) (n : Nat)
    (fit : n * M.size ≤ w.length) :
    ∃ (bs : List (Block M)) (r : List A), bs.length = n ∧ full bs r = w := by
  induction n generalizing w with
  | zero => exact ⟨[], w, rfl, rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    let u := w.take M.size
    have len : u.length = M.size := by unfold u; rw [List.length_take]; omega
    obtain ⟨i, j, lt, le, eq⟩ := pigeon M.size (fun k => M.run (u.take k)) (fun _ _ => M.bound _)
    have same := M.right _ _ (u.drop j) eq
    rw [List.take_append_drop] at same
    have less : (u.take i ++ u.drop j).length < u.length := by
      rw [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨bs, r, size, rest⟩ := ih (w.drop M.size) (by rw [List.length_drop]; omega)
    refine ⟨⟨u, _, same, less⟩ :: bs, r, by simp [size], ?_⟩
    rw [full, rest]
    exact List.take_append_drop _ _

private theorem same_word {v u : View B d} (ranks : v.rank = u.rank)
    (letters : ∀ s, v.label s = u.label s) : v.word = u.word := by
  have le (a b : View B d) (h : a.rank = b.rank) : a.word.length ≤ b.word.length := by
    obtain ⟨s, hs, _⟩ := a.exact_pos _ (Nat.le_refl _)
    exact b.valid s _ (h ▸ hs)
  apply List.ext_getElem (Nat.le_antisymm (le v u ranks) (le u v ranks.symm))
  intro i hv hu
  obtain ⟨s, hs, _⟩ := v.exact_pos (i+1) hv
  have eq := letters s
  simp only [View.label, View.pos, ← ranks, hs, Option.getD_some, look,
    List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hu, Option.some.injEq] at eq
  exact eq

variable {T U : Interpretation A B d}

/-- A profile with m indices suffices to test through length (d+1)m - 1. -/
theorem short (aligned : Aligned T U) (P : JointProfile T.reader U.reader) :
    (∀ w, T.run w = U.run w) ↔
    (∀ w : List A, w.length ≤ (d+1) * P.size - 1 → T.run w = U.run w) := by
  refine ⟨fun h w _ => h w, ?_⟩
  intro small w
  induction hw : w.length using Nat.strongRecOn generalizing w with
  | _ n ih =>
    by_cases h : w.length ≤ (d+1) * P.size - 1
    · exact small w h
    obtain ⟨bs, r, len, whole⟩ := split P.asProfile w (d+1)
      (show (d+1) * P.size ≤ w.length by omega)
    let top : Cut := fun _ => true
    have fullWord : (play bs r top).flatten = w := (play_full bs r).trans whole
    rw [← fullWord, ← T.word, ← U.word]
    apply same_word (aligned _)
    intro s
    -- The untouched block can be different for each slot. Alignment is
    -- used again on the shorter word, whose ranks may have changed.
    obtain ⟨i, hi, out⟩ := missed s.touch bs.length (by rw [len]; exact Nat.lt_succ_of_le s.cost)
    have less := play_lt bs r top i hi
    rw [whole, hw] at less
    have eq := ih _ less _ rfl
    rw [← T.word, ← U.word] at eq
    have ltT : (T.view (play bs r (cut i top))).label s = (T.view (play bs r top)).label s :=
      ((T.machine.refine P.asProfile (fun u v e => ((P.spec u v).mp e).1)).locality
        bs r i top).label s out
    have ltU : (U.view (play bs r (cut i top))).label s = (U.view (play bs r top)).label s :=
      ((U.machine.refine P.asProfile (fun u v e => ((P.spec u v).mp e).2)).locality
        bs r i top).label s out
    rw [← ltT, ← ltU]
    unfold View.label View.pos
    rw [eq, aligned _]

theorem correct [DecidableEq B] (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (aligned : Aligned T U) (P : JointProfile T.reader U.reader) :
    compare_words alphabet ((d+1) * P.size - 1) T.run U.run = true ↔
      ∀ w, T.run w = U.run w := by
  rw [aligned.short P]
  simp only [compare_words, List.all_eq_true, decide_eq_true_eq, words_spec alphabet all]

#print axioms short
#print axioms correct

end Aligned
end Words
