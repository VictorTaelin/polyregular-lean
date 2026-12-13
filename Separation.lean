-- Separating two different words
-- ==============================
-- The factor 1−t has a useful sign. After the first mismatch all hits on
-- the other word can only help, so only one side needs a gap.
import Weights

namespace Words
noncomputable section
open scoped Classical

variable {B : Type} {u v : List B}

def credit (H k : Nat) : Rat := (H : Rat) / (max H k : Nat)

theorem cast_pos {m : Nat} (h : 0 < m) : 0 < (m : Rat) := by
  simpa only [cast_zero] using Rat.natCast_lt_natCast.mpr h

theorem credit_pos {H : Nat} (h : H > 0) (k : Nat) : 0 < credit H k :=
  div_pos (cast_pos h) (cast_pos (by omega))

theorem credit_zero {H : Nat} (h : H > 0) : credit H 0 = 1 := by
  have pos := cast_pos h
  unfold credit
  rw [Nat.max_eq_left (Nat.zero_le _)]
  have eq := Rat.div_mul_cancel (a := (H : Rat)) (b := (H : Rat)) (by grind)
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind) pos)
    (Rat.le_of_mul_le_mul_right (by grind) pos)

theorem tail_bound (n N C i k : Nat) (pos : 0 < C) (le : i+k+1 ≤ N)
    (big : C^3 ≤ k) (bound : (N : Rat) ≤ ((n : Rat)+1)^2 * (C : Rat)^2) :
    credit (C^3) (k+1) - credit (C^3) k ≤ weight n N i (i+k+1 : Nat) := by
  let t := ((i+k+1 : Nat) : Rat) - i
  have eq : t = ((k+1 : Nat) : Rat) := by
    unfold t; simp only [Rat.natCast_add]; grind
  have ht : 0 < t := by rw [eq]; exact cast_pos (Nat.succ_pos _)
  have ub : t ≤ (N : Rat) := by rw [eq]; exact Rat.natCast_le_natCast.mpr (by omega)
  have lo : (C : Rat)^3 + 1 ≤ t := by
    rw [eq, Rat.natCast_add, cast_one, ← Rat.natCast_pow]
    have h := Rat.natCast_le_natCast.mpr big
    grind
  obtain ⟨h, q⟩ := spike_bound n ht ub bound
  have r := tail_cost (cast_pos pos) lo h q
  unfold credit
  rw [Nat.max_eq_right (show C^3 ≤ k+1 by omega), Nat.max_eq_right big, Rat.natCast_pow]
  have sub : t-1 = (k : Rat) := by rw [eq, Rat.natCast_add, cast_one]; grind
  change _ ≤ (1-t) * (spike n N t)^6
  rw [← eq, ← sub]; exact r

theorem separate (n C i : Nat) (pos : 0 < C) (le : i ≤ u.length)
    (len : u.length = v.length) (ne : look u i ≠ look v i)
    (before : ∀ j, j < i → look u j = look v j) (sparse : Sparse (C^3) u i)
    (bound : (u.length : Rat) ≤ ((n : Rat)+1)^2 * (C : Rat)^2) :
    let P := back u i
    let L := 2*(C^3+1)+1
    let W := weight n u.length i
    measure P L W u ≠ measure P L W v := by
  intro P L W
  let f := entry P L W u
  let g := entry P L W v
  have cp : 0 < C^3 := Nat.pow_pos pos
  have pre : total i f = total i g := by
    apply total_congr
    intro k hk
    dsimp [f, g, entry]
    rw [hit_before before hk]
  have fi : f i = 1 := by
    have hit : Hit P L u i := fun _ _ => rfl
    unfold f entry W
    rw [bit_true hit, center, Rat.one_mul]
  have gi : g i = 0 := by
    have miss : ¬Hit P L v i := fun h => ne ((h 0 (by dsimp [L]; omega)).symm)
    unfold g entry
    rw [bit_false miss, Rat.zero_mul]
  have step (k : Nat) (hk : i+k+1 ≤ u.length) :
      credit (C^3) (k+1) - credit (C^3) k ≤ f (i+k+1) - g (i+k+1) := by
    have sign : W (i+k+1 : Nat) ≤ 0 := by
      apply weight_sign
      rw [Rat.natCast_add, cast_one]
      have h := Rat.natCast_le_natCast.mpr (Nat.le_add_right i k)
      grind
    have gv : g (i+k+1) ≤ 0 := by
      unfold g entry bit
      split
      · rw [Rat.one_mul]; exact sign
      · rw [Rat.zero_mul]; grind
    by_cases big : C^3 ≤ k
    · have hb := tail_bound n u.length C i k pos hk big bound
      have fv : W (i+k+1 : Nat) ≤ f (i+k+1) := by
        unfold f entry bit
        split
        · rw [Rat.one_mul]; grind
        · rw [Rat.zero_mul]; exact sign
      change _ ≤ W (i+k+1 : Nat) at hb
      grind
    · have miss : ¬Hit P L u (i+k+1) := sparse (k+1) (by omega) (by omega)
      have fv : f (i+k+1) = 0 := by
        unfold f entry; rw [bit_false miss, Rat.zero_mul]
      have same : credit (C^3) (k+1) = credit (C^3) k := by
        unfold credit
        rw [Nat.max_eq_left (show k+1 ≤ C^3 by omega),
          Nat.max_eq_left (show k ≤ C^3 by omega)]
      grind
  have rec_total (m : Nat) (g : Nat → Rat) : total (m+1) g = total m g + g m := rfl
  have loss (k : Nat) (hk : i+k ≤ u.length) :
      credit (C^3) k ≤ total (i+k+1) f - total (i+k+1) g := by
    induction k with
    | zero =>
      simp only [total, pre, fi, gi, credit_zero cp]
      grind
    | succ k ih =>
      rw [← Nat.add_assoc, rec_total (i+k+1) f, rec_total (i+k+1) g]
      have a := ih (by omega)
      have b := step k (by omega)
      grind
  have lower := loss (u.length-i) (by omega)
  rw [Nat.add_sub_of_le le] at lower
  have positive := credit_pos cp (u.length-i)
  intro eq
  unfold measure at eq
  rw [← len] at eq
  change total (u.length+1) f = total (u.length+1) g at eq
  grind

theorem distinguished (n C : Nat) (pos : 0 < C) (len : u.length = v.length)
    (bound : (u.length : Rat) ≤ ((n : Rat)+1)^2 * (C : Rat)^2)
    (agree : ∀ P W, Poly (1+n*6) W →
      measure P (2*(C^3+1)+1) W u = measure P (2*(C^3+1)+1) W v) :
    u = v := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i, le, diff, pre⟩ := first_diff len ne
  rcases sparse_or (C^3) diff pre with a|b
  · exact separate n C i pos le len diff pre a bound
      (agree (back u i) _ (weight_degree n u.length i))
  · rw [len] at le bound
    exact separate n C i pos le len.symm (Ne.symm diff)
      (fun j h => (pre j h).symm) b bound
      (agree (back v i) _ (weight_degree n v.length i)).symm

end
end Words
