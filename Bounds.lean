-- Rational bounds
-- ===============
-- The center contributes one. For t ≥ C³+1 the cost of a hit at distance
-- t is at most C³/(t-1) − C³/t, enough even if every position is a hit.
import Kernel

namespace Words

variable {x y a b c : Rat}

theorem sq_nonneg (x : Rat) : 0 ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · have h := Rat.mul_nonneg hx hx
    grind
  · have h := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem multiply (h : a ≤ b) (k : x ≤ y) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a*x ≤ b*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hx)
    (Rat.mul_le_mul_of_nonneg_left k (by grind))

theorem cube_le (h : a ≤ b) (ha : 0 ≤ a) : a^3 ≤ b^3 := by
  have h2 := multiply h h ha ha
  have h3 := multiply h2 h (Rat.mul_nonneg ha ha) ha
  grind

theorem div_pos (h : 0 < a) (k : 0 < b) : 0 < a/b := by
  have eq := Rat.div_mul_cancel (a := a) (b := b) (by grind)
  apply Classical.byContradiction
  intro no
  have le := Rat.mul_le_mul_of_nonneg_right (a := a/b) (b := 0) (c := b)
    (by grind) (by grind)
  grind

theorem kernel_bound (n : Nat) (hx : 0 ≤ x) (ux : x ≤ 1) :
    0 ≤ (kernel n x).1 ∧ x * (kernel n x).1 ≤ 1 := by
  have eq := kernel_law n x
  obtain ⟨p,q,h⟩ : ∃ p q, kernel n x = (p,q) := ⟨_, _, rfl⟩
  rw [h] at eq ⊢
  dsimp only at eq ⊢
  have pos : 0 ≤ p * (1 - x*p) := by
    rw [eq]; exact Rat.mul_nonneg (by grind) (sq_nonneg _)
  have le : 0 ≤ p := by
    apply Classical.byContradiction
    intro no
    have xp := Rat.mul_le_mul_of_nonneg_left (a := p) (b := 0) (by grind) hx
    have np := Rat.mul_pos (a := -p) (b := 1 - x*p) (by grind) (by grind)
    grind
  refine ⟨le, ?_⟩
  by_cases hp : p = 0
  · rw [hp, Rat.mul_zero]; decide
  have ge := Rat.le_of_mul_le_mul_left (a := 0) (b := 1 - x*p)
    (c := p) (by grind) (by grind)
  grind

theorem not_zero (h : 0 < x) : x ≠ 0 := by
  intro eq; rw [eq] at h; exact (by decide : ¬(0 : Rat) < 0) h

theorem center (n : Nat) (N z : Rat) : weight n N z z = 1 := by
  have hn : 0 ≤ (n : Rat) := by
    simpa only [cast_zero] using Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  have h := Rat.mul_pos (a := (n : Rat)+1) (b := (n : Rat)+1) (by grind) (by grind)
  have eq := Rat.div_mul_cancel (a := 1) (b := ((n : Rat)+1)^2) (not_zero (by grind))
  simp only [weight, spike, Rat.sub_self, Rat.zero_mul, kernel_center]
  rw [Rat.mul_comm (((n : Rat)+1)^2), eq]
  grind

theorem spike_bound (n : Nat) {N t C : Rat} (ht : 0 < t) (le : t ≤ N)
    (hN : N ≤ ((n : Rat)+1)^2 * C^2) :
    0 ≤ spike n N t ∧ t * spike n N t ≤ C^2 := by
  have pos : 0 < N := by grind
  have hn : 0 ≤ (n : Rat) := by
    simpa only [cast_zero] using Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  have hm : 0 < ((n : Rat)+1)^2 := by
    have h := Rat.mul_pos (a := (n : Rat)+1) (b := (n : Rat)+1) (by grind) (by grind)
    grind
  let x := t * (1/N)
  let p := (kernel n x).1
  let m := ((n : Rat)+1)^2
  have eq : x*N = t := by
    dsimp [x]; rw [Rat.mul_assoc, Rat.div_mul_cancel (by grind), Rat.mul_one]
  have xp : 0 ≤ x := Rat.mul_nonneg (by grind)
    (by have := div_pos (a := 1) (by grind) pos; grind)
  have xl : x ≤ 1 := Rat.le_of_mul_le_mul_right (c := N) (by grind) pos
  obtain ⟨p0, p1⟩ : 0 ≤ p ∧ x*p ≤ 1 := kernel_bound n xp xl
  change 0 ≤ p*(1/m) ∧ t*(p*(1/m)) ≤ C^2
  have factor : (1/m)*m = 1 := Rat.div_mul_cancel (not_zero hm)
  have ub : t*p ≤ N := by
    have h := Rat.mul_le_mul_of_nonneg_right p1 (Rat.le_of_lt pos)
    rw [← eq]; grind
  refine ⟨Rat.mul_nonneg p0 ?_, Rat.le_of_mul_le_mul_right (c := m) ?_ hm⟩
  · have := div_pos (a := 1) (b := m) (by grind) hm; grind
  · have eq' : t*(p*(1/m))*m = t*p := by
      rw [Rat.mul_assoc, Rat.mul_assoc, factor, Rat.mul_one]
    change N ≤ m*C^2 at hN
    grind

theorem weight_sign (n : Nat) (N z i : Rat) (h : z+1 ≤ i) :
    weight n N z i ≤ 0 := by
  let f := spike n N (i-z)
  have h0 : 0 ≤ f^6 := by have := sq_nonneg (f^3); grind
  have h1 := Rat.mul_le_mul_of_nonneg_right (a := 1-(i-z)) (b := 0) (by grind) h0
  change (1-(i-z))*f^6 ≤ 0
  grind

theorem tail_cost {t f C : Rat} (hC : 0 < C) (ht : C^3 + 1 ≤ t)
    (hf : 0 ≤ f) (hb : t*f ≤ C^2) :
    C^3/t - C^3/(t-1) ≤ (1-t)*f^6 := by
  have cp : 0 < C^3 := by have := Rat.mul_pos (Rat.mul_pos hC hC) hC; grind
  have tp : 0 < t := by grind
  have rp : 0 < t-1 := by grind
  have z0 := Rat.mul_nonneg (Rat.le_of_lt tp) hf
  have u : t*f^2 ≤ C := by
    apply Rat.le_of_mul_le_mul_right _ tp
    have a := multiply hb hb z0 z0
    have b := Rat.mul_le_mul_of_nonneg_right (a := C^3) (b := t)
      (by grind) (Rat.le_of_lt hC)
    grind
  have v := cube_le u (Rat.mul_nonneg (Rat.le_of_lt tp) (sq_nonneg f))
  have r : (t-1)*(t-1) ≤ t*t := multiply (by grind) (by grind) (by grind) (by grind)
  have q : 0 ≤ f^6 := by have := sq_nonneg (f^3); grind
  have w := Rat.mul_le_mul_of_nonneg_right r (Rat.mul_nonneg (Rat.le_of_lt tp) q)
  have x := Rat.div_mul_cancel (a := C^3) (b := t) (by grind)
  have y := Rat.div_mul_cancel (a := C^3) (b := t-1) (by grind)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos tp rp)
  have lhs : (C^3/t-C^3/(t-1))*(t*(t-1)) = -(C^3) := by
    have dist (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
    rw [dist, ← Rat.mul_assoc, x, Rat.mul_comm t (t-1),
      ← Rat.mul_assoc, y]
    grind
  rw [lhs]
  grind

end Words
