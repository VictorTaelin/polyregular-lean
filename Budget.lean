-- Effective degree budget
-- =======================
-- Set B = |M|+2 and C = 12BDA. A counterexample longer than K splits
-- into more blocks than a length-(2H+1) marker and its weight can touch.
import Separation

namespace Words

def scale (B D A : Nat) := 12 * B * D * A

def window (C : Nat) := 2 * (C^3+1)

def cost (D C j : Nat) := D * (1 + window C + (1 + j*6))

def limit (B D A : Nat) :=
  2 * B * (D * (window (scale B D A) + 2) + 1)

def order (B D n : Nat) := n / (12 * B * D)

variable {A B C D n N : Nat}

theorem scale_pos (b : 0 < B) (d : 0 < D) (a : 0 < A) :
    0 < scale B D A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) b) d) a

theorem cost_gt (C j : Nat) : D ≤ cost D C j := by
  have h := Nat.mul_le_mul_left D (show 1 ≤ 1 + window C + (1 + j*6) by omega)
  rw [Nat.mul_one] at h
  exact h

theorem budget (b : 0 < B) (long : limit B D A < n) :
    cost D (scale B D A) (order B D n) < n / B := by
  let j := order B D n
  let k := cost D (scale B D A) j
  have eq : 2 * ((k+1)*B) = limit B D A + j*(12*B*D) := by
    unfold k limit cost
    grind
  have fit : j*(12*B*D) ≤ n := Nat.div_mul_le_self _ _
  change k+1 ≤ n / B
  exact (Nat.le_div_iff_mul_le b).mpr (by omega)

theorem output_bound (b : 0 < B) (d : 0 < D) (a : 0 < A)
    (length : N ≤ A*n*n) :
    (N : Rat) ≤ ((order B D n : Rat)+1)^2 * (scale B D A : Rat)^2 := by
  let j := order B D n
  let t := 12*B*D
  have tp : 0 < t := Nat.mul_pos (Nat.mul_pos (by decide) b) d
  have ub : n ≤ (j+1)*t := by
    have m := Nat.mod_lt n tp
    have e : n%t + t*j = n := Nat.mod_add_div _ _
    rw [Nat.succ_mul, Nat.mul_comm j t]
    omega
  have aa : A ≤ A*A := by
    have h := Nat.mul_le_mul_left A a
    rw [Nat.mul_one] at h; exact h
  have h := Nat.mul_le_mul (Nat.mul_le_mul aa ub) ub
  have eq : A*A*((j+1)*t)*((j+1)*t) = (j+1)^2 * (scale B D A)^2 := by
    unfold scale t; grind
  rw [eq] at h
  have lift := Rat.natCast_le_natCast.mpr (Nat.le_trans length h)
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_add, cast_one] at lift
  exact lift

end Words
