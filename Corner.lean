-- The corner at an idempotent
-- ===========================
-- A core is a matrix c that is idempotent up to matrices raising the grade
-- and satisfies c (1 - c)^h = 0, h the height of the grading. Its unit
-- p = 1 - (1 - c)^h is an idempotent with p c = c p = c. The matrices of
-- the corner at p that differ from p by a raising matrix form a group. A
-- product of h or more matrices that are near c factors through that
-- group: this is the sandwich.
import Matrices

namespace Words.Cover

variable {ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

structure Core (c : Mat ι) : Prop where
  up : Up 0 c
  near : Up 1 (c * c - c)
  dead : c * (1 - c) ^ Graded.height ι = 0

def unit (c : Mat ι) : Mat ι :=
  c * ser (fun _ => 1) (1 - c) (Graded.height ι)

def Near (c y : Mat ι) : Prop := Up 0 y ∧ Up 1 (y - c)

def inv (c y : Mat ι) : Mat ι :=
  unit c * ser (fun _ => 1) (unit c - y) (Graded.height ι)

inductive Pile (c : Mat ι) : Nat → Mat ι → Prop
  | one {y : Mat ι} : Near c y → Pile c 1 y
  | more {n : Nat} {x y : Mat ι} : Pile c n x → Near c y → Pile c (n+1) (x * y)

variable {c x y w : Mat ι} {n : Nat}

open Lean.Grind.Semiring (mul_one one_mul mul_zero zero_mul add_zero)
open Lean.Grind.AddCommMonoid (zero_add)
open Lean.Grind.AddCommGroup (sub_self neg_zero sub_add_cancel sub_eq_zero_iff)
open Lean.Grind.Ring (sub_eq_add_neg mul_neg)

section
omit [Graded ι]
variable {a b e s u v : Mat ι}

private theorem sub_zero (a : Mat ι) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private theorem one_sub_sub (a : Mat ι) : 1 - (1 - a) = a := by grind

private theorem mul_one_sub (k : a * b = 0) : a * (1 - b) = a := by
  rw [sub_eq_add_neg, mul_add, mul_neg, k, neg_zero, add_zero, mul_one]

-- A matrix commutes with the powers of a matrix it commutes with, and the
-- powers of their product are the products of their powers.
private theorem pow_comm (k : a * b = b * a) (n : Nat) : a * b ^ n = b ^ n * a := by
  induction n with
  | zero => rw [pow_zero, mul_one, one_mul]
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, k, mul_assoc]

private theorem mul_pow (k : a * b = b * a) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, ← mul_assoc (b ^ n), ← pow_comm k,
      mul_assoc, ← mul_assoc]

-- The geometric series of b telescopes against 1 - b, on both sides.
private theorem tele_left (k : 1 - b = a) (n : Nat) :
    a * ser (fun _ => 1) b n = 1 - b ^ n := by
  subst k
  induction n with
  | zero => exact (mul_zero _).trans (sub_self 1).symm
  | succ n ih => rw [ser, one_smul, mul_add, ih, pow_succ, ← pow_comm rfl n]; grind

private theorem tele_right (k : 1 - b = a) (n : Nat) :
    ser (fun _ => 1) b n * a = 1 - b ^ n := by
  subst k
  induction n with
  | zero => exact (zero_mul _).trans (sub_self 1).symm
  | succ n ih => rw [ser, one_smul, add_mul, ih, pow_succ]; grind

-- In the corner at an idempotent a, an inverse of 1 - (a - x) inverts x
-- up to a.
private theorem corner_inv (aa : a * a = a) (ax : a * x = x) (xa : x * a = x)
    (l : (1 - (a - x)) * s = 1) (r : s * (1 - (a - x)) = 1) : x * s = a ∧ s * x = a := by
  have i : a * (1 - (a - x)) = a - a * a + a * x := by grind
  have j : (1 - (a - x)) * a = a - a * a + x * a := by grind
  rw [aa, ax, sub_self, zero_add] at i
  rw [aa, xa, sub_self, zero_add] at j
  constructor
  · rw [← i, mul_assoc, l, mul_one]
  · rw [← j, ← mul_assoc, r, one_mul]

-- The identity behind the product of two defects, defined below: e stands
-- for the middle of u * v, and c a c, c b c for the middles of u and v.
private theorem defect_ring (r : c * (u * v) * e = c) (l : e * (u * v) * c = c) :
    (u - u * (c * a * c) * u) * (1 - v * e * u) * (v - v * (c * b * c) * v) =
      u * v - u * v * e * (u * v) := by
  have i : c * u * (1 - v * e * u) = c * u - c * (u * v) * e * u := by grind
  have j : (1 - v * e * u) * v * c = v * c - v * (e * (u * v) * c) := by grind
  rw [r, sub_self] at i
  rw [l, sub_self] at j
  calc (u - u * (c * a * c) * u) * (1 - v * e * u) * (v - v * (c * b * c) * v)
      = u * (1 - v * e * u) * v
        - u * c * a * (c * u * (1 - v * e * u)) * (v - v * (c * b * c) * v)
        - u * ((1 - v * e * u) * v * c) * b * c * v := by grind
    _ = u * v - u * v * e * (u * v) := by rw [i, j]; grind

end

private theorem Up.self : Up n (x - x) := (sub_self x).symm ▸ Up.zero

-- Two matrices that differ from a third by raising matrices differ by a
-- raising matrix.
private theorem Up.diff (a : Up n (x - c)) (b : Up n (y - c)) : Up n (x - y) := by
  have e : x - y = x - c - (y - c) := by grind
  exact e ▸ a.sub b

private theorem Up.nil (a : Up 1 x) : x ^ Graded.height ι = 0 :=
  Up.dead ((a.pow _).weak (Nat.le_of_eq (Nat.one_mul _).symm))

private theorem ser_up (a : Up 0 x) : ∀ n, Up 0 (ser (fun _ => 1) x n)
  | 0 => Up.zero
  | n+1 => (ser_up a n).add ((a.pow n).weak (Nat.zero_le _)).smul

private theorem near_mul (up : Up 0 c) (near : Up 1 (c * c - c)) (a : Near c x) (b : Near c y) :
    Near c (x * y) := by
  have e : x * y - c = (x - c) * y + c * (y - c) + (c * c - c) := by grind
  exact ⟨a.1.mul b.1, e ▸ ((a.2.mul b.1).add (up.mul b.2)).add near⟩

private theorem pow_near (up : Up 0 x) (near : Up 1 (x * x - x)) : ∀ n, Near x (x ^ (n+1))
  | 0 => by rw [pow_succ, pow_zero, one_mul]; exact ⟨up, Up.self⟩
  | n+1 => near_mul up near (pow_near up near n) ⟨up, Up.self⟩

private theorem pow_idem (up : Up 0 x) (near : Up 1 (x * x - x)) :
    ∀ n : Nat, Up 1 (x ^ n * x ^ n - x ^ n)
  | 0 => by rw [pow_zero, mul_one]; exact Up.self
  | n+1 =>
    (near_mul up near (pow_near up near n) (pow_near up near n)).2.diff (pow_near up near n).2

-- A matrix idempotent up to raising matrices has a core among its powers.
theorem Core.make (up : Up 0 x) (near : Up 1 (x * x - x)) :
    Core (x ^ Graded.height ι) := by
  have e : x * (1 - x) = -(x * x - x) := by grind
  have k : x * (1 - x) = (1 - x) * x := by grind
  refine ⟨(up.pow _).weak (Nat.zero_le _), pow_idem up near _, ?_⟩
  rw [← tele_left rfl, mul_pow ((tele_left rfl _).trans (tele_right rfl _).symm), ← mul_assoc,
    ← mul_pow k, e, Up.nil near.neg, zero_mul]

private theorem unit_core (dead : c * (1 - c) ^ Graded.height ι = 0) :
    c * unit c = c ∧ unit c * c = c := by
  constructor
  · rw [unit, tele_left (one_sub_sub c)]; exact mul_one_sub dead
  · rw [unit, mul_assoc, tele_right (one_sub_sub c)]; exact mul_one_sub dead

theorem Core.idem (h : Core c) : unit c * unit c = unit c :=
  (mul_assoc _ _ _).symm.trans (congrArg (· * _) (unit_core h.dead).2)

theorem Core.left (h : Core c) : unit c * c = c := (unit_core h.dead).2

theorem Core.right (h : Core c) : c * unit c = c := (unit_core h.dead).1

theorem Core.self (h : Core c) : Near c c := ⟨h.up, Up.self⟩

theorem Near.mul (h : Core c) (a : Near c x) (b : Near c y) : Near c (x * y) :=
  near_mul h.up h.near a b

private theorem unit_near (h : Core c) : Near c (unit c) := by
  have s := ser_up (Up.sub Up.one h.up) (Graded.height ι)
  have e : -(c * c - c) * ser (fun _ => 1) (1 - c) (Graded.height ι) =
      unit c - c * unit c := by unfold unit; grind
  rw [h.right] at e
  exact ⟨h.up.mul s, e ▸ h.near.neg.mul s⟩

theorem Unip.one (h : Core c) : Unip (unit c) (unit c) := ⟨h.idem, h.idem, Up.self⟩

theorem Unip.core (h : Core c) : Unip (unit c) c :=
  ⟨h.left, h.right, Up.diff Up.self (unit_near h).2⟩

private theorem Unip.near (h : Core c) (a : Unip (unit c) y) : Near c y :=
  ⟨(sub_add_cancel : y - unit c + unit c = y) ▸
    (a.2.2.weak (Nat.zero_le 1)).add (unit_near h).1, a.2.2.diff (Unip.core h).2.2⟩

theorem Unip.wrap (h : Core c) (a : Near c y) : Unip (unit c) (c * y * c) :=
  ⟨by rw [← mul_assoc, ← mul_assoc, h.left], by rw [mul_assoc, h.right],
    ((h.self.mul h a).mul h h.self).2.diff (unit_near h).2⟩

theorem Unip.mul (h : Core c) (a : Unip (unit c) x) (b : Unip (unit c) y) :
    Unip (unit c) (x * y) :=
  ⟨by rw [← mul_assoc, a.1], by rw [mul_assoc, b.2.1],
    (near_mul (unit_near h).1 (h.idem.symm ▸ Up.self) ⟨(a.near h).1, a.2.2⟩
      ⟨(b.near h).1, b.2.2⟩).2⟩

private theorem inv_both (h : Core c) (a : Unip (unit c) x) :
    x * inv c x = unit c ∧ inv c x * x = unit c := by
  have l := tele_left (rfl : 1 - (unit c - x) = _) (Graded.height ι)
  have r := tele_right (rfl : 1 - (unit c - x) = _) (Graded.height ι)
  rw [Up.nil (Up.diff Up.self a.2.2), sub_zero] at l r
  obtain ⟨i, j⟩ := corner_inv h.idem a.1 a.2.1 l r
  exact ⟨by rw [inv, ← mul_assoc, a.2.1, i], by rw [inv, mul_assoc, j, h.idem]⟩

theorem inv_unip (h : Core c) (a : Unip (unit c) x) : Unip (unit c) (inv c x) := by
  obtain ⟨i, j⟩ := inv_both h a
  have z := Up.diff Up.self a.2.2
  have l : unit c * inv c x = inv c x := by rw [inv, ← mul_assoc, h.idem]
  have r : inv c x * unit c = inv c x := by rw [← i, ← mul_assoc, j, l]
  have e : inv c x * (unit c - x) = inv c x * unit c - inv c x * x := by grind
  rw [r, j] at e
  exact ⟨l, r, e ▸ ((unit_near h).1.mul (ser_up (z.weak (Nat.zero_le 1)) _)).mul z⟩

theorem mul_inv (h : Core c) (a : Unip (unit c) x) : x * inv c x = unit c :=
  (inv_both h a).1

theorem inv_mul (h : Core c) (a : Unip (unit c) x) : inv c x * x = unit c :=
  (inv_both h a).2

theorem Pile.near (h : Core c) (a : Pile c n x) : Near c x := by
  induction a with
  | one a => exact a
  | more _ b ih => exact ih.mul h b

-- The middle of a matrix near c, an element of the group, and the defect:
-- what the matrix lacks to be its two copies around its middle.
private def mid (c x : Mat ι) : Mat ι := c * inv c (c * x * c) * c

private def defect (c x : Mat ι) : Mat ι := x - x * mid c x * x

private theorem mid_near (h : Core c) (a : Near c x) : Near c (mid c x) :=
  (((Unip.core h).mul h (inv_unip h (Unip.wrap h a))).mul h (Unip.core h)).near h

private theorem mid_right (h : Core c) (a : Near c x) : c * x * mid c x = c := by
  rw [mid, ← mul_assoc, ← mul_assoc, mul_inv h (Unip.wrap h a), h.left]

private theorem mid_left (h : Core c) (a : Near c x) : mid c x * x * c = c := by
  rw [mid, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc c x c, inv_mul h (Unip.wrap h a),
    h.right]

private theorem defect_near (h : Core c) (a : Near c x) : Up 1 (defect c x) :=
  a.2.diff ((a.mul h (mid_near h a)).mul h a).2

private theorem defect_mul (h : Core c) (a : Near c x) (b : Near c y) :
    defect c (x * y) = defect c x * (1 - y * mid c (x * y) * x) * defect c y :=
  (defect_ring (mid_right h (a.mul h b)) (mid_left h (a.mul h b))).symm

-- The defect of a product of n matrices near c raises the grade by n.
private theorem defect_pile (h : Core c) (a : Pile c n x) : Up n (defect c x) := by
  induction a with
  | one a => exact defect_near h a
  | more p b ih =>
    have q := p.near h
    rw [defect_mul h q b]
    exact (ih.mul (Up.sub Up.one ((b.1.mul (mid_near h (q.mul h b)).1).mul q.1))).mul
      (defect_near h b)

-- A long product of matrices near c is its two copies around its middle.
private theorem defect_dead (h : Core c) (big : Graded.height ι ≤ n) (a : Pile c n x) :
    x * mid c x * x = x :=
  (sub_eq_zero_iff.mp (Up.dead ((defect_pile h a).weak big))).symm

-- Two long products of matrices near c, with any matrix between them,
-- equal their two margins around a matrix of the corner.
theorem sandwich (h : Core c) (big : Graded.height ι ≤ n) (a : Pile c n x) (b : Pile c n y) :
    x * w * y = x * (c * inv c (c * x * c) * (c * (x * w * y) * c) *
      inv c (c * y * c) * c) * y := by
  have e : x * (c * inv c (c * x * c) * (c * (x * w * y) * c) * inv c (c * y * c) * c) * y =
      x * mid c x * x * w * (y * mid c y * y) := by unfold mid; grind
  rw [e, defect_dead h big a, defect_dead h big b]

end Words.Cover
