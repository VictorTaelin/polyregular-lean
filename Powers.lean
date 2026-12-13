-- Rational powers in the corner
-- =============================
-- For y in the group at an idempotent p, the powers of y are the values
-- at the positive integers of pw p y, a curve: its entries are polynomial
-- in the exponent, through the binomial polynomials. The curve satisfies
-- pw (t+1) = pw t * y at every rational t, so pw (-1) is the inverse of
-- y. It leaves p along its slope, whose value at 0 is the logarithm of y.
import Closure

namespace Words.Cover

def binom (t : Rat) : Nat → Rat
  | 0 => 1
  | i+1 => binom t i * (t - i) / (i + 1)

-- binom t i = t * rate t i for i > 0
def rate (t : Rat) : Nat → Rat
  | 0 => 0
  | 1 => 1
  | i+2 => rate t (i+1) * (t - (i + 1 : Nat)) / (i + 2 : Nat)

theorem binom_step (t : Rat) (i : Nat) :
    binom t (i+1) * (i + 1) = binom t i * (t - i) := by
  have pos := @Rat.natCast_nonneg i
  exact Rat.div_mul_cancel (by grind)

theorem binom_pascal (t : Rat) (i : Nat) :
    binom (t + 1) (i+1) = binom t (i+1) + binom t i := by
  induction i with
  | zero =>
    show 1 * (t + 1 - (0 : Nat)) / ((0 : Nat) + 1) = 1 * (t - (0 : Nat)) / ((0 : Nat) + 1) + 1
    grind
  | succ i ih =>
    have step := binom_step t i
    have pos := @Rat.natCast_nonneg i
    have cast := Rat.natCast_add i 1
    show binom (t + 1) (i+1) * (t + 1 - (i + 1 : Nat)) / ((i + 1 : Nat) + 1) =
      binom t (i+1) * (t - (i + 1 : Nat)) / ((i + 1 : Nat) + 1) + binom t (i+1)
    rw [ih]
    grind

theorem binom_rate (t : Rat) (i : Nat) : binom t (i+1) = t * rate t (i+1) := by
  induction i with
  | zero =>
    show 1 * (t - (0 : Nat)) / ((0 : Nat) + 1) = t * 1
    grind
  | succ i ih =>
    show binom t (i+1) * (t - (i + 1 : Nat)) / ((i + 1 : Nat) + 1) =
      t * (rate t (i+1) * (t - (i + 1 : Nat)) / (i + 2 : Nat))
    have cast := Rat.natCast_add (i+1) 1
    rw [ih]
    grind

theorem binom_poly (i : Nat) : UniPoly (fun t => binom t i) := by
  induction i with
  | zero => exact UniPoly.const 1
  | succ i ih =>
    exact (ih.mul (UniPoly.id.sub (UniPoly.const i))).mul (UniPoly.const (i + 1 : Rat)⁻¹)

theorem rate_poly (i : Nat) : UniPoly (fun t => rate t i) := by
  cases i with
  | zero => exact UniPoly.const 0
  | succ i =>
    induction i with
    | zero => exact UniPoly.const 1
    | succ i ih =>
      exact (ih.mul (UniPoly.id.sub (UniPoly.const (i + 1 : Nat)))).mul
        (UniPoly.const ((i + 2 : Nat) : Rat)⁻¹)

-- Without grades there are no indices.
theorem height_zero {ι : Type} [Graded ι] (h : Graded.height ι = 0) (x z : Mat ι) : x = z :=
  funext fun i => absurd (Graded.low i) (by omega)

section
variable {ι : Type} [DecidableEq ι] [Enum ι] {p n : Mat ι} {c : Nat → Rat}

theorem ser_curve {c : Rat → Nat → Rat} (h : ∀ i, UniPoly (fun t => c t i))
    (x : Mat ι) (k : Nat) : Curve (fun t => ser (c t) x k) := by
  induction k with
  | zero => exact Curve.const 0
  | succ k ih => exact ih.add (Curve.smul (h k) (Curve.const (x ^ k)))

theorem pow_left (l : p * n = n) (i : Nat) : p * n ^ (i+1) = n ^ (i+1) := by
  induction i with
  | zero => rw [pow_succ, pow_zero, Lean.Grind.Semiring.one_mul, l]
  | succ i ih => rw [pow_succ n (i+1), ← mul_assoc, ih]

theorem pow_right (r : n * p = n) (i : Nat) : n ^ (i+1) * p = n ^ (i+1) := by
  rw [pow_succ, mul_assoc, r]

-- A series without constant term stays in the corner.
theorem ser_left (l : p * n = n) (c0 : c 0 = 0) (k : Nat) :
    p * ser c n k = ser c n k := by
  induction k with
  | zero => exact Lean.Grind.Semiring.mul_zero p
  | succ k ih =>
    rw [ser, mul_add, mul_smul, ih]
    cases k with
    | zero => rw [c0, zero_smul, zero_smul]
    | succ k => rw [pow_left l]

theorem ser_right (r : n * p = n) (c0 : c 0 = 0) (k : Nat) :
    ser c n k * p = ser c n k := by
  induction k with
  | zero => exact Lean.Grind.Semiring.zero_mul p
  | succ k ih =>
    rw [ser, add_mul, smul_mul, ih]
    cases k with
    | zero => rw [c0, zero_smul, zero_smul]
    | succ k => rw [pow_right r]

theorem ser_slope (l : p * n = n) (t : Rat) (k : Nat) :
    p * ser (binom t) n (k+1) = p + t • ser (rate t) n (k+1) := by
  induction k with
  | zero =>
    show p * (0 + (1 : Rat) • 1) = p + t • (0 + (0 : Rat) • 1)
    rw [one_smul, zero_smul, Lean.Grind.Semiring.add_zero, smul_zero]
    grind
  | succ k ih =>
    show p * (ser (binom t) n (k+1) + binom t (k+1) • n ^ (k+1)) =
      p + t • (ser (rate t) n (k+1) + rate t (k+1) • n ^ (k+1))
    rw [mul_add, mul_smul, ih, pow_left l, binom_rate, smul_add, smul_smul]
    exact Lean.Grind.Semiring.add_assoc _ _ _

-- Multiplying the partial sums by p + n shifts the exponent, up to the
-- last term on each side.
theorem ser_succ (idem : p * p = p) (r : n * p = n) (t : Rat) (k : Nat) :
    p * ser (binom t) n k * (p + n) + binom t k • (p * n ^ k) =
    p * ser (binom (t + 1)) n k + binom (t + 1) k • (p * n ^ k) := by
  induction k with
  | zero =>
    show p * 0 * (p + n) + (1 : Rat) • (p * 1) = p * 0 + (1 : Rat) • (p * 1)
    grind
  | succ k ih =>
    have a : p * n ^ k * p = p * n ^ k := by
      cases k with
      | zero => rw [pow_zero, Lean.Grind.Semiring.mul_one, idem]
      | succ k => rw [mul_assoc, pow_right r]
    have q : p * n ^ k * (p + n) = p * n ^ k + p * n ^ (k+1) := by
      rw [mul_add, a, pow_succ, mul_assoc]
    show p * (ser (binom t) n k + binom t k • n ^ k) * (p + n) +
        binom t (k+1) • (p * n ^ (k+1)) =
      p * (ser (binom (t + 1)) n k + binom (t + 1) k • n ^ k) +
        binom (t + 1) (k+1) • (p * n ^ (k+1))
    rw [mul_add p (ser (binom t) n k), add_mul, mul_smul, smul_mul, q, smul_add,
      mul_add p (ser (binom (t + 1)) n k), mul_smul, ← ih, binom_pascal, add_smul]
    grind

end

variable {ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

def pw (p y : Mat ι) (t : Rat) : Mat ι :=
  p * ser (binom t) (y - p) (Graded.height ι)

def slope (p y : Mat ι) (t : Rat) : Mat ι :=
  ser (rate t) (y - p) (Graded.height ι)

def log (p y : Mat ι) : Mat ι := slope p y 0

variable {p y n : Mat ι} {c : Nat → Rat}

theorem unip_left (idem : p * p = p) (u : Unip p y) : p * (y - p) = y - p := by
  have e : p * (y - p) = p * y - p * p := by grind
  rw [e, u.1, idem]

theorem unip_right (idem : p * p = p) (u : Unip p y) : (y - p) * p = y - p := by
  have e : (y - p) * p = y * p - p * p := by grind
  rw [e, u.2.1, idem]

-- A series without constant term in a matrix raising the grade raises it.
theorem ser_up (up : Up 1 n) (c0 : c 0 = 0) (k : Nat) : Up 1 (ser c n k) := by
  induction k with
  | zero => exact Up.zero
  | succ k ih =>
    refine ih.add ?_
    cases k with
    | zero => rw [c0, zero_smul]; exact Up.zero
    | succ k => exact ((up.pow (k+1)).weak (by omega)).smul

theorem slope_left (idem : p * p = p) (u : Unip p y) (t : Rat) :
    p * slope p y t = slope p y t := ser_left (unip_left idem u) rfl _

theorem slope_right (idem : p * p = p) (u : Unip p y) (t : Rat) :
    slope p y t * p = slope p y t := ser_right (unip_right idem u) rfl _

theorem slope_up (u : Unip p y) (t : Rat) : Up 1 (slope p y t) := ser_up u.2.2 rfl _

theorem pw_slope (idem : p * p = p) (u : Unip p y) (t : Rat) :
    pw p y t = p + t • slope p y t := by
  unfold pw slope
  cases e : Graded.height ι with
  | zero => exact height_zero e _ _
  | succ k => exact ser_slope (unip_left idem u) t k

theorem pw_unip (idem : p * p = p) (u : Unip p y) (t : Rat) :
    Unip p (pw p y t) := by
  rw [pw_slope idem u]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_add, mul_smul, idem, slope_left idem u]
  · rw [add_mul, smul_mul, idem, slope_right idem u]
  · have e : p + t • slope p y t - p = t • slope p y t := by grind
    rw [e]
    exact (slope_up u t).smul

theorem pw_zero (idem : p * p = p) (u : Unip p y) : pw p y 0 = p := by
  rw [pw_slope idem u, zero_smul]
  exact Lean.Grind.Semiring.add_zero p

theorem pw_succ (idem : p * p = p) (u : Unip p y) (t : Rat) :
    pw p y (t + 1) = pw p y t * y := by
  have dead : (y - p) ^ Graded.height ι = 0 :=
    Up.dead ((u.2.2.pow _).weak (Nat.le_of_eq (Nat.one_mul _).symm))
  have e : p + (y - p) = y := by grind
  have s := ser_succ idem (unip_right idem u) t (Graded.height ι)
  rw [dead, Lean.Grind.Semiring.mul_zero, smul_zero, smul_zero,
    Lean.Grind.Semiring.add_zero, Lean.Grind.Semiring.add_zero, e] at s
  exact s.symm

theorem pw_nat (idem : p * p = p) (u : Unip p y) (n : Nat) :
    pw p y ((n + 1 : Nat) : Rat) = y ^ (n + 1) := by
  induction n with
  | zero =>
    have e : ((0 + 1 : Nat) : Rat) = 0 + 1 := Rat.natCast_add 0 1
    rw [e, pw_succ idem u, pw_zero idem u, u.1, pow_succ, pow_zero,
      Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    have e : ((n + 1 + 1 : Nat) : Rat) = ((n + 1 : Nat) : Rat) + 1 := Rat.natCast_add _ 1
    rw [e, pw_succ idem u, ih, pow_succ y (n+1)]

theorem pw_curve (p y : Mat ι) : Curve (fun t => pw p y t) :=
  (Curve.const p).mul (ser_curve binom_poly (y - p) _)

theorem slope_curve (p y : Mat ι) : Curve (fun t => slope p y t) :=
  ser_curve rate_poly (y - p) _

end Words.Cover
