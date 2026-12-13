-- A polynomial chart of the group
-- ===============================
-- A series c 1 ν + c 2 ν² + ... with c 1 = 1 maps the group at an
-- idempotent p, written y = p + ν, into the raising matrices of the
-- corner. It has a polynomial inverse, found by correcting the error h
-- times, each correction raising the grade of the error by one. Along a
-- curve t • μ it starts as t • μ.
import Powers

namespace Words.Cover

open Lean.Grind.Semiring (add_zero zero_mul one_mul add_assoc)
open Lean.Grind.AddCommMonoid (add_comm)
open Lean.Grind.AddCommGroup (sub_self add_sub_cancel sub_add_cancel sub_eq_zero_iff)

variable {ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

def series (c : Nat → Rat) (p y : Mat ι) : Mat ι :=
  ser c (y - p) (Graded.height ι)

def mend (c : Nat → Rat) (p l : Mat ι) : Nat → Mat ι
  | 0 => p + l
  | n+1 => mend c p l n + (l - series c p (mend c p l n))

def exp (c : Nat → Rat) (p l : Mat ι) : Mat ι := mend c p l (Graded.height ι)

variable {c : Nat → Rat} {p y l : Mat ι} {μ : Rat → Mat ι}

variable {x a b : Mat ι} {s : Nat}

section
omit [Graded ι]

-- The series of a polynomial map is a polynomial map.
theorem ser_map (c : Nat → Rat) {G : Mat ι → Mat ι} (h : Map G) :
    ∀ n, Map (fun l => ser c (G l) n)
  | 0 => Map.const 0
  | n+1 => (ser_map c h n).add (Map.smul (c n) (h.pow n))

-- Up to the linear term the series is x.
theorem ser_two (c0 : c 0 = 0) (c1 : c 1 = 1) (x : Mat ι) : ser c x 2 = x := by
  show (0 : Mat ι) + c 0 • (1 : Mat ι) + c 1 • (1 * x) = x
  rw [c0, c1, zero_smul, one_smul, add_zero, one_mul, add_comm, add_zero]

-- The terms from the square on, with two factors x taken out.
theorem ser_shift (c0 : c 0 = 0) (c1 : c 1 = 1) (x : Mat ι) :
    ∀ n, ser c x (n+2) = x + ser (fun i => c (i+2)) x n * x * x
  | 0 => by
    show ser c x 2 = x + 0 * x * x
    rw [ser_two c0 c1, zero_mul, zero_mul, add_zero]
  | n+1 => by
    show ser c x (n+2) + c (n+2) • (x ^ n * x * x) =
      x + (ser (fun i => c (i+2)) x n + c (n+2) • x ^ n) * x * x
    rw [ser_shift c0 c1 x n, add_mul, add_mul, smul_mul, smul_mul, add_assoc]

end

theorem mend_map (c : Nat → Rat) (p : Mat ι) : ∀ n, Map (fun l => mend c p l n)
  | 0 => (Map.const p).add Map.id
  | n+1 => (mend_map c p n).add
    (Map.id.sub (ser_map c ((mend_map c p n).sub (Map.const p)) _))

theorem exp_map (c : Nat → Rat) (p : Mat ι) : Map (fun l => exp c p l) :=
  mend_map c p _

theorem series_left (c0 : c 0 = 0) (idem : p * p = p) (u : Unip p y) :
    p * series c p y = series c p y := ser_left (unip_left idem u) c0 _

theorem series_right (c0 : c 0 = 0) (idem : p * p = p) (u : Unip p y) :
    series c p y * p = series c p y := ser_right (unip_right idem u) c0 _

theorem series_up (c0 : c 0 = 0) (u : Unip p y) : Up 1 (series c p y) :=
  ser_up u.2.2 c0 _

-- A power of a raising matrix raises the grade by its exponent.
theorem Up.high {n : Nat} (u : Up 1 x) (le : s ≤ n) : Up s (x ^ n) :=
  (u.pow n).weak (Nat.le_trans le (Nat.le_of_eq (Nat.one_mul n).symm))

-- The powers of a raising matrix vanish from the height on.
theorem ser_top (c : Nat → Rat) (u : Up 1 x) :
    ser c x (Graded.height ι + 2) = ser c x (Graded.height ι) := by
  have dead (k : Nat) : x ^ (Graded.height ι + k) = 0 :=
    Up.dead (u.high (Nat.le_add_right _ k))
  show ser c x _ + c _ • x ^ (Graded.height ι + 0) + c _ • x ^ (Graded.height ι + 1) = _
  rw [dead, dead, smul_zero, smul_zero, add_zero, add_zero]

-- Raising matrices equal up to grade s: their powers j + 1 are equal up
-- to grade s + j.
theorem pow_near (ua : Up 1 a) (ub : Up 1 b) (ud : Up s (a - b)) :
    ∀ j, ∃ k, Up (s+j) k ∧ a ^ (j+1) = b ^ (j+1) + k
  | 0 => ⟨a - b, ud, by
    show 1 * a = 1 * b + (a - b)
    rw [one_mul, one_mul, add_comm, sub_add_cancel]⟩
  | j+1 => by
    obtain ⟨k, uk, e⟩ := pow_near ua ub ud j
    refine ⟨k * a + b ^ (j+1) * (a - b), (uk.mul ua).add
      (((ub.high (Nat.le_refl _)).mul ud).weak (Nat.le_of_eq (Nat.add_comm s (j+1)))), ?_⟩
    show a ^ (j+1) * a = b ^ (j+1) * b + _
    rw [e]; grind

-- To first order the series is the identity: up to one grade more, the
-- series of two raising matrices differ as the matrices do.
theorem ser_near (c0 : c 0 = 0) (c1 : c 1 = 1) (ua : Up 1 a) (ub : Up 1 b)
    (ud : Up s (a - b)) : ∀ m, Up (s+1) (ser c a (m+2) - ser c b (m+2) - (a - b))
  | 0 => by rw [ser_two c0 c1, ser_two c0 c1, sub_self]; exact Up.zero
  | m+1 => by
    obtain ⟨k, uk, e⟩ := pow_near ua ub ud (m+1)
    have f : ser c a (m+1+2) - ser c b (m+1+2) - (a - b) =
        ser c a (m+2) - ser c b (m+2) - (a - b) + c (m+2) • k := by
      show ser c a (m+2) + c (m+2) • a ^ (m+2) -
        (ser c b (m+2) + c (m+2) • b ^ (m+2)) - (a - b) = _
      rw [e, smul_add]; grind
    rw [f]
    exact (ser_near c0 c1 ua ub ud m).add
      (uk.weak (Nat.add_le_add_left (Nat.le_add_left 1 m) s)).smul

-- One correction raises the grade of the error by one.
theorem mend_step (c0 : c 0 = 0) (c1 : c 1 = 1) (u : Up 1 (y - p))
    (d : Up (s+1) (a - p - (y - p))) :
    Up (s+2) (a + (series c p y - series c p a) - p - (y - p)) := by
  have w : Up 1 (a - p) := by
    rw [← sub_add_cancel (a := a - p) (b := y - p)]
    exact (d.weak (Nat.le_add_left 1 s)).add u
  have g := ser_near c0 c1 w u d (Graded.height ι)
  rw [ser_top c w, ser_top c u] at g
  have e : a + (series c p y - series c p a) - p - (y - p) =
      -(series c p a - series c p y - (a - p - (y - p))) := by grind
  rw [e]; exact g.neg

-- After n corrections the error raises the grade by n + 1.
theorem mend_up (c0 : c 0 = 0) (c1 : c 1 = 1) (u : Unip p y) :
    ∀ n, Up (n+1) (mend c p (series c p y) n - p - (y - p))
  | 0 => by
    show Up 1 (p + series c p y - p - (y - p))
    rw [add_comm p, add_sub_cancel]; exact (series_up c0 u).sub u.2.2
  | n+1 => mend_step c0 c1 u.2.2 (mend_up c0 c1 u n)

theorem exp_series (c0 : c 0 = 0) (c1 : c 1 = 1) (u : Unip p y) :
    exp c p (series c p y) = y := by
  have e : exp c p (series c p y) - p = y - p := sub_eq_zero_iff.mp
    (Up.dead ((mend_up c0 c1 u (Graded.height ι)).weak (Nat.le_succ _)))
  rw [← sub_add_cancel (a := exp c p (series c p y)) (b := p), e, sub_add_cancel]

-- Along p + t • μ t the series is t • μ t plus t² times a curve.
theorem series_curve (c0 : c 0 = 0) (c1 : c 1 = 1) (curve : Curve μ)
    (up : ∀ t, Up 1 (μ t)) :
    ∃ ρ : Rat → Mat ι, Curve ρ ∧
      ∀ t, series c p (p + t • μ t) = t • (μ t + t • ρ t) := by
  refine ⟨fun t => ser (fun i => c (i+2)) (t • μ t) (Graded.height ι) * μ t * μ t,
    ((Curve.map (ser_map _ Map.id _) (Curve.smul UniPoly.id curve)).mul curve).mul curve,
    fun t => ?_⟩
  have e : p + t • μ t - p = t • μ t := by rw [add_comm, add_sub_cancel]
  rw [series, e, ← ser_top c (up t).smul, ser_shift c0 c1, mul_smul, mul_smul,
    smul_mul, smul_add]

end Words.Cover
