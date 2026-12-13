-- Rational matrices
-- =================
-- Finite sums over a list of indices, and square matrices indexed by a
-- type whose elements are all listed once. Matrices form a ring, here
-- registered for grind, with rational scalars. A grade on the indices
-- filters them: Up r holds for a matrix that raises the grade by r or
-- more wherever it is not zero. A model sends words to matrices that
-- never lower the grade.
import Init

namespace Words.Cover

class Enum (ι : Type) where
  all : List ι
  mem : ∀ i, i ∈ all
  nodup : all.Nodup

class Graded (ι : Type) where
  grade : ι → Nat
  height : Nat
  low : ∀ i, grade i < height

def Mat (ι : Type) : Type := ι → ι → Rat

def sum {κ : Type} : List κ → (κ → Rat) → Rat
  | [], _ => 0
  | k::ks, f => f k + sum ks f

variable {κ μ : Type} {l : List κ} {f g : κ → Rat}

theorem sum_congr (h : ∀ k ∈ l, f k = g k) : sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    rw [sum, sum, h k List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem k hj))]

theorem sum_zero (l : List κ) : sum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons k ks ih => rw [sum, ih, Rat.add_zero]

theorem sum_none (h : ∀ k ∈ l, f k = 0) : sum l f = 0 :=
  (sum_congr h).trans (sum_zero l)

theorem sum_add (l : List κ) (f g : κ → Rat) :
    sum l (fun k => f k + g k) = sum l f + sum l g := by
  induction l with
  | nil => exact (Rat.add_zero 0).symm
  | cons k ks ih => simp only [sum, ih]; grind

theorem sum_sub (l : List κ) (f g : κ → Rat) :
    sum l (fun k => f k - g k) = sum l f - sum l g := by
  induction l with
  | nil => exact (Rat.sub_self).symm
  | cons k ks ih => simp only [sum, ih]; grind

theorem sum_mul (l : List κ) (c : Rat) (f : κ → Rat) :
    sum l (fun k => c * f k) = c * sum l f := by
  induction l with
  | nil => exact (Rat.mul_zero c).symm
  | cons k ks ih => simp only [sum, ih]; grind

theorem sum_scale (l : List κ) (f : κ → Rat) (c : Rat) :
    sum l (fun k => f k * c) = sum l f * c := by
  induction l with
  | nil => exact (Rat.zero_mul c).symm
  | cons k ks ih => simp only [sum, ih]; grind

theorem sum_swap (l : List κ) (m : List μ) (f : κ → μ → Rat) :
    sum l (fun k => sum m (fun j => f k j)) =
    sum m (fun j => sum l (fun k => f k j)) := by
  induction l with
  | nil => exact (sum_zero m).symm
  | cons k ks ih => simp only [sum, ih, sum_add]

theorem sum_append (l m : List κ) (f : κ → Rat) :
    sum (l ++ m) f = sum l f + sum m f := by
  induction l with
  | nil => exact (Rat.zero_add _).symm
  | cons k ks ih => simp only [List.cons_append, sum, ih]; grind

theorem sum_map (l : List κ) (g : κ → μ) (f : μ → Rat) :
    sum (l.map g) f = sum l (fun k => f (g k)) := by
  induction l with
  | nil => rfl
  | cons k ks ih => rw [List.map_cons, sum, sum, ih]

theorem sum_flat (l : List κ) (g : κ → List μ) (f : μ → Rat) :
    sum (l.flatMap g) f = sum l (fun k => sum (g k) f) := by
  induction l with
  | nil => rfl
  | cons k ks ih => rw [List.flatMap_cons, sum_append, sum, ih]

theorem sum_pick [DecidableEq κ] (k : κ) (f : κ → Rat) (nodup : l.Nodup)
    (mem : k ∈ l) : sum l (fun j => if j = k then f j else 0) = f k := by
  induction l with
  | nil => cases mem
  | cons a as ih =>
    obtain ⟨out, rest⟩ := List.nodup_cons.mp nodup
    rw [sum]
    by_cases e : a = k
    · subst e
      rw [ite_eq_left rfl, sum_none, Rat.add_zero]
      intro j hj
      exact ite_eq_right (fun (e : j = a) => out (e ▸ hj))
    · rw [ite_eq_right e, Rat.zero_add]
      exact ih rest ((List.mem_cons.mp mem).resolve_left (fun h => e h.symm))

section
variable {ι : Type}

def diag [DecidableEq ι] (c : Rat) : Mat ι := fun i j => if i = j then c else 0

instance : Add (Mat ι) := ⟨fun x y i j => x i j + y i j⟩
instance : Sub (Mat ι) := ⟨fun x y i j => x i j - y i j⟩
instance : Neg (Mat ι) := ⟨fun x i j => - x i j⟩
instance : SMul Rat (Mat ι) := ⟨fun c x i j => c * x i j⟩
instance [Enum ι] : Mul (Mat ι) :=
  ⟨fun x y i k => sum Enum.all (fun j => x i j * y j k)⟩
instance [DecidableEq ι] : NatCast (Mat ι) := ⟨fun n => diag n⟩
instance [DecidableEq ι] : IntCast (Mat ι) := ⟨fun n => diag n⟩
instance [DecidableEq ι] (n : Nat) : OfNat (Mat ι) n := ⟨diag n⟩

variable (x y z : Mat ι) (c e : Rat) (i j : ι)

theorem add_apply : (x + y) i j = x i j + y i j := rfl
theorem sub_apply : (x - y) i j = x i j - y i j := rfl
theorem neg_apply : (-x) i j = - x i j := rfl
theorem smul_apply : (c • x) i j = c * x i j := rfl

theorem one_smul : (1 : Rat) • x = x := by
  funext i j; exact Rat.one_mul _

theorem smul_smul : c • (e • x) = (c * e) • x := by
  funext i j; exact (Rat.mul_assoc _ _ _).symm

theorem smul_add : c • (x + y) = c • x + c • y := by
  funext i j; exact Rat.mul_add _ _ _

theorem add_smul : (c + e) • x = c • x + e • x := by
  funext i j; exact Rat.add_mul _ _ _

section
variable [DecidableEq ι]

theorem zero_apply : (0 : Mat ι) i j = 0 := by
  change (if i = j then ((0 : Nat) : Rat) else 0) = 0
  split <;> rfl

theorem one_apply : (1 : Mat ι) i j = if i = j then 1 else 0 := rfl

theorem zero_smul : (0 : Rat) • x = 0 := by
  funext i j; rw [smul_apply, zero_apply, Rat.zero_mul]

theorem smul_zero : c • (0 : Mat ι) = 0 := by
  funext i j; rw [smul_apply, zero_apply, Rat.mul_zero]

end

section
variable [Enum ι]

theorem mul_apply : (x * y) i j = sum Enum.all (fun k => x i k * y k j) := rfl

theorem mul_assoc : x * y * z = x * (y * z) := by
  funext i l
  simp only [mul_apply]
  have a (k : ι) : sum Enum.all (fun j => x i j * y j k) * z k l =
      sum Enum.all (fun j => x i j * (y j k * z k l)) := by
    rw [← sum_scale]; exact sum_congr (fun j _ => Rat.mul_assoc _ _ _)
  have b (j : ι) : x i j * sum Enum.all (fun k => y j k * z k l) =
      sum Enum.all (fun k => x i j * (y j k * z k l)) := (sum_mul _ _ _).symm
  simp only [a, b]
  exact sum_swap _ _ _

theorem mul_add : x * (y + z) = x * y + x * z := by
  funext i k
  simp only [mul_apply, add_apply, Rat.mul_add, sum_add]

theorem add_mul : (x + y) * z = x * z + y * z := by
  funext i k
  simp only [mul_apply, add_apply, Rat.add_mul, sum_add]

theorem smul_mul : (c • x) * y = c • (x * y) := by
  funext i k
  simp only [mul_apply, smul_apply, Rat.mul_assoc, sum_mul]

theorem mul_smul : x * (c • y) = c • (x * y) := by
  funext i k
  simp only [mul_apply, smul_apply, ← sum_mul]
  exact sum_congr (fun j _ => by grind)

end

variable [DecidableEq ι] [Enum ι]

instance : SMul Nat (Mat ι) := ⟨fun n x => (n : Mat ι) * x⟩
instance : SMul Int (Mat ι) := ⟨fun n x => (n : Mat ι) * x⟩

def Mat.pow (x : Mat ι) : Nat → Mat ι
  | 0 => 1
  | n+1 => Mat.pow x n * x

instance : HPow (Mat ι) Nat (Mat ι) := ⟨Mat.pow⟩

theorem diag_mul : diag c * x = c • x := by
  funext i k
  have pick := sum_pick i (fun j => c * x j k) Enum.nodup (Enum.mem i)
  rw [mul_apply, smul_apply, ← pick]
  apply sum_congr
  intro j _
  unfold diag
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e.symm]
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm), Rat.zero_mul]

theorem mul_diag : x * diag c = c • x := by
  funext i k
  have pick := sum_pick k (fun j => c * x i j) Enum.nodup (Enum.mem k)
  rw [mul_apply, smul_apply, ← pick]
  apply sum_congr
  intro j _
  unfold diag
  by_cases e : j = k
  · rw [ite_eq_left e, ite_eq_left e, e, Rat.mul_comm]
  · rw [ite_eq_right e, ite_eq_right e, Rat.mul_zero]

instance : Lean.Grind.Ring (Mat ι) where
  add_zero x := by funext i j; rw [add_apply, zero_apply, Rat.add_zero]
  add_comm x y := by funext i j; exact Rat.add_comm _ _
  add_assoc x y z := by funext i j; exact Rat.add_assoc _ _ _
  mul_assoc x y z := mul_assoc x y z
  mul_one x := (mul_diag x _).trans (one_smul x)
  one_mul x := (diag_mul x _).trans (one_smul x)
  left_distrib x y z := mul_add x y z
  right_distrib x y z := add_mul x y z
  zero_mul x := (diag_mul x _).trans (zero_smul x)
  mul_zero x := (mul_diag x _).trans (zero_smul x)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    funext i j
    change (if i = j then ((n+1 : Nat) : Rat) else 0) =
      (if i = j then (n : Rat) else 0) + (if i = j then ((1 : Nat) : Rat) else 0)
    split
    · exact Rat.natCast_add n 1
    · exact (Rat.add_zero 0).symm
  neg_add_cancel x := by
    funext i j; rw [add_apply, neg_apply, zero_apply]; exact Rat.neg_add_cancel _
  sub_eq_add_neg x y := by funext i j; exact Rat.sub_eq_add_neg _ _
  neg_zsmul k x := by
    change diag (((-k : Int)) : Rat) * x = - (diag ((k : Int) : Rat) * x)
    funext i j
    rw [diag_mul, diag_mul, neg_apply, smul_apply, smul_apply, Rat.intCast_neg,
      Rat.neg_mul]
  intCast_neg k := by
    funext i j
    change (if i = j then (((-k : Int)) : Rat) else 0) =
      - (if i = j then ((k : Int) : Rat) else 0)
    split
    · exact Rat.intCast_neg k
    · exact Rat.neg_zero.symm


def ser (c : Nat → Rat) (x : Mat ι) : Nat → Mat ι
  | 0 => 0
  | n+1 => ser c x n + c n • x ^ n

theorem pow_succ (n : Nat) : x ^ (n+1) = x ^ n * x := rfl

theorem pow_zero : x ^ 0 = 1 := rfl

end

theorem sum_some {κ : Type} {l : List κ} {f : κ → Rat} (h : sum l f ≠ 0) :
    ∃ k, k ∈ l ∧ f k ≠ 0 :=
  Classical.byContradiction fun no => h (sum_none fun k hk =>
    Classical.byContradiction fun ne => no ⟨k, hk, ne⟩)

section
variable {ι : Type} [Graded ι] {x y : Mat ι} {c : Rat} {r s : Nat}

def Up (r : Nat) (x : Mat ι) : Prop :=
  ∀ i j, x i j ≠ 0 → Graded.grade i + r ≤ Graded.grade j

theorem Up.weak (h : Up r x) (le : s ≤ r) : Up s x :=
  fun i j ne => Nat.le_trans (Nat.add_le_add_left le _) (h i j ne)

theorem Up.add (h : Up r x) (k : Up r y) : Up r (x + y) := by
  intro i j ne
  by_cases e : x i j = 0
  · refine k i j (fun z => ne ?_)
    rw [add_apply, e, z, Rat.add_zero]
  · exact h i j e

theorem Up.smul (h : Up r x) : Up r (c • x) :=
  fun i j ne => h i j (fun z => ne (by rw [smul_apply, z, Rat.mul_zero]))

theorem Up.neg (h : Up r x) : Up r (-x) :=
  fun i j ne => h i j (fun z => ne (by rw [neg_apply, z, Rat.neg_zero]))

theorem Up.sub (h : Up r x) (k : Up r y) : Up r (x - y) := by
  intro i j ne
  by_cases e : x i j = 0
  · refine k i j (fun z => ne ?_)
    rw [sub_apply, e, z, Rat.sub_self]
  · exact h i j e

theorem Up.mul [Enum ι] (h : Up r x) (k : Up s y) : Up (r + s) (x * y) := by
  intro i j ne
  obtain ⟨m, _, hm⟩ := sum_some ne
  have a := h i m (fun z => hm (by rw [z, Rat.zero_mul]))
  have b := k m j (fun z => hm (by rw [z, Rat.mul_zero]))
  omega

variable [DecidableEq ι]

theorem Up.zero : Up r (0 : Mat ι) :=
  fun i j ne => absurd (zero_apply i j) ne

theorem Up.one : Up 0 (1 : Mat ι) := by
  intro i j ne
  by_cases e : i = j
  · rw [e]; exact Nat.le_refl _
  · exact absurd (ite_eq_right e) ne

theorem Up.dead (h : Up (Graded.height ι) x) : x = 0 := by
  funext i j
  rw [zero_apply]
  apply Classical.byContradiction
  intro ne
  have a := h i j ne
  have b := Graded.low j
  omega

theorem Up.pow [Enum ι] (h : Up r x) (n : Nat) : Up (r * n) (x ^ n) := by
  induction n with
  | zero => exact Up.one
  | succ n ih => rw [Nat.mul_succ]; exact ih.mul h

end

-- The elements of the corner at an idempotent p that differ from p by a
-- matrix raising the grade: a group with unit p.
def Unip {ι : Type} [Enum ι] [Graded ι] (p y : Mat ι) : Prop :=
  p * y = y ∧ y * p = y ∧ Up 1 (y - p)

-- Finite rational combinations of the matrices of a set.
def Lin {ι : Type} (s : Mat ι → Prop) (x : Mat ι) : Prop :=
  ∃ l : List (Rat × Mat ι), (∀ p ∈ l, s p.2) ∧
    ∀ i j, x i j = sum l (fun p => p.1 * p.2 i j)

-- A morphism from words to matrices that never lowers the grade, with a
-- finite coloring of the words, a congruence, that decides it up to
-- matrices raising the grade.
structure Model (A ι : Type) [DecidableEq ι] [Enum ι] [Graded ι] where
  J : List A → Mat ι
  color : List A → Nat
  colors : Nat
  unit : J [] = 1
  mult : ∀ u v, J (u ++ v) = J u * J v
  up : ∀ u, Up 0 (J u)
  few : ∀ u, color u < colors
  left : ∀ u v z, color u = color v → color (z ++ u) = color (z ++ v)
  right : ∀ u v z, color u = color v → color (u ++ z) = color (v ++ z)
  same : ∀ u v, color u = color v → Up 1 (J u - J v)

end Words.Cover
