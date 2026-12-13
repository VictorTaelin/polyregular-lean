-- Homogeneous forms
-- =================
-- A monomial is a product of entries of a matrix, named by the list of
-- their index pairs. A form of degree n is a rational combination of the
-- monomials of n entries. Forms are closed under sums and products, and
-- under multiplying the matrix by a fixed one on either side.
import Closure

namespace Words.Cover

variable {ι κ : Type}

def mono : List (ι × ι) → Mat ι → Rat
  | [], _ => 1
  | p::k, x => x p.1 p.2 * mono k x

def tuples (l : List κ) : Nat → List (List κ)
  | 0 => [[]]
  | n+1 => l.flatMap (fun a => (tuples l n).map (a :: ·))

def pairs [Enum ι] : List (ι × ι) :=
  Enum.all.flatMap (fun i => Enum.all.map (fun j => (i, j)))

def Form [Enum ι] (n : Nat) (g : Mat ι → Rat) : Prop :=
  ∃ c : List (ι × ι) → Rat,
    ∀ x, g x = sum (tuples pairs n) (fun k => c k * mono k x)

variable {l : List κ} {n m : Nat} {f g : Mat ι → Rat}

theorem tuples_length {k : List κ} (h : k ∈ tuples l n) : k.length = n := by
  induction n generalizing k with
  | zero => rw [List.mem_singleton.mp h]; rfl
  | succ n ih =>
    obtain ⟨a, _, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hk
    rw [← e, List.length_cons, ih hj]

-- A list of pairs built by an injective pairing of two lists without
-- repetition has no repetition.
theorem flat_nodup {μ ν : Type} {l : List κ} {r : List μ} (p : κ → μ → ν)
    (inj : ∀ a b c d, p a b = p c d → a = c ∧ b = d) (hl : l.Nodup)
    (hr : r.Nodup) : (l.flatMap (fun a => r.map (p a))).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, List.Pairwise.imp ?_ hl⟩
  · exact List.Pairwise.map (p a) (fun b d ne e => ne (inj a b a d e).2) hr
  · intro a c ne x hx y hy e
    obtain ⟨b, _, eb⟩ := List.mem_map.mp hx
    obtain ⟨d, _, ed⟩ := List.mem_map.mp hy
    exact ne (inj a b c d (eb.trans (e.trans ed.symm))).1

theorem tuples_nodup (h : l.Nodup) (n : Nat) : (tuples l n).Nodup := by
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih => exact flat_nodup List.cons (fun _ _ _ _ e => List.cons.inj e) h ih

theorem tuples_mem (all : ∀ a, a ∈ l) (k : List κ) : k ∈ tuples l k.length := by
  induction k with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a k ih =>
    exact List.mem_flatMap.mpr ⟨a, all a, List.mem_map.mpr ⟨k, ih, rfl⟩⟩

-- A sum over the tuples of length m + n is a double sum over those of
-- lengths m and n, appended.
theorem tuples_split (l : List κ) (m n : Nat) (F : List κ → Rat) :
    sum (tuples l (m + n)) F =
    sum (tuples l m) (fun k => sum (tuples l n) (fun j => F (k ++ j))) := by
  induction m generalizing F with
  | zero => rw [Nat.zero_add]; exact (Rat.add_zero _).symm
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [tuples, sum_flat, sum_map, ih, List.cons_append]

theorem mono_append (k j : List (ι × ι)) (x : Mat ι) :
    mono (k ++ j) x = mono k x * mono j x := by
  induction k with
  | nil => exact (Rat.one_mul _).symm
  | cons p k ih => rw [List.cons_append, mono, mono, ih, Rat.mul_assoc]

theorem mono_pol (k : List (ι × ι)) : Pol (mono k) := by
  induction k with
  | nil => exact Pol.const 1
  | cons p k ih => exact (Pol.entry p.1 p.2).mul ih

variable [Enum ι]

theorem pairs_nodup : (pairs : List (ι × ι)).Nodup :=
  flat_nodup Prod.mk (fun _ _ _ _ e => Prod.mk.inj e) Enum.nodup Enum.nodup

theorem pairs_mem (p : ι × ι) : p ∈ pairs :=
  List.mem_flatMap.mpr ⟨p.1, Enum.mem _, List.mem_map.mpr ⟨p.2, Enum.mem _, rfl⟩⟩

theorem Form.pol (h : Form n g) : Pol g := by
  obtain ⟨c, e⟩ := h
  rw [funext e]
  exact Pol.sum _ _ (fun k _ => (Pol.const (c k)).mul (mono_pol k))

theorem Form.add (h : Form n f) (k : Form n g) : Form n (fun x => f x + g x) := by
  obtain ⟨c, e⟩ := h
  obtain ⟨d, e'⟩ := k
  exact ⟨fun k => c k + d k, fun x => by simp only [e x, e' x, Rat.add_mul, sum_add]⟩

theorem Form.smul (a : Rat) (h : Form n g) : Form n (fun x => a * g x) := by
  obtain ⟨c, e⟩ := h
  exact ⟨fun k => a * c k, fun x => by simp only [e x, Rat.mul_assoc, sum_mul]⟩

theorem Form.sum {μ : Type} (l : List μ) (F : μ → Mat ι → Rat)
    (h : ∀ k ∈ l, Form n (F k)) : Form n (fun x => sum l (fun k => F k x)) := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun x => (sum_none (fun k _ => Rat.zero_mul _)).symm⟩
  | cons k ks ih =>
    exact (h k List.mem_cons_self).add
      (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

theorem Form.const (a : Rat) : Form 0 (fun _ : Mat ι => a) :=
  ⟨fun _ => a, fun _ => ((Rat.add_zero _).trans (Rat.mul_one a)).symm⟩

theorem Form.mul (h : Form m f) (k : Form n g) :
    Form (m + n) (fun x => f x * g x) := by
  obtain ⟨c, e⟩ := h
  obtain ⟨d, e'⟩ := k
  refine ⟨fun j => c (j.take m) * d (j.drop m), fun x => ?_⟩
  show f x * g x = _
  rw [e, e', tuples_split, ← sum_scale]
  refine sum_congr (fun k hk => ?_)
  rw [← sum_mul]
  refine sum_congr (fun j _ => ?_)
  show _ = c ((k ++ j).take m) * d ((k ++ j).drop m) * mono (k ++ j) x
  rw [List.take_left' (tuples_length hk), List.drop_left' (tuples_length hk),
    mono_append]
  grind

-- A form of a matrix whose entries are forms of degree 1 of x is a form of x.
theorem Form.comp {G : Mat ι → Mat ι} (lin : ∀ i j, Form 1 (fun x => G x i j))
    (h : Form n g) : Form n (fun x => g (G x)) := by
  have base (k : List (ι × ι)) : Form k.length (fun x => mono k (G x)) := by
    induction k with
    | nil => exact Form.const 1
    | cons p k ih =>
      rw [List.length_cons, Nat.add_comm]
      exact (lin p.1 p.2).mul ih
  obtain ⟨c, e⟩ := h
  rw [funext (fun x => e (G x))]
  refine Form.sum _ _ (fun k hk => ?_)
  have b := (base k).smul (c k)
  rw [tuples_length hk] at b
  exact b

variable [DecidableEq ι]

theorem Form.mono (k : List (ι × ι)) : Form k.length (mono k) := by
  refine ⟨fun j => if j = k then 1 else 0, fun x => ?_⟩
  have pick := sum_pick k (fun j => Cover.mono j x)
    (tuples_nodup pairs_nodup k.length) (tuples_mem pairs_mem k)
  rw [← pick]
  refine sum_congr (fun j _ => ?_)
  show _ = (if j = k then 1 else 0) * Cover.mono j x
  by_cases e : j = k
  · rw [ite_eq_left e, ite_eq_left e, Rat.one_mul]
  · rw [ite_eq_right e, ite_eq_right e, Rat.zero_mul]

theorem Form.entry (i j : ι) : Form 1 (fun x : Mat ι => x i j) := by
  have e : (fun x : Mat ι => x i j) = Cover.mono [(i, j)] :=
    funext (fun x => (Rat.mul_one _).symm)
  rw [e]
  exact Form.mono [(i, j)]

theorem Form.left (a : Mat ι) (h : Form n g) : Form n (fun x => g (a * x)) :=
  h.comp (fun i j => Form.sum _ _ (fun m _ => (Form.entry m j).smul (a i m)))

theorem Form.right (a : Mat ι) (h : Form n g) : Form n (fun x => g (x * a)) :=
  h.comp (fun i j => Form.sum _ _
    (fun m _ => (Form.entry i m).mul (Form.const (a m j))))

end Words.Cover
