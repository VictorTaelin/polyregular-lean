-- Polynomials in one rational variable
-- ====================================
-- A polynomial function is the value of a list of coefficients, lowest
-- first. Such functions are closed under sums and products, and one that
-- vanishes at every positive integer vanishes everywhere: divide by t - a
-- at a root a and count down the length of the list.
import Init

namespace Words.Cover

def eval : List Rat → Rat → Rat
  | [], _ => 0
  | c::cs, t => c + t * eval cs t

def plus : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a + b) :: plus p q

def times : List Rat → List Rat → List Rat
  | [], _ => []
  | a::p, q => plus (q.map (a * ·)) (0 :: times p q)

def UniPoly (g : Rat → Rat) : Prop :=
  ∃ cs : List Rat, ∀ t, g t = eval cs t

variable {f g : Rat → Rat}

theorem eval_plus (p q : List Rat) (t : Rat) :
    eval (plus p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => rw [plus, eval, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => exact (Rat.add_zero _).symm
    | cons b q => simp only [plus, eval, ih]; grind

theorem eval_scale (a : Rat) (q : List Rat) (t : Rat) :
    eval (q.map (a * ·)) t = a * eval q t := by
  induction q with
  | nil => exact (Rat.mul_zero a).symm
  | cons b q ih => simp only [List.map_cons, eval, ih]; grind

theorem eval_times (p q : List Rat) (t : Rat) :
    eval (times p q) t = eval p t * eval q t := by
  induction p with
  | nil => exact (Rat.zero_mul _).symm
  | cons a p ih => simp only [times, eval_plus, eval_scale, eval, ih]; grind

theorem UniPoly.const (c : Rat) : UniPoly (fun _ => c) :=
  ⟨[c], fun t => by simp only [eval]; grind⟩

theorem UniPoly.id : UniPoly (fun t => t) :=
  ⟨[0, 1], fun t => by simp only [eval]; grind⟩

theorem UniPoly.add (h : UniPoly f) (k : UniPoly g) :
    UniPoly (fun t => f t + g t) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨plus p q, fun t => by rw [eval_plus, ← hp, ← hq]⟩

theorem UniPoly.mul (h : UniPoly f) (k : UniPoly g) :
    UniPoly (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨times p q, fun t => by rw [eval_times, ← hp, ← hq]⟩

theorem UniPoly.sub (h : UniPoly f) (k : UniPoly g) :
    UniPoly (fun t => f t - g t) := by
  have e : (fun t => f t - g t) = fun t => f t + (-1) * g t := by
    funext t; grind
  rw [e]
  exact h.add ((UniPoly.const (-1)).mul k)

theorem UniPoly.scale (a : Rat) (h : UniPoly f) : UniPoly (fun t => f (a * t)) := by
  obtain ⟨p, hp⟩ := h
  suffices s : ∀ p : List Rat, UniPoly (fun t => eval p (a * t)) by
    obtain ⟨q, hq⟩ := s p
    exact ⟨q, fun t => (hp (a * t)).trans (hq t)⟩
  intro p
  induction p with
  | nil => exact UniPoly.const 0
  | cons c p ih =>
    exact (UniPoly.const c).add (((UniPoly.const a).mul UniPoly.id).mul ih)

-- The value at zero is the constant coefficient, and the rest is t times
-- another polynomial function.
theorem UniPoly.peel (h : UniPoly g) :
    ∃ r, UniPoly r ∧ ∀ t, g t = g 0 + t * r t := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => exact ⟨fun _ => 0, UniPoly.const 0, fun t => by rw [hp, hp 0]; simp only [eval]; grind⟩
  | cons c p =>
    exact ⟨eval p, ⟨p, fun _ => rfl⟩, fun t => by rw [hp, hp 0]; simp only [eval]; grind⟩

theorem eval_divide (p : List Rat) (a : Rat) :
    ∃ q : List Rat, q.length = p.length - 1 ∧
      ∀ t, eval p t = eval p a + (t - a) * eval q t := by
  induction p with
  | nil => exact ⟨[], rfl, fun t => by simp only [eval]; grind⟩
  | cons c p ih =>
    obtain ⟨q, len, hq⟩ := ih
    cases p with
    | nil => exact ⟨[], rfl, fun t => by simp only [eval]; grind⟩
    | cons b p =>
      refine ⟨eval (b::p) a :: q, by simp only [List.length_cons] at len ⊢; omega, ?_⟩
      intro t
      have e := hq t
      simp only [eval] at e ⊢
      grind

theorem eval_roots (p : List Rat) (m : Nat)
    (zero : ∀ n : Nat, m < n → eval p n = 0) (t : Rat) : eval p t = 0 := by
  induction h : p.length generalizing p m with
  | zero => rw [List.length_eq_zero_iff.mp h]; rfl
  | succ k ih =>
    obtain ⟨q, len, hq⟩ := eval_divide p ((m+1 : Nat) : Rat)
    have root := zero (m+1) (Nat.lt_succ_self m)
    have rest : ∀ n : Nat, m+1 < n → eval q n = 0 := by
      intro n lt
      have a := hq n
      rw [zero n (by omega), root, Rat.zero_add] at a
      have ne : (n : Rat) - ((m+1 : Nat) : Rat) ≠ 0 := by
        have : ((m+1 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr lt
        grind
      grind
    rw [hq t, root, ih q (m+1) rest (by omega), Rat.zero_add, Rat.mul_zero]

theorem UniPoly.roots (h : UniPoly g) (zero : ∀ n : Nat, 0 < n → g n = 0)
    (t : Rat) : g t = 0 := by
  obtain ⟨p, hp⟩ := h
  rw [hp]
  exact eval_roots p 0 (fun n lt => by rw [← hp]; exact zero n lt) t

end Words.Cover
