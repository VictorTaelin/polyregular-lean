-- Polynomial closure
-- ==================
-- Polynomial functions of the entries of a matrix, and the closure of a set
-- of matrices: the common zeros of the polynomial functions that vanish on
-- it. Closure commutes with products and with polynomial maps. A curve is a
-- family of matrices with polynomial entries in one rational parameter; a
-- curve that meets a closed set at every positive integer lies in it.
import Matrices
import Roots

namespace Words.Cover

variable {ι : Type}

inductive Pol : (Mat ι → Rat) → Prop
  | const (c : Rat) : Pol (fun _ => c)
  | entry (i j : ι) : Pol (fun x => x i j)
  | add {f g : Mat ι → Rat} : Pol f → Pol g → Pol (fun x => f x + g x)
  | mul {f g : Mat ι → Rat} : Pol f → Pol g → Pol (fun x => f x * g x)

def Cl (s : Mat ι → Prop) (x : Mat ι) : Prop :=
  ∀ f, Pol f → (∀ y, s y → f y = 0) → f x = 0

def Map (G : Mat ι → Mat ι) : Prop :=
  ∀ i j, Pol (fun x => G x i j)

def Curve (γ : Rat → Mat ι) : Prop :=
  ∀ i j, UniPoly (fun t => γ t i j)

def blend : List (Mat ι → Rat) → Rat → Mat ι → Rat
  | [], _, _ => 0
  | c::cs, t, x => c x + t * blend cs t x

variable {κ : Type} {f g : Mat ι → Rat} {G H : Mat ι → Mat ι}
  {s r : Mat ι → Prop} {x y : Mat ι} {γ δ : Rat → Mat ι} {c : Rat → Rat}

theorem UniPoly.sum (l : List κ) (F : κ → Rat → Rat)
    (h : ∀ k ∈ l, UniPoly (F k)) : UniPoly (fun t => sum l (fun k => F k t)) := by
  induction l with
  | nil => exact UniPoly.const 0
  | cons k ks ih =>
    exact (h k List.mem_cons_self).add
      (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

theorem Pol.sub (h : Pol f) (k : Pol g) : Pol (fun x => f x - g x) := by
  have e : (fun x => f x - g x) = fun x => f x + (-1) * g x := by
    funext x; grind
  rw [e]
  exact h.add ((Pol.const (-1)).mul k)

theorem Pol.sum (l : List κ) (F : κ → Mat ι → Rat) (h : ∀ k ∈ l, Pol (F k)) :
    Pol (fun x => sum l (fun k => F k x)) := by
  induction l with
  | nil => exact Pol.const 0
  | cons k ks ih =>
    exact (h k List.mem_cons_self).add
      (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

theorem Pol.comp (h : Pol f) (m : Map G) : Pol (fun x => f (G x)) := by
  induction h with
  | const c => exact .const c
  | entry i j => exact m i j
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem Pol.curve (h : Pol f) (k : Curve γ) : UniPoly (fun t => f (γ t)) := by
  induction h with
  | const c => exact .const c
  | entry i j => exact k i j
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem blend_add (p q : List (Mat ι → Rat)) (hp : ∀ c ∈ p, Pol c)
    (hq : ∀ c ∈ q, Pol c) : ∃ r : List (Mat ι → Rat), (∀ c ∈ r, Pol c) ∧
      ∀ t x, blend r t x = blend p t x + blend q t x := by
  induction p generalizing q with
  | nil => exact ⟨q, hq, fun t x => (Rat.zero_add _).symm⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨a::p, hp, fun t x => (Rat.add_zero _).symm⟩
    | cons b q =>
      obtain ⟨r, pol, eq⟩ := ih q (fun c hc => hp c (List.mem_cons_of_mem a hc))
        (fun c hc => hq c (List.mem_cons_of_mem b hc))
      refine ⟨(fun x => a x + b x) :: r, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with e|h
        · rw [e]
          exact (hp a List.mem_cons_self).add (hq b List.mem_cons_self)
        · exact pol c h
      · intro t x
        simp only [blend, eq]; grind

theorem blend_scale (a : Mat ι → Rat) (ha : Pol a) (q : List (Mat ι → Rat))
    (hq : ∀ c ∈ q, Pol c) : ∃ r : List (Mat ι → Rat), (∀ c ∈ r, Pol c) ∧
      ∀ t x, blend r t x = a x * blend q t x := by
  induction q with
  | nil => exact ⟨[], hq, fun t x => (Rat.mul_zero _).symm⟩
  | cons b q ih =>
    obtain ⟨r, pol, eq⟩ := ih (fun c hc => hq c (List.mem_cons_of_mem b hc))
    refine ⟨(fun x => a x * b x) :: r, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with e|h
      · rw [e]; exact ha.mul (hq b List.mem_cons_self)
      · exact pol c h
    · intro t x
      simp only [blend, eq]; grind

theorem blend_mul (p q : List (Mat ι → Rat)) (hp : ∀ c ∈ p, Pol c)
    (hq : ∀ c ∈ q, Pol c) : ∃ r : List (Mat ι → Rat), (∀ c ∈ r, Pol c) ∧
      ∀ t x, blend r t x = blend p t x * blend q t x := by
  induction p with
  | nil => exact ⟨[], hp, fun t x => (Rat.zero_mul _).symm⟩
  | cons a p ih =>
    obtain ⟨r, pol, eq⟩ := ih (fun c hc => hp c (List.mem_cons_of_mem a hc))
    obtain ⟨u, upol, ueq⟩ := blend_scale a (hp a List.mem_cons_self) q hq
    have shift : ∀ c ∈ (fun _ => (0 : Rat)) :: r, Pol c := by
      intro c hc
      rcases List.mem_cons.mp hc with e|h
      · rw [e]; exact .const 0
      · exact pol c h
    obtain ⟨v, vpol, veq⟩ := blend_add u _ upol shift
    refine ⟨v, vpol, ?_⟩
    intro t x
    simp only [veq, ueq, blend, eq]; grind

-- A polynomial function of t • x splits by degree: its value is a
-- polynomial in t whose coefficients are polynomial functions of x.
theorem Pol.graded (h : Pol f) : ∃ cs : List (Mat ι → Rat),
    (∀ c ∈ cs, Pol c) ∧ ∀ t x, f (t • x) = blend cs t x := by
  induction h with
  | const c =>
    refine ⟨[fun _ => c], ?_, fun t x => by simp only [blend]; grind⟩
    intro b hb
    rw [List.mem_singleton.mp hb]; exact .const c
  | entry i j =>
    refine ⟨[fun _ => 0, fun x => x i j], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e|h
      · rw [e]; exact .const 0
      · rw [List.mem_singleton.mp h]; exact .entry i j
    · intro t x
      simp only [blend, smul_apply]; grind
  | add _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    obtain ⟨r, hr, er⟩ := blend_add p q hp hq
    exact ⟨r, hr, fun t x => by rw [er, ← ep, ← eq]⟩
  | mul _ _ ih jh =>
    obtain ⟨p, hp, ep⟩ := ih
    obtain ⟨q, hq, eq⟩ := jh
    obtain ⟨r, hr, er⟩ := blend_mul p q hp hq
    exact ⟨r, hr, fun t x => by rw [er, ← ep, ← eq]⟩

theorem Map.id : Map (fun x : Mat ι => x) := fun i j => .entry i j

theorem Map.const (y : Mat ι) : Map (fun _ => y) := fun i j => .const (y i j)

theorem Map.add (h : Map G) (k : Map H) : Map (fun x => G x + H x) :=
  fun i j => (h i j).add (k i j)

theorem Map.sub (h : Map G) (k : Map H) : Map (fun x => G x - H x) :=
  fun i j => (h i j).sub (k i j)

theorem Map.smul (a : Rat) (h : Map G) : Map (fun x => a • G x) :=
  fun i j => (Pol.const a).mul (h i j)

theorem Map.comp (h : Map G) (k : Map H) : Map (fun x => G (H x)) :=
  fun i j => (h i j).comp k

theorem Curve.const (y : Mat ι) : Curve (fun _ => y) :=
  fun i j => UniPoly.const (y i j)

theorem Curve.add (h : Curve γ) (k : Curve δ) : Curve (fun t => γ t + δ t) :=
  fun i j => (h i j).add (k i j)

theorem Curve.sub (h : Curve γ) (k : Curve δ) : Curve (fun t => γ t - δ t) :=
  fun i j => (h i j).sub (k i j)

theorem Curve.smul (a : UniPoly c) (h : Curve γ) : Curve (fun t => c t • γ t) :=
  fun i j => a.mul (h i j)

theorem Curve.scale (a : Rat) (h : Curve γ) : Curve (fun t => γ (a * t)) :=
  fun i j => (h i j).scale a

theorem Curve.map (m : Map G) (h : Curve γ) : Curve (fun t => G (γ t)) :=
  fun i j => (m i j).curve h

theorem Cl.base (h : s x) : Cl s x := fun _ _ zero => zero x h

theorem Cl.mono (sub : ∀ y, s y → r y) (h : Cl s x) : Cl r x :=
  fun f pol zero => h f pol (fun y sy => zero y (sub y sy))

theorem Cl.trans (sub : ∀ y, s y → Cl r y) (h : Cl s x) : Cl r x :=
  fun f pol zero => h f pol (fun y sy => sub y sy f pol zero)

theorem Cl.map (m : Map G) (h : Cl s x) :
    Cl (fun y => ∃ z, s z ∧ y = G z) (G x) :=
  fun _ pol zero => h _ (pol.comp m) (fun z sz => zero _ ⟨z, sz, rfl⟩)

theorem Cl.curve (h : Curve γ) (on : ∀ n : Nat, 0 < n → Cl s (γ n)) (t : Rat) :
    Cl s (γ t) :=
  fun f pol zero => (pol.curve h).roots (fun n pos => on n pos f pol zero) t

section
variable [Enum ι]

theorem Map.mul (h : Map G) (k : Map H) : Map (fun x => G x * H x) :=
  fun i j => Pol.sum _ _ (fun m _ => (h i m).mul (k m j))

theorem Curve.mul (h : Curve γ) (k : Curve δ) : Curve (fun t => γ t * δ t) :=
  fun i j => UniPoly.sum _ _ (fun m _ => (h i m).mul (k m j))

theorem Cl.mul (h : Cl s x) (k : Cl r y) :
    Cl (fun z => ∃ a b, s a ∧ r b ∧ z = a * b) (x * y) := by
  intro _ pol zero
  refine k _ (pol.comp ((Map.const x).mul Map.id)) ?_
  intro b rb
  refine h _ (pol.comp (Map.id.mul (Map.const b))) ?_
  intro a sa
  exact zero _ ⟨a, b, sa, rb, rfl⟩

end

theorem Map.pow [DecidableEq ι] [Enum ι] (h : Map G) (n : Nat) :
    Map (fun x => G x ^ n) := by
  induction n with
  | zero => exact Map.const 1
  | succ n ih => exact ih.mul h

theorem Curve.pow [DecidableEq ι] [Enum ι] (h : Curve γ) (n : Nat) :
    Curve (fun t => γ t ^ n) := by
  induction n with
  | zero => exact Curve.const 1
  | succ n ih => exact ih.mul h

end Words.Cover
