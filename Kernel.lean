-- A polynomial spike
-- ==================
-- Write 1 − 2xP = cos(mθ), Q sin(θ) = sin(mθ), cos(θ) = 1 − 2x.
-- The invariant below proves the needed bounds by ring algebra over ℚ.
import Cube

namespace Words

def Poly (d : Nat) (p : Rat → Rat) : Prop :=
  ∀ (a : List Nat) (c : Nat) (f : Score),
    Degree a c f → Degree a (c * d) (fun x => p (f x))

def kernel : Nat → Rat → Rat × Rat
  | 0, _ => (1, 1)
  | n+1, x =>
    let (p,q) := kernel n x
    (1 + (1 - 2*x)*p + (2 - 2*x)*q, 1 - 2*x*p + (1 - 2*x)*q)

def spike (n : Nat) (N t : Rat) : Rat :=
  (kernel n (t * (1 / N))).1 * (1 / ((n : Rat) + 1)^2)

def weight (n : Nat) (N z i : Rat) : Rat :=
  (1 - (i - z)) * (spike n N (i - z))^6

theorem cast_zero : ((0 : Nat) : Rat) = 0 := rfl

theorem cast_one : ((1 : Nat) : Rat) = 1 := rfl

variable {p q : Rat → Rat} {d e : Nat}

theorem Poly.const (c : Rat) : Poly d (fun _ => c) := fun _ _ _ _ => .const _

theorem Poly.var : Poly 1 (fun x => x) := by
  intro a c f h
  rw [Nat.mul_one]; exact h

theorem Poly.add (u : Poly d p) (v : Poly d q) :
    Poly d (fun x => p x + q x) := fun a c f h => (u a c f h).add (v a c f h)

theorem Poly.mul (u : Poly d p) (v : Poly e q) :
    Poly (d + e) (fun x => p x * q x) := by
  intro a c f h
  rw [Nat.mul_add]
  exact (u a c f h).mul (v a c f h)

theorem Poly.sub (u : Poly d p) (v : Poly d q) :
    Poly d (fun x => p x - q x) := by
  have h := u.add (v.mul (Poly.const (d := 0) (-1)))
  have eq : (fun x => p x - q x) = (fun x => p x + q x * -1) := by
    funext x
    grind
  rw [eq]
  exact h

theorem Poly.pow (u : Poly d p) (m : Nat) :
    Poly (d*m) (fun x => (p x)^m) := by
  induction m with
  | zero =>
    have eq : (fun x => (p x)^0) = (fun _ => (1 : Rat)) := by
      funext x
      exact Rat.pow_zero _
    rw [eq]; exact .const _
  | succ m ih =>
    simp only [Nat.mul_succ, Rat.pow_succ]
    exact ih.mul u

theorem kernel_degree (n : Nat) (u : Poly 1 p) :
    Poly n (fun x => (kernel n (p x)).1) ∧
    Poly n (fun x => (kernel n (p x)).2) := by
  induction n with
  | zero => exact ⟨Poly.const 1, Poly.const 1⟩
  | succ n ih =>
    have a := (Poly.const (d := 0) 2).mul u
    have b := (Poly.const 1).sub a
    have c := (Poly.const 2).sub a
    have fst := ((Poly.const 1).add (b.mul ih.1)).add (c.mul ih.2)
    have snd := ((Poly.const 1).sub (a.mul ih.1)).add (b.mul ih.2)
    simp only [Nat.zero_add, Nat.add_comm 1 n] at fst snd
    exact ⟨fst, snd⟩

theorem weight_degree (n : Nat) (N z : Rat) :
    Poly (1 + n*6) (weight n N z) := by
  have t := Poly.var.sub (Poly.const z)
  have k := kernel_degree n (t.mul (Poly.const (d := 0) (1/N)))
  have s := k.1.mul (Poly.const (d := 0) (1 / ((n : Rat)+1)^2))
  exact ((Poly.const 1).sub t).mul (s.pow 6)

theorem kernel_center (n : Nat) :
    kernel n 0 = (((n : Rat)+1)^2, (n : Rat)+1) := by
  induction n with
  | zero => simp only [kernel, cast_zero]; apply Prod.ext <;> grind
  | succ n ih =>
    simp only [kernel, ih, Rat.natCast_add, cast_one]
    apply Prod.ext <;> grind

theorem kernel_law (n : Nat) (x : Rat) :
    let (p,q) := kernel n x
    p * (1 - x*p) = (1 - x)*q^2 := by
  induction n with
  | zero => simp only [kernel]; grind
  | succ n ih =>
    simp only [kernel]
    obtain ⟨p,q,h⟩ : ∃ p q, kernel n x = (p,q) := ⟨_, _, rfl⟩
    rw [h] at ih ⊢
    dsimp only at ih ⊢
    grind

end Words
