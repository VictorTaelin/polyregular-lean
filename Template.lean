-- Templates
-- =========
-- A template is x₀ y₁⁺ x₁ … yᵣ⁺ xᵣ: literal words xᵢ and loops yᵢ. Its member
-- at n repeats the i-th loop n(i-1)+1 times. A loop of a reader is a word
-- whose unmarked action on the states is idempotent. The size counts every
-- letter and every loop, so it bounds the number of loops too.
import Automata

namespace Words

structure Template (A : Type) where
  head : List A
  tail : List (List A × List A)

variable {A B : Type} {d : Nat}

def power (y : List A) : Nat → List A
  | 0 => []
  | k+1 => y ++ power y k

def unroll : List (List A × List A) → (Nat → Nat) → List A
  | [], _ => []
  | (y,x)::ps, n => power y (n 0 + 1) ++ x ++ unroll ps (fun i => n (i+1))

def span : List (List A × List A) → Nat
  | [] => 0
  | (y,x)::ps => y.length + x.length + 1 + span ps

def Template.word (τ : Template A) (n : Nat → Nat) : List A :=
  τ.head ++ unroll τ.tail n

def Template.size (τ : Template A) : Nat :=
  τ.head.length + span τ.tail

def DFA.Loop (R : DFA A B) (y : List A) : Prop :=
  ∀ q, q < R.count → R.silent (y ++ y) q = R.silent y q

def Template.Loops (τ : Template A) (R : DFA A B) : Prop :=
  ∀ p ∈ τ.tail, R.Loop p.1

def Interpretation.Tagged (T : Interpretation A B d) (t : Nat) : Prop :=
  ∀ w s, (T.view w).live s → s.tag < t

theorem power_length (y : List A) (k : Nat) :
    (power y k).length = y.length * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem unroll_length (ps : List (List A × List A)) (n : Nat → Nat) (m : Nat)
    (le : ∀ i, n i ≤ m) : (unroll ps n).length ≤ span ps * (m+1) := by
  induction ps generalizing n with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    have rest := ih (fun i => n (i+1)) (fun i => le (i+1))
    have loop : y.length * (n 0 + 1) ≤ y.length * (m+1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (le 0))
    have fixed : x.length ≤ x.length * (m+1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    rw [unroll, span, List.length_append, List.length_append, power_length,
      Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

theorem Template.word_length (τ : Template A) (n : Nat → Nat) (m : Nat)
    (le : ∀ i, n i ≤ m) : (τ.word n).length ≤ τ.size * (m+1) := by
  have rest := unroll_length τ.tail n m le
  have fixed : τ.head.length ≤ τ.head.length * (m+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  rw [Template.word, Template.size, List.length_append, Nat.add_mul]
  omega

theorem span_count (ps : List (List A × List A)) : ps.length ≤ span ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => obtain ⟨y,x⟩ := p; rw [List.length_cons, span]; omega

theorem Template.size_count (τ : Template A) : τ.tail.length ≤ τ.size :=
  Nat.le_trans (span_count τ.tail) (Nat.le_add_left _ _)

end Words
