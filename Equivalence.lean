-- Deciding quadratic polyregular equivalence
-- =========================================
-- Inputs are marked-position interpretations with finite unmarked profiles.
-- Only the first machine needs a supplied quadratic bound. The algorithm
-- evaluates the actual word functions; it never computes a rational weight.
import Witness
import Automata

namespace Words

variable {A B : Type} {d e : Nat} {M N : Profile A}

def words (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => [] :: alphabet.flatMap (fun a => (words alphabet k).map (a :: ·))

theorem words_spec (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (k : Nat) (w : List A) : w ∈ words alphabet k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      rw [words, List.mem_cons, List.mem_flatMap, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro (bad|⟨b,_,h⟩)
        · cases bad
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        cases eq
        exact (ih _).mp hv
      · intro le
        exact .inr ⟨a, all a, List.mem_map.mpr ⟨w, (ih w).mpr le, rfl⟩⟩

def compare_words [DecidableEq B] (alphabet : List A) (k : Nat)
    (f g : List A → List B) : Bool :=
  (words alphabet k).all (fun w => decide (f w = g w))

theorem correct [DecidableEq B] (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Machine A B d M) (U : Machine A B e N) {a : Nat}
    (pos : 0 < a) (quad : Quadratic T a) :
    compare_words alphabet (bound M N d e a) T.run U.run = true ↔
      ∀ w, T.run w = U.run w := by
  rw [finite_witness T U pos quad]
  simp only [compare_words, List.all_eq_true, decide_eq_true_eq, words_spec alphabet all]

def equivalent [DecidableEq B] (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Machine A B d M) (U : Machine A B e N) (a : Nat)
    (pos : 0 < a) (quad : Quadratic T a) :
    Decidable (∀ w, T.run w = U.run w) :=
  if h : compare_words alphabet (bound M N d e a) T.run U.run = true then
    .isTrue ((correct alphabet all T U pos quad).mp h)
  else
    .isFalse (fun eq => h ((correct alphabet all T U pos quad).mpr eq))

def polyregular [DecidableEq B] (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Interpretation A B d) (U : Interpretation A B e) (a : Nat)
    (pos : 0 < a)
    (quad : ∀ w : List A, 0 < w.length → (T.run w).length ≤ a*w.length*w.length) :
    Decidable (∀ w, T.run w = U.run w) :=
  equivalent alphabet all T.machine U.machine a pos quad

#print axioms polyregular
#print axioms finite_witness
#print axioms correct
#print axioms equivalent

end Words
