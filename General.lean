-- Deciding polyregular equivalence in every dimension
-- ===================================================
-- Inputs are marked-position interpretations with finitely many tags. No
-- growth bound is supplied. A difference appears on a short word: first on
-- a bounded template, then at bounded exponents of that template.
import Cover
import Descent
import Equivalence

namespace Words

variable {A B : Type} {d e : Nat}

def horizon (cT cU a d e t : Nat) : Nat :=
  reach cT cU a d e * (depth d e t (reach cT cU a d e) + 1)

theorem short_witness (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Interpretation A B d) (U : Interpretation A B e) (t : Nat)
    (tT : T.Tagged t) (tU : U.Tagged t) :
    (∀ w, T.run w = U.run w) ↔
    (∀ w : List A,
      w.length ≤ horizon T.reader.count U.reader.count alphabet.length d e t →
      T.run w = U.run w) := by
  constructor
  · exact fun h w _ => h w
  intro agree w
  apply Classical.byContradiction
  intro diff
  obtain ⟨τ, n, small, lT, lU, bad⟩ := reduce alphabet all T U t tT tU w diff
  obtain ⟨m, le, worse⟩ := descend T U t _ tT tU τ small lT lU n bad
  apply worse
  apply agree
  exact Nat.le_trans (τ.word_length m _ le) (Nat.mul_le_mul_right _ small)

def polyregular_all [DecidableEq B] (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Interpretation A B d) (U : Interpretation A B e) (t : Nat)
    (tT : T.Tagged t) (tU : U.Tagged t) :
    Decidable (∀ w, T.run w = U.run w) :=
  let k := horizon T.reader.count U.reader.count alphabet.length d e t
  have test : compare_words alphabet k T.run U.run = true ↔
      ∀ w, T.run w = U.run w := by
    rw [short_witness alphabet all T U t tT tU]
    simp only [compare_words, List.all_eq_true, decide_eq_true_eq,
      words_spec alphabet all, k]
  if h : compare_words alphabet k T.run U.run = true then
    .isTrue (test.mp h)
  else
    .isFalse (fun eq => h (test.mpr eq))

#print axioms short_witness
#print axioms polyregular_all

end Words
