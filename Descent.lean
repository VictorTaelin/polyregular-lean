-- Bounded exponents on one template
-- =================================
-- Two interpretations that differ on a member of a template differ on a
-- member whose exponents are bounded in the tuple dimensions, the number
-- of tags and the size of the template.
import Unfold
import Drop

namespace Words

variable {A B : Type} {d e : Nat}

def depth (d e t W : Nat) : Nat :=
  deep (max d e) (max (stock d t W) (stock e t W)) 1 1

theorem descend (T : Interpretation A B d) (U : Interpretation A B e)
    (t W : Nat) (tT : T.Tagged t) (tU : U.Tagged t) (τ : Template A)
    (small : τ.size ≤ W) (lT : τ.Loops T.reader) (lU : τ.Loops U.reader)
    (n : Nat → Nat) (diff : T.run (τ.word n) ≠ U.run (τ.word n)) :
    ∃ m : Nat → Nat, (∀ i, m i ≤ depth d e t W) ∧
      T.run (τ.word m) ≠ U.run (τ.word m) := by
  obtain ⟨F, fT, fW, fC, fP, fw⟩ :=
    unfold T t W tT τ small lT (max d e) (Nat.le_max_left d e)
  obtain ⟨G, gT, gW, gC, gP, gw⟩ :=
    unfold U t W tU τ small lU (max d e) (Nat.le_max_right d e)
  have bad : (F.view n).word ≠ (G.view n).word := by rw [fw, gw]; exact diff
  obtain ⟨m, le, worse⟩ := descent F G (max (stock d t W) (stock e t W)) 1 1
    (Nat.le_trans fT (Nat.le_max_left _ _)) (Nat.le_trans gT (Nat.le_max_right _ _))
    (Nat.le_trans fW (Nat.le_max_left _ _)) (Nat.le_trans gW (Nat.le_max_right _ _))
    (Nat.le_of_eq fC) (Nat.le_of_eq gC) (fP ▸ Nat.dvd_refl 1) (gP ▸ Nat.dvd_refl 1)
    Nat.one_pos n bad
  exact ⟨m, le, by rw [← fw, ← gw]; exact worse⟩

end Words
