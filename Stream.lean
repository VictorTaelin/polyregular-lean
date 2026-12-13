-- Streams over exponent vectors
-- =============================
-- A stream gives one view per exponent vector n. A coordinate (g, x) of a
-- slot is the copy x of segment g, with 0 ≤ x < n g. The entries of a
-- segment are its sentinels −1 and n g and every slot value in it. Two lists
-- of slots are alike when they have the same tags and segments and, in each
-- segment, their entries have the same differences up to the gap C (beyond
-- it only the sign is kept) and the same residues modulo the period P.
-- Selection, label and order of a stream depend on that much only.
import Presentation

namespace Words

variable {k : Nat}

def gapped (C : Nat) (u v : Int) : Prop :=
  u = v ∨ ((C : Int) < u ∧ (C : Int) < v) ∨ (u < -(C : Int) ∧ v < -(C : Int))

def chosen (g : Nat) (c : Nat × Nat) : Option Int :=
  if c.1 = g then some (c.2 : Int) else none

def entries (n : Nat → Nat) (g : Nat) (ss : List (Slot k)) : List Int :=
  (-1) :: (n g : Int) :: (ss.flatMap (·.coords)).filterMap (chosen g)

def shape (s : Slot k) : Nat × List Nat := (s.tag, s.coords.map Prod.fst)

structure Alike (r C P : Nat) (n m : Nat → Nat) (ss tt : List (Slot k)) : Prop where
  shape : ss.map shape = tt.map shape
  near : ∀ g, g < r → ∀ (i j : Nat) (a b c d : Int),
    (entries n g ss)[i]? = some a → (entries n g ss)[j]? = some b →
    (entries m g tt)[i]? = some c → (entries m g tt)[j]? = some d →
    gapped C (a - b) (c - d)
  residue : ∀ g, g < r → ∀ (i : Nat) (a c : Int),
    (entries n g ss)[i]? = some a → (entries m g tt)[i]? = some c →
    a % (P : Int) = c % (P : Int)

structure Stream (L : Type) (k : Nat) where
  view : (Nat → Nat) → View L k
  width : Nat
  tags : Nat
  gap : Nat
  period : Nat
  positive : 0 < period
  tagged : ∀ n s, (view n).live s → s.tag < tags
  legal : ∀ n s, (view n).live s → ∀ c ∈ s.coords, c.1 < width ∧ c.2 < n c.1
  one : ∀ n m s t, Alike width gap period n m [s] [t] →
    ((view n).live s ↔ (view m).live t) ∧ (view n).label s = (view m).label t
  two : ∀ n m s s' t t', Alike width gap period n m [s, s'] [t, t'] →
    ((view n).less s s' ↔ (view m).less t t')

end Words
