-- Finite profiles for pairs of readers
-- ====================================
-- A list of representative words can reduce the size of the product.
-- Check the empty action and closure under appending letters.
import Equivalence

namespace Words

variable {A B : Type}

/-- A finite numbering of the joint actions of unmarked words.
    Equality must hold at every legal starting state in both readers. -/
structure JointProfile (R S : DFA A B) where
  size : Nat
  index : List A → Nat
  bound : ∀ w, index w < size
  spec : ∀ u v, index u = index v ↔
    R.profile.run u = R.profile.run v ∧ S.profile.run u = S.profile.run v

namespace JointProfile

variable {R S : DFA A B}

def asProfile (P : JointProfile R S) : Profile A where
  size := P.size
  run := P.index
  bound := P.bound
  right u v z h := by
    obtain ⟨r, s⟩ := (P.spec u v).mp h
    exact (P.spec _ _).mpr ⟨R.profile.right _ _ z r, S.profile.right _ _ z s⟩

-- Use the existing product when no smaller numbering is available.
def full (R S : DFA A B) : JointProfile R S where
  size := (R.profile.product S.profile).size
  index := R.profile.pair S.profile
  bound := (R.profile.product S.profile).bound
  spec u v := by
    refine ⟨R.profile.pair_eq S.profile u v, ?_⟩
    rintro ⟨hR, hS⟩
    rw [Profile.pair, Profile.pair, hR, hS]

/-- Duplicates are harmless but increase the resulting upper bound. -/
def Closed (P : JointProfile R S) (alphabet : List A) (reps : List (List A)) : Prop :=
  P.index [] ∈ reps.map P.index ∧
    ∀ w ∈ reps, ∀ a ∈ alphabet, P.index (w ++ [a]) ∈ reps.map P.index

theorem covers (P : JointProfile R S) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (reps : List (List A)) (h : P.Closed alphabet reps) (w : List A) :
    P.index w ∈ reps.map P.index := by
  suffices ∀ z : List A, P.index z.reverse ∈ reps.map P.index from
    (List.reverse_reverse w) ▸ this w.reverse
  intro z
  induction z with
  | nil => exact h.1
  | cons a z ih =>
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp ih
    have step : P.index (v ++ [a]) = P.index (z.reverse ++ [a]) :=
      P.asProfile.right _ _ _ eq
    rw [List.reverse_cons, ← step]
    exact h.2 v hv a (all a)

private theorem index_eq (keys : List Nat) {x y : Nat} (hx : x ∈ keys) (hy : y ∈ keys) :
    keys.idxOf x = keys.idxOf y ↔ x = y := by
  refine ⟨fun eq => ?_, congrArg keys.idxOf⟩
  have get (i : Nat) (hi : i ∈ keys) : keys[keys.idxOf i]? = some i := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf]
  exact Option.some.inj ((get x hx).symm.trans
    ((congrArg (fun n : Nat => keys[n]?) eq).trans (get y hy)))

/-- A checked list of representatives replaces the default product bound. -/
def ofClosed (P : JointProfile R S) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (reps : List (List A)) (h : P.Closed alphabet reps) : JointProfile R S where
  size := reps.length
  index w := (reps.map P.index).idxOf (P.index w)
  bound w := by
    simpa only [List.length_map] using List.idxOf_lt_length_of_mem (P.covers alphabet all reps h w)
  spec u v :=
    (index_eq _ (P.covers alphabet all reps h u) (P.covers alphabet all reps h v)).trans
      (P.spec u v)

#print axioms ofClosed

end JointProfile
end Words
