-- Counts in a layer as censuses
-- =============================
-- The live slots of a view, listed by rank, form a list without repeats in
-- which every slot has a legal tag and legal coordinates. So the census of a
-- property of live slots is a count along the ranks. This gives the index
-- of a slot in a layer, the length of the word of the layer and the number
-- of kept slots strictly between two slots as censuses.
import Tally
import Layer

namespace Words.Drop
noncomputable section
open scoped Classical

variable {L L' : Type} {k : Nat} {F : Stream L k} {T C P r : Nat}

def row (v : View L k) : List (Slot k) :=
  (List.range (v.word.length + 1)).map (spot v)

def Layer.btw (A : Layer F L') (T : Nat) (n : Nat → Nat) (s y : Slot k) : Nat :=
  census F.width T k
    (fun z => A.live n z ∧ (F.view n).less s z ∧ (F.view n).less z y) n

-- Two fixed slots
-- ---------------

theorem alike_len {n m : Nat → Nat} {ss tt : List (Slot k)} (h : Alike r C P n m ss tt) :
    ss.length = tt.length := by
  have := congrArg List.length h.shape
  rwa [List.length_map, List.length_map] at this

theorem census_pair (𝔤 : Gauge) (f : (Nat → Nat) → Slot k → Slot k → Slot k → Prop)
    (typed : ∀ n m s y z t y' z', Alike r C P n m [s, y, z] [t, y', z'] →
      (f n s y z ↔ f m t y' z'))
    {n m : Nat → Nat} {s y t y' : Slot k}
    (hs : ∀ c ∈ s.coords, c.2 < n c.1) (hy : ∀ c ∈ y.coords, c.2 < n c.1)
    (ht : ∀ c ∈ t.coords, c.2 < m c.1) (hy' : ∀ c ∈ y'.coords, c.2 < m c.1)
    (h : Alike r (lift 𝔤 k (C, P)).1 (lift 𝔤 k (C, P)).2 n m [s, y] [t, y']) :
    𝔤.rel (census r T k (f n s y) n) (census r T k (f m t y') m) := by
  let p (n : Nat → Nat) (ss : List (Slot k)) (z : Slot k) : Prop :=
    ∃ s y, ss = [s, y] ∧ f n s y z
  have tp : ∀ n m ss tt z z', Alike r C P n m (ss ++ [z]) (tt ++ [z']) →
      (p n ss z ↔ p m tt z') := by
    intro n m ss tt z z' a
    have len := alike_len a
    rw [List.length_append, List.length_append] at len
    constructor
    · rintro ⟨s, y, rfl, x⟩
      obtain ⟨t, y', rfl⟩ := two_of_len tt (Nat.add_right_cancel len).symm
      exact ⟨t, y', rfl, (typed _ _ _ _ _ _ _ _ a).mp x⟩
    · rintro ⟨t, y', rfl, x⟩
      obtain ⟨s, y, rfl⟩ := two_of_len ss (Nat.add_right_cancel len)
      exact ⟨s, y, rfl, (typed _ _ _ _ _ _ _ _ a).mpr x⟩
  have fit (ν : Nat → Nat) (a b : Slot k) (ha : ∀ c ∈ a.coords, c.2 < ν c.1)
      (hb : ∀ c ∈ b.coords, c.2 < ν c.1) : ∀ x ∈ [a, b], ∀ c ∈ x.coords, c.2 < ν c.1 := by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact ha
    · rw [List.mem_singleton.mp hx]; exact hb
  have key := census_typed (T := T) 𝔤 p tp n m [s, y] [t, y'] (fit n s y hs hy)
    (fit m t y' ht hy') h
  have e (ν : Nat → Nat) (a b : Slot k) :
      census r T k (p ν [a, b]) ν = census r T k (f ν a b) ν :=
    census_congr fun z => ⟨fun ⟨_, _, e, x⟩ => by cases e; exact x, fun x => ⟨a, b, rfl, x⟩⟩
  rwa [e, e] at key

-- The row of live slots
-- ---------------------

theorem mem_row (v : View L k) (s : Slot k) : s ∈ row v ↔ v.live s := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    rw [← e]
    exact live_spot v (Nat.le_of_lt_succ (List.mem_range.mp hi))
  · intro h
    obtain ⟨e, le⟩ := spot_pos v h
    exact List.mem_map.mpr ⟨v.pos s, List.mem_range.mpr (Nat.lt_succ_of_le le), e⟩

theorem row_nodup (v : View L k) : (row v).Nodup := by
  refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb lt e => ?_) List.pairwise_lt_range
  have x := congrArg v.pos e
  rw [pos_spot v (Nat.le_of_lt_succ (List.mem_range.mp ha)),
    pos_spot v (Nat.le_of_lt_succ (List.mem_range.mp hb))] at x
  omega

theorem count_row (hT : F.tags ≤ T) (n : Nat → Nat) (q : Slot k → Prop)
    (sup : ∀ z, q z → (F.view n).live z) :
    census F.width T k q n = (List.range ((F.view n).word.length + 1)).countP
      (fun i => decide (q (spot (F.view n) i))) := by
  have fits : ∀ s ∈ row (F.view n), s.tag < T ∧ Fits F.width n s := fun s hs =>
    have live := (mem_row _ s).mp hs
    ⟨Nat.lt_of_lt_of_le (F.tagged n s live) hT, F.legal n s live⟩
  have e : ∀ z, (q z ∧ z ∈ row (F.view n)) ↔ q z := fun z =>
    ⟨fun h => h.1, fun h => ⟨h, (mem_row _ z).mpr (sup z h)⟩⟩
  rw [← census_congr e, census_eq q (row (F.view n)) (row_nodup _) fits]
  unfold row
  rw [List.countP_map]
  rfl

-- Index, length, between
-- ----------------------

theorem less_spot (v : View L k) (s : Slot k) {i : Nat} (le : i ≤ v.word.length) :
    v.less s (spot v i) ↔ i < v.pos s := by
  unfold View.less
  rw [pos_spot v le]
  exact ⟨fun h => h.2, fun h => ⟨live_spot v le, h⟩⟩

theorem Layer.idx_census (A : Layer F L') (hT : F.tags ≤ T) (n : Nat → Nat) (s : Slot k) :
    A.idx n s = census F.width T k (fun z => A.live n z ∧ (F.view n).less s z) n := by
  rw [count_row hT n _ fun z h => A.sub n z h.1]
  refine (countP_below (A.on n) _ _ _ (Nat.le_succ_of_le ((F.view n).pos_le s))
    fun i hi => ?_).symm
  exact decide_and_bool (and_congr (A.on_iff n i).symm
    (less_spot _ s (Nat.le_of_lt_succ hi)))

theorem Layer.len_census (A : Layer F L') (hT : F.tags ≤ T) (n : Nat → Nat) :
    (A.word n).length = census F.width T k (A.live n) n := by
  rw [count_row hT n _ (A.sub n), A.word_length]
  rfl

theorem Layer.btw_eq (A : Layer F L') (hT : F.tags ≤ T) {n : Nat → Nat} {s y : Slot k}
    (hy : A.live n y) (before : (F.view n).less s y) :
    A.idx n s = A.idx n y + 1 + A.btw T n s y := by
  obtain ⟨e, _⟩ := spot_pos _ (A.sub n y hy)
  have on : A.on n ((F.view n).pos y) = true := by
    unfold Layer.on; rw [e]; exact decide_eq_true hy
  have cut : A.btw T n s y = (List.range ((F.view n).pos s)).countP
      (fun i => A.on n i && decide ((F.view n).pos y < i)) := by
    unfold Layer.btw
    rw [count_row hT n _ fun z h => A.sub n z h.1]
    refine countP_below _ _ _ _ (Nat.le_succ_of_le ((F.view n).pos_le s)) fun i hi => ?_
    have le := Nat.le_of_lt_succ hi
    have a : (F.view n).less (spot (F.view n) i) y ↔ (F.view n).pos y < i := by
      unfold View.less
      rw [pos_spot _ le]
      exact ⟨fun h => h.2, fun h => ⟨A.sub n y hy, h⟩⟩
    refine decide_and_bool ?_
    rw [Bool.and_eq_true, decide_eq_true_eq, A.on_iff, less_spot _ s le, a]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  unfold Layer.idx
  rw [cut, countP_split (A.on n) _ _ before.2, ite_eq_left on]

end
end Words.Drop
