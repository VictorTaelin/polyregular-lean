-- Marked-position interpretations
-- ===============================
-- Coordinates are (block, offset) pairs, instead of absolute positions.
-- All blocks concatenate to the concrete input. The rank of a surviving
-- tuple is NOT required to be invariant under a change of an unmarked block.
import Blocks
import Weights

namespace Words

structure Slot (d : Nat) where
  tag : Nat
  coords : List (Nat × Nat)
  arity : coords.length ≤ d
  deriving DecidableEq

structure View (B : Type) (d : Nat) where
  word : List B
  rank : Slot d → Option Nat
  valid : ∀ s k, rank s = some k → k ≤ word.length
  exact_pos : ∀ k, k ≤ word.length →
    ∃ s, rank s = some k ∧ ∀ t, rank t = some k → t = s

variable {A B : Type} {d : Nat}

def Slot.touch (s : Slot d) : List Nat := s.coords.map Prod.fst

def View.pos (v : View B d) (s : Slot d) : Nat := (v.rank s).getD 0

def View.live (v : View B d) (s : Slot d) : Prop := v.rank s ≠ none

def View.label (v : View B d) (s : Slot d) : Option B :=
  look v.word (v.pos s)

def View.prev (v : View B d) (s t : Slot d) : Prop :=
  v.rank t = some (v.pos s - 1)

def View.less (v : View B d) (s t : Slot d) : Prop :=
  v.live t ∧ v.pos t < v.pos s

structure Same (i : Nat) (u v : View B d) : Prop where
  live : ∀ s, i ∉ s.touch → (u.live s ↔ v.live s)
  label : ∀ s, i ∉ s.touch → u.label s = v.label s
  prev : ∀ s t, i ∉ s.touch → i ∉ t.touch → (u.prev s t ↔ v.prev s t)
  less : ∀ s t, i ∉ s.touch → i ∉ t.touch → (u.less s t ↔ v.less s t)

-- The run field is the executable transduction. A certificate presents
-- a tagged-tuple interpretation and finite unmarked transition profile.
-- Position zero is a reserved origin, with label none, preceding the first.
structure Machine (A B : Type) (d : Nat) (M : Profile A) where
  run : List A → List B
  view : List (List A) → View B d
  word : ∀ w, (view w).word = run w.flatten
  blank : ∀ (p : List (List A)) u v z, M.run u = M.run v →
    Same p.length (view (p ++ u::z)) (view (p ++ v::z))

variable {M : Profile A} {v : View B d}

theorem Slot.cost (s : Slot d) : s.touch.length ≤ d := by
  rw [Slot.touch, List.length_map]; exact s.arity

theorem View.pos_le (v : View B d) (s : Slot d) : v.pos s ≤ v.word.length := by
  unfold View.pos
  cases h : v.rank s with
  | none => exact Nat.zero_le _
  | some k => exact v.valid s k h

theorem Machine.locality (T : Machine A B d M)
    (bs : List (Block M)) (r : List A) (i : Nat) (x : Cut) :
    Same i (T.view (play bs r (cut i x))) (T.view (play bs r x)) := by
  rcases play_one bs r x i with h|⟨p,u,v,s,e,m,h,g⟩
  · rw [h]
    exact ⟨fun _ _ => Iff.rfl, fun _ _ => rfl,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  · rw [h, g, ← e]; exact T.blank _ _ _ _ m

noncomputable section
open scoped Classical

def Covers (pool : List (Slot d)) (v : View B d) : Prop :=
  ∀ s, v.live s → s ∈ pool

theorem cover_one (v : View B d) : ∃ pool, Covers pool v := by
  let pick (k : Nat) : Slot d :=
    if h : k ≤ v.word.length then Classical.choose (v.exact_pos k h)
    else ⟨0, [], Nat.zero_le _⟩
  refine ⟨(List.range (v.word.length+1)).map pick, ?_⟩
  intro s hs
  cases e : v.rank s with
  | none => exact False.elim (hs e)
  | some k =>
    have le := v.valid s k e
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
    unfold pick
    rw [dite_eq_left le]
    exact ((Classical.choose_spec (v.exact_pos k le)).2 s e).symm

theorem cover_many (vs : List (View B d)) :
    ∃ pool, ∀ v ∈ vs, Covers pool v := by
  induction vs with
  | nil => exact ⟨[], by simp⟩
  | cons v vs ih =>
    obtain ⟨p,hp⟩ := cover_one v
    obtain ⟨q,hq⟩ := ih
    refine ⟨p ++ q, ?_⟩
    intro w hw s hs
    rw [List.mem_append]
    rcases List.mem_cons.mp hw with eq|h
    · subst w; exact .inl (hp s hs)
    · exact .inr (hq w h s hs)

theorem thin (p : List (Slot d)) : ∃ q : List (Slot d), q.Nodup ∧ p ⊆ q := by
  induction p with
  | nil => exact ⟨[], List.nodup_nil, fun _ h => h⟩
  | cons s p ih =>
    obtain ⟨q,nd,sub⟩ := ih
    by_cases mem : s ∈ q
    · refine ⟨q, nd, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact mem
      · exact sub h
    · refine ⟨s::q, List.nodup_cons.mpr ⟨mem, nd⟩, ?_⟩
      intro t ht
      exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (fun h => sub h))

theorem cover_all (T : Machine A B d M) (bs : List (Block M)) (r : List A) :
    ∃ pool, pool.Nodup ∧ ∀ x, Covers pool (T.view (play bs r x)) := by
  obtain ⟨p,hp⟩ := cover_many ((choices bs r).map T.view)
  obtain ⟨q, nd, sub⟩ := thin p
  refine ⟨q, nd, ?_⟩
  intro x s hs
  apply sub
  exact hp _ (List.mem_map.mpr ⟨_, play_mem bs r x, rfl⟩) s hs

end
end Words
