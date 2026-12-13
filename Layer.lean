-- Layers of a stream
-- ==================
-- A layer keeps some of the live slots of a stream and gives each a new
-- label. Its word lists the labels of the kept slots in the order of the
-- stream. The ground layer keeps every live slot, the origin included, so
-- its word is the word of the stream behind one `none`. Pruning a layer
-- drops the slots at dead places of its word and tags the others: the word
-- of the pruned layer is the thinned word.
import Akin
import Thin
import Lists

namespace Words.Drop
noncomputable section
open scoped Classical

variable {L L' : Type} {k : Nat}

structure Layer (F : Stream L k) (L' : Type) where
  live : (Nat → Nat) → Slot k → Prop
  label : (Nat → Nat) → Slot k → L'
  sub : ∀ n s, live n s → (F.view n).live s

def spot (v : View L k) (i : Nat) : Slot k :=
  if h : i ≤ v.word.length then Classical.choose (v.exact_pos i h)
  else ⟨0, [], Nat.zero_le k⟩

variable {F : Stream L k}

def Layer.on (A : Layer F L') (n : Nat → Nat) (i : Nat) : Bool :=
  decide (A.live n (spot (F.view n) i))

def Layer.word (A : Layer F L') (n : Nat → Nat) : List L' :=
  ((List.range ((F.view n).word.length + 1)).filter (A.on n)).map
    (fun i => A.label n (spot (F.view n) i))

def Layer.idx (A : Layer F L') (n : Nat → Nat) (s : Slot k) : Nat :=
  (List.range ((F.view n).pos s)).countP (A.on n)

def ground (F : Stream L k) : Layer F (Option L) where
  live n s := (F.view n).live s
  label n s := (F.view n).label s
  sub _ _ h := h

def Layer.prune (A : Layer F L') (R q : Nat) : Layer F (L' × Nat × Nat) where
  live n s := A.live n s ∧ ¬Dead R (A.word n) (A.idx n s)
  label n s := (A.label n s, A.idx n s % q, (A.word n).length % q)
  sub n s h := A.sub n s h.1

def Layer.back (A : Layer F L') (n : Nat → Nat) (s : Slot k) (j : Nat) : Option L' :=
  bk (A.word n) (A.idx n s) j

def Layer.Typed (A : Layer F L') (C P : Nat) : Prop :=
  ∀ n m s t, Alike F.width C P n m [s] [t] →
    (A.live n s ↔ A.live m t) ∧ (A.live n s → A.label n s = A.label m t)

structure Frame (F : Stream L k) (T C P : Nat) : Prop where
  tags : F.tags ≤ T
  gap : F.gap ≤ C
  period : F.period ∣ P
  pos : 0 < P

-- The stream itself
-- -----------------

theorem Frame.live {T C P : Nat} {n m : Nat → Nat} (fr : Frame F T C P) {s t : Slot k}
    (h : Alike F.width C P n m [s] [t]) : (F.view n).live s ↔ (F.view m).live t :=
  (F.one n m s t (alike_mono fr.gap fr.period h)).1

theorem Frame.less {T C P : Nat} {n m : Nat → Nat} (fr : Frame F T C P)
    {s s' t t' : Slot k} (h : Alike F.width C P n m [s, s'] [t, t']) :
    (F.view n).less s s' ↔ (F.view m).less t t' :=
  F.two n m s s' t t' (alike_mono fr.gap fr.period h)

theorem Frame.ground {T C P : Nat} (fr : Frame F T C P) : (ground F).Typed C P :=
  fun n m s t h =>
    have o := F.one n m s t (alike_mono fr.gap fr.period h)
    ⟨o.1, fun _ => o.2⟩

-- The slot at a rank
-- ------------------

theorem rank_spot (v : View L k) {i : Nat} (h : i ≤ v.word.length) :
    v.rank (spot v i) = some i := by
  unfold spot
  rw [dite_eq_left h]
  exact (Classical.choose_spec (v.exact_pos i h)).1

theorem spot_rank (v : View L k) {s : Slot k} {i : Nat} (h : v.rank s = some i) :
    spot v i = s := by
  have le := v.valid s i h
  unfold spot
  rw [dite_eq_left le]
  exact ((Classical.choose_spec (v.exact_pos i le)).2 s h).symm

theorem pos_spot (v : View L k) {i : Nat} (h : i ≤ v.word.length) :
    v.pos (spot v i) = i := by
  unfold View.pos
  rw [rank_spot v h]; rfl

theorem live_spot (v : View L k) {i : Nat} (h : i ≤ v.word.length) :
    v.live (spot v i) := by
  unfold View.live
  rw [rank_spot v h]
  exact fun x => nomatch x

theorem pos_inj (v : View L k) {s t : Slot k} (hs : v.live s) (ht : v.live t)
    (e : v.pos s = v.pos t) : s = t := by
  cases a : v.rank s with
  | none => exact (hs a).elim
  | some i =>
    cases b : v.rank t with
    | none => exact (ht b).elim
    | some j =>
      have x : i = j := by
        unfold View.pos at e
        rw [a, b] at e
        exact e
      rw [← spot_rank v a, ← spot_rank v b, x]

theorem spot_pos (v : View L k) {s : Slot k} (h : v.live s) :
    spot v (v.pos s) = s ∧ v.pos s ≤ v.word.length := by
  cases e : v.rank s with
  | none => exact (h e).elim
  | some i =>
    have p : v.pos s = i := by unfold View.pos; rw [e]; rfl
    rw [p]
    exact ⟨spot_rank v e, v.valid s i e⟩

theorem Layer.on_iff (A : Layer F L') (n : Nat → Nat) (i : Nat) :
    A.on n i = true ↔ A.live n (spot (F.view n) i) :=
  decide_eq_true_iff

-- Words
-- -----

theorem Layer.word_idx (A : Layer F L') {n : Nat → Nat} {s : Slot k} (h : A.live n s) :
    (A.word n)[A.idx n s]? = some (A.label n s) := by
  obtain ⟨e, le⟩ := spot_pos _ (A.sub n s h)
  have c : A.on n ((F.view n).pos s) = true := by
    unfold Layer.on; rw [e]; exact decide_eq_true h
  unfold Layer.word Layer.idx
  rw [List.getElem?_map, filter_range_get (A.on n) _ _ (Nat.lt_succ_of_le le) c,
    Option.map_some, e]

theorem Layer.word_length (A : Layer F L') (n : Nat → Nat) :
    (A.word n).length = (List.range ((F.view n).word.length + 1)).countP (A.on n) := by
  unfold Layer.word
  rw [List.length_map, List.countP_eq_length_filter]

theorem look_range (w : List L) :
    (List.range (w.length + 1)).map (look w) = none :: w.map some := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases i with
  | zero => rw [List.getElem?_range (Nat.succ_pos _)]; rfl
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_map]
    by_cases h : i < w.length
    · rw [List.getElem?_range (Nat.succ_lt_succ h), Option.map_some, look,
        List.getElem?_eq_getElem h, Option.map_some]
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
        List.getElem?_eq_none (by omega)]
      rfl

theorem ground_word (F : Stream L k) (n : Nat → Nat) :
    (ground F).word n = none :: (F.view n).word.map some := by
  have all (i : Nat) (hi : i ∈ List.range ((F.view n).word.length + 1)) :
      i ≤ (F.view n).word.length := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have keep : (List.range ((F.view n).word.length + 1)).filter ((ground F).on n) =
      List.range ((F.view n).word.length + 1) :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (live_spot _ (all i hi))
  unfold Layer.word
  rw [keep, ← look_range]
  refine List.map_congr_left fun i hi => ?_
  show look _ ((F.view n).pos (spot (F.view n) i)) = _
  rw [pos_spot _ (all i hi)]

theorem ground_eq {G : Stream L k} {n m : Nat → Nat}
    (h : (ground F).word n = (ground G).word m) :
    (F.view n).word = (G.view m).word := by
  rw [ground_word, ground_word] at h
  exact (List.map_inj_right fun _ _ e => Option.some.inj e).mp (List.cons.inj h).2

-- Pruning
-- -------

theorem filter_range_idx (c : Nat → Bool) : ∀ (M a i : Nat),
    ((List.range M).filter c)[a]? = some i → (List.range i).countP c = a
  | 0, _, _, h => nomatch h
  | M+1, a, i, h => by
    rw [List.range_succ, List.filter_append, List.getElem?_append] at h
    by_cases lt : a < ((List.range M).filter c).length
    · rw [ite_eq_left lt] at h
      exact filter_range_idx c M a i h
    · rw [ite_eq_right lt] at h
      by_cases cm : c M = true
      · rw [List.filter_cons_of_pos cm, List.filter_nil, List.getElem?_singleton] at h
        by_cases z : a - ((List.range M).filter c).length = 0
        · rw [ite_eq_left z] at h
          rw [← Option.some.inj h, List.countP_eq_length_filter]
          omega
        · rw [ite_eq_right z] at h; exact nomatch h
      · rw [List.filter_cons_of_neg cm] at h; exact nomatch h

theorem Layer.word_get (A : Layer F L') {n : Nat → Nat} {i : Nat} {a : L'}
    (h : (A.word n)[i]? = some a) :
    ∃ z, A.live n z ∧ A.label n z = a ∧ A.idx n z = i := by
  unfold Layer.word at h
  rw [List.getElem?_map] at h
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_filter.mp (List.mem_of_getElem? hp)
  have le := Nat.le_of_lt_succ (List.mem_range.mp mem.1)
  refine ⟨spot (F.view n) p, (A.on_iff n p).mp mem.2, e, ?_⟩
  unfold Layer.idx
  rw [pos_spot _ le]
  exact filter_range_idx _ _ _ _ hp

theorem Layer.idx_dead (A : Layer F L') {n : Nat → Nat} {s : Slot k}
    (h : ¬(F.view n).live s) : A.idx n s = 0 := by
  have e : (F.view n).rank s = none := Classical.not_not.mp h
  unfold Layer.idx View.pos
  rw [e]; rfl

theorem less_live {v : View L k} {s y : Slot k} (h : v.less s y) : v.live s ∧ v.live y := by
  refine ⟨fun e => ?_, h.1⟩
  have z : v.pos s = 0 := by unfold View.pos; rw [e]; rfl
  have := h.2
  omega

theorem Layer.zip_word (A : Layer F L') (n : Nat → Nat) :
    (A.word n).zipIdx =
      ((List.range ((F.view n).word.length + 1)).filter (A.on n)).map
        (fun i => (A.label n (spot (F.view n) i), A.idx n (spot (F.view n) i))) := by
  apply List.ext_getElem?
  intro a
  unfold Layer.word
  rw [List.getElem?_zipIdx, List.getElem?_map, List.getElem?_map, Nat.zero_add]
  cases e : ((List.range ((F.view n).word.length + 1)).filter (A.on n))[a]? with
  | none => rfl
  | some i =>
    have le : i ≤ (F.view n).word.length :=
      Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? e)).1)
    have x := filter_range_idx _ _ _ _ e
    show some (_, a) = some (_, A.idx n (spot (F.view n) i))
    unfold Layer.idx
    rw [pos_spot _ le, x]

theorem Layer.prune_word (A : Layer F L') (R q : Nat) (n : Nat → Nat) :
    (A.prune R q).word n = thin R q (A.word n) := by
  have split : (List.range ((F.view n).word.length + 1)).filter ((A.prune R q).on n) =
      ((List.range ((F.view n).word.length + 1)).filter (A.on n)).filter
        (fun i => decide (¬Dead R (A.word n) (A.idx n (spot (F.view n) i)))) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    unfold Layer.on
    by_cases a : A.live n (spot (F.view n) i)
    · by_cases d : Dead R (A.word n) (A.idx n (spot (F.view n) i))
      · rw [decide_eq_false fun x : (A.prune R q).live n _ => x.2 d,
          decide_eq_false (not_not_intro d)]; rfl
      · rw [decide_eq_true (show (A.prune R q).live n _ from ⟨a, d⟩), decide_eq_true d,
          decide_eq_true a]; rfl
    · rw [decide_eq_false fun x : (A.prune R q).live n _ => a x.1, decide_eq_false a,
        Bool.and_false]
  unfold thin
  rw [A.zip_word n, List.filter_map, List.map_map]
  unfold Layer.word
  rw [split]
  rfl

end
end Words.Drop
