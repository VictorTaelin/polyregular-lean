-- The transfer matrices of a reader
-- =================================
-- A cell is a shift r, a state q and the set of tracks, out of D, already
-- placed. The gate of a word counts, from cell to cell with the same
-- shift, the placements of the newly used tracks on the word that take
-- the reader from the first state to the second; the tracks are numbered
-- from r on, after r background coordinates. Gates multiply along a word,
-- never lower the number of used tracks, and on the diagonal they are the
-- unmarked action. So the gates without background are a model, colored
-- by the unmarked profile of the reader.
import Places

namespace Words.Cover

variable {A B : Type}

def Good (c D : Nat) (x : Nat × Nat × List Bool) : Prop :=
  x.1 ≤ D ∧ x.2.1 < c ∧ x.2.2.length = D

def Cell (c D : Nat) : Type := {x : Nat × Nat × List Bool // Good c D x}

instance (c D : Nat) : DecidableEq (Cell c D) :=
  inferInstanceAs (DecidableEq {x : Nat × Nat × List Bool // Good c D x})

-- Every pair of an element of l with an element of m, once.
def cross {α β : Type} (l : List α) (m : List β) : List (α × β) :=
  l.flatMap (fun a => m.map (fun b => (a, b)))

section
variable {α β : Type} {l : List α} {m : List β}

theorem cross_mem {x : α × β} : x ∈ cross l m ↔ x.1 ∈ l ∧ x.2 ∈ m := by
  simp only [cross, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · intro ⟨ha, hb⟩; exact ⟨x.1, ha, x.2, hb, rfl⟩

theorem cross_nodup (hl : l.Nodup) (hm : m.Nodup) : (cross l m).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_map.mpr
    (hm.imp (fun ne e => ne (congrArg Prod.snd e))), hl.imp ?_⟩
  intro a b ne x hx y hy e
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst e)

theorem cross_length : (cross l m).length = l.length * m.length := by
  rw [cross, List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate_nat]

theorem cross_sum (f : α × β → Rat) :
    sum (cross l m) f = sum l (fun a => sum m (fun b => f (a, b))) :=
  (sum_flat _ _ _).trans (sum_congr (fun _ _ => sum_map _ _ _))

end

-- The triples of the cells: every shift, state and mask.
def cells (c D : Nat) : List (Nat × Nat × List Bool) :=
  cross (List.range (D+1)) (cross (List.range c) (masks D))

theorem cells_mem (c D : Nat) (x : Nat × Nat × List Bool) :
    x ∈ cells c D ↔ Good c D x := by
  simp only [cells, cross_mem, List.mem_range, masks_mem, Nat.lt_add_one_iff, Good]

instance (c D : Nat) : Enum (Cell c D) where
  all := (cells c D).attachWith (Good c D) (fun x => (cells_mem c D x).mp)
  mem i := (List.mem_attachWith _ i).mpr ((cells_mem c D i.val).mpr i.property)
  nodup := List.Pairwise.of_map (S := (· ≠ ·)) Subtype.val
    (fun _ _ ne e => ne (congrArg Subtype.val e))
    ((List.attachWith_map_subtype_val _).symm ▸ (cross_nodup List.nodup_range
      (cross_nodup List.nodup_range (masks_nodup D)) : (cells c D).Nodup))

theorem cells_length (c D : Nat) :
    (Enum.all : List (Cell c D)).length = (D + 1) * c * 2 ^ D := by
  have count (n : Nat) : (masks n).length = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.pow_succ, ← ih, masks, List.length_flatMap]
      show (List.map (fun _ => 2) (masks n)).sum = _
      rw [List.map_const', List.sum_replicate_nat]
  show ((cells c D).attachWith _ _).length = _
  rw [List.length_attachWith, cells, cross_length, cross_length, List.length_range,
    List.length_range, count, Nat.mul_assoc]

theorem cells_sum (c D : Nat) (f : Nat × Nat × List Bool → Rat) :
    sum (Enum.all : List (Cell c D)) (fun j => f j.val) =
    sum (List.range (D+1)) (fun r => sum (List.range c) (fun q =>
      sum (masks D) (fun s => f (r, q, s)))) :=
  ((sum_map (Enum.all : List (Cell c D)) Subtype.val f).symm.trans
    (congrArg (sum · f) (List.attachWith_map_subtype_val _))).trans
    ((cross_sum f).trans (sum_congr (fun _ _ => cross_sum _)))

instance (c D : Nat) : Graded (Cell c D) where
  grade i := i.val.2.2.count true
  height := D + 1
  low i := Nat.lt_succ_of_le
    (Nat.le_trans List.count_le_length (Nat.le_of_eq i.property.2.2))

def back (r : Nat) (bg : List (Nat × Nat)) : List (Nat × Nat) :=
  if bg.length = r then bg else List.replicate r away

noncomputable def entry (R : DFA A B) (u : List A) (lo : Nat)
    (bg : List (Nat × Nat)) (x y : Nat × Nat × List Bool) : Rat :=
  if x.1 = y.1 ∧ under x.2.2 y.2.2 = true then
    sum (places (minus y.2.2 x.2.2) lo u.length) (fun cc =>
      bit (R.chunk (back x.1 bg ++ cc) 0 u lo x.2.1 = y.2.1))
  else 0

noncomputable def gate (R : DFA A B) (D : Nat) (u : List A) (lo : Nat)
    (bg : List (Nat × Nat)) : Mat (Cell R.count D) :=
  fun i j => entry R u lo bg i.val j.val

noncomputable def flow (R : DFA A B) (D : Nat) (u : List A) :
    Mat (Cell R.count D) :=
  gate R D u 0 []

theorem under_trans : ∀ {a b c : List Bool}, under a b = true → under b c = true →
    under a c = true
  | [], [], [], _, _ => rfl
  | [], [], _::_, _, k => nomatch k
  | [], _::_, _, h, _ => nomatch h
  | _::_, [], _, h, _ => nomatch h
  | _::_, _::_, [], _, k => nomatch k
  | x::a, y::b, z::c, h, k => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp k
    refine Bool.and_eq_true_iff.mpr ⟨?_, under_trans h2 k2⟩
    cases x <;> cases y <;> cases z <;> first | rfl | exact h1 | exact k1

-- With no position to use, only the empty set of tracks has a placement.
theorem places_zero {lo : Nat} : ∀ {a b : List Bool}, under a b = true → a ≠ b →
    places (minus b a) lo 0 = []
  | [], [], _, ne => absurd rfl ne
  | [], _::_, h, _ => nomatch h
  | _::_, [], h, _ => nomatch h
  | x::a, y::b, h, ne => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases x <;> cases y
    · exact congrArg (List.map (away :: ·)) (places_zero h2 (fun e => ne (e ▸ rfl)))
    · rfl
    · exact nomatch h1
    · exact congrArg (List.map (away :: ·)) (places_zero h2 (fun e => ne (e ▸ rfl)))

-- A sum with at most one term that is not zero.
theorem sum_only {κ : Type} [DecidableEq κ] {l : List κ} (k : κ) (f : κ → Rat)
    (nodup : l.Nodup) (mem : k ∈ l) (h : ∀ j, j ≠ k → f j = 0) : sum l f = f k := by
  refine (sum_congr (fun j _ => ?_)).trans (sum_pick k f nodup mem)
  by_cases e : j = k
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, h j e]

theorem sum_bit (n k : Nat) (f : Nat → Rat) (h : k < n) :
    sum (List.range n) (fun j => bit (k = j) * f j) = f k := by
  rw [sum_only k _ List.nodup_range (List.mem_range.mpr h) (fun j e => by
    rw [bit_false (fun h => e h.symm), Rat.zero_mul]), bit_true rfl, Rat.one_mul]

variable (R : DFA A B) (D : Nat) (u v : List A) (lo : Nat)
  (bg bg' : List (Nat × Nat))

theorem chunk_append (cs : List (Nat × Nat)) (i : Nat) (u v : List A) (j q : Nat) :
    R.chunk cs i (u ++ v) j q = R.chunk cs i v (j + u.length) (R.chunk cs i u j q) := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, DFA.chunk, ih, Nat.add_right_comm]; rfl

-- A chunk depends on the coordinates only through the marks at the offsets
-- of its letters.
theorem chunk_move (cs ds : List (Nat × Nat)) (i : Nat) (u : List A) (j j' q : Nat)
    (h : ∀ k, k < u.length → marks i (j + k) cs 0 = marks i (j' + k) ds 0) :
    R.chunk cs i u j q = R.chunk ds i u j' q := by
  induction u generalizing j j' q with
  | nil => rfl
  | cons a u ih =>
    have e : marks i j cs 0 = marks i j' ds 0 := h 0 (Nat.succ_pos _)
    rw [DFA.chunk, DFA.chunk, e]
    refine ih _ _ _ (fun k hk => ?_)
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 k]
    exact h (k+1) (Nat.succ_lt_succ hk)

theorem chunk_congr (cs ds : List (Nat × Nat)) (i : Nat) (u : List A) (j q : Nat)
    (same : ∀ k, j ≤ k → k < j + u.length → marks i k cs 0 = marks i k ds 0) :
    R.chunk cs i u j q = R.chunk ds i u j q :=
  chunk_move R cs ds i u j j q (fun k hk =>
    same (j + k) (Nat.le_add_right j k) (Nat.add_lt_add_left hk j))

theorem chunk_shift (cs : List (Nat × Nat)) (u : List A) (j d q : Nat) :
    R.chunk (shift d cs) 0 u (j + d) q = R.chunk cs 0 u j q :=
  chunk_move R (shift d cs) cs 0 u (j + d) j q (fun k _ => by
    rw [Nat.add_right_comm]; exact marks_shift d (j + k) 0 cs)

theorem back_length (r : Nat) : (back r bg).length = r := by
  unfold back; split
  · assumption
  · exact List.length_replicate

theorem back_marks (r j : Nat) (cc : List (Nat × Nat)) :
    marks 0 j (back r bg ++ cc) 0 = marks 0 j (back r bg) 0 ++ marks 0 j cc r := by
  rw [marks_append, back_length, Nat.zero_add]

theorem back_blank (r j : Nat) (h : marks 0 j bg 0 = []) :
    marks 0 j (back r bg) 0 = [] := by
  unfold back; split
  · exact h
  · exact marks_away r j 0

theorem back_shift (r d : Nat) : back r (shift d bg) = shift d (back r bg) := by
  unfold back
  rw [show (shift d bg).length = bg.length from List.length_map _]
  split
  · rfl
  · rw [shift, List.map_replicate]; rfl

theorem entry_pos (x y : Nat × Nat × List Bool) (h : x.1 = y.1)
    (k : under x.2.2 y.2.2 = true) :
    entry R u lo bg x y = sum (places (minus y.2.2 x.2.2) lo u.length) (fun cc =>
      bit (R.chunk (back x.1 bg ++ cc) 0 u lo x.2.1 = y.2.1)) :=
  ite_eq_left ⟨h, k⟩

theorem entry_neg (x y : Nat × Nat × List Bool)
    (h : ¬ (x.1 = y.1 ∧ under x.2.2 y.2.2 = true)) : entry R u lo bg x y = 0 :=
  ite_eq_right h

theorem entry_diag (x y : Nat × Nat × List Bool) (h : x.1 = y.1) (k : x.2.2 = y.2.2) :
    entry R u lo bg x y = bit (R.chunk
      (back x.1 bg ++ List.replicate x.2.2.length away) 0 u lo x.2.1 = y.2.1) := by
  rw [entry_pos R u lo bg x y h (k ▸ under_refl _), ← k, minus_self, places_none]
  exact Rat.add_zero _

-- Moving the word and the background, with the same marks, keeps an entry.
theorem entry_shift (d lo' : Nat) (x y : Nat × Nat × List Bool) (e : lo + d = lo')
    (h : ∀ k, k < u.length →
      marks 0 (lo' + k) (back x.1 bg') 0 = marks 0 (lo + k) (back x.1 bg) 0) :
    entry R u lo' bg' x y = entry R u lo bg x y := by
  subst e
  refine congrArg (fun s : Rat => if x.1 = y.1 ∧ under x.2.2 y.2.2 = true then s else 0) ?_
  rw [places_shift, sum_map]
  refine sum_congr (fun cc _ => congrArg (fun s => bit (s = y.2.1))
    (chunk_move R _ _ 0 u _ _ _ (fun k hk => ?_)))
  rw [back_marks, back_marks, h k hk, Nat.add_right_comm, marks_shift]

theorem entry_none (lo' : Nat) (x y z : Nat × Nat × List Bool)
    (h : ¬ (x.1 = y.1 ∧ y.1 = z.1 ∧ under x.2.2 y.2.2 = true ∧
      under y.2.2 z.2.2 = true)) :
    entry R u lo bg x y * entry R v lo' bg y z = 0 := by
  by_cases a : x.1 = y.1 ∧ under x.2.2 y.2.2 = true
  · rw [entry_neg R v lo' bg y z (fun b => h ⟨a.1, b.1, a.2, b.2⟩), Rat.mul_zero]
  · rw [entry_neg R u lo bg x y a, Rat.zero_mul]

-- Reading u ++ v with a merged placement is reading u with the first
-- part, then v with the second.
theorem chunk_merge (r q : Nat) (s t w : List Bool) {c1 c2 : List (Nat × Nat)}
    (h : under s t = true) (k : under t w = true)
    (h1 : c1 ∈ places (minus t s) lo u.length)
    (h2 : c2 ∈ places (minus w t) (lo + u.length) v.length) :
    R.chunk (back r bg ++ merge c1 c2) 0 (u ++ v) lo q =
    R.chunk (back r bg ++ c2) 0 v (lo + u.length)
      (R.chunk (back r bg ++ c1) 0 u lo q) := by
  have m (j : Nat) : marks 0 j (back r bg ++ merge c1 c2) 0 =
      if j < lo + u.length then marks 0 j (back r bg ++ c1) 0
      else marks 0 j (back r bg ++ c2) 0 := by
    rw [back_marks, back_marks, back_marks, marks_merge s t w h k lo _ _ h1 h2]
    split <;> rfl
  rw [chunk_append, chunk_congr R _ (back r bg ++ c1) 0 u lo q (fun k _ hk =>
      (m k).trans (ite_eq_left hk)),
    chunk_congr R _ (back r bg ++ c2) 0 v (lo + u.length) _ (fun k hk _ =>
      (m k).trans (ite_eq_right (Nat.not_lt.mpr hk)))]

theorem entry_mid (r q q'' : Nat) (s t w : List Bool) (hq : q < R.count)
    (h : under s t = true) (k : under t w = true) :
    sum (List.range R.count) (fun q' => entry R u lo bg (r, q, s) (r, q', t) *
      entry R v (lo + u.length) bg (r, q', t) (r, q'', w)) =
    sum (places (minus t s) lo u.length) (fun c1 =>
      sum (places (minus w t) (lo + u.length) v.length) (fun c2 =>
        bit (R.chunk (back r bg ++ merge c1 c2) 0 (u ++ v) lo q = q''))) := by
  have a (q' : Nat) : entry R u lo bg (r, q, s) (r, q', t) *
      entry R v (lo + u.length) bg (r, q', t) (r, q'', w) =
      sum (places (minus t s) lo u.length) (fun c1 =>
        bit (R.chunk (back r bg ++ c1) 0 u lo q = q') *
          entry R v (lo + u.length) bg (r, q', t) (r, q'', w)) := by
    rw [entry_pos R u lo bg (r, q, s) (r, q', t) rfl h]; exact (sum_scale _ _ _).symm
  rw [sum_congr (fun q' _ => a q'), sum_swap]
  refine sum_congr (fun c1 h1 => ?_)
  rw [sum_bit _ _ _ (R.chunk_legal _ _ _ _ _ hq),
    entry_pos R v _ bg (r, _, t) (r, q'', w) rfl k]
  exact sum_congr (fun c2 h2 => by rw [chunk_merge R u v lo bg r q s t w h k h1 h2])

theorem entry_append (x z : Nat × Nat × List Bool) (good : Good R.count D x) :
    entry R (u ++ v) lo bg x z =
    sum (List.range (D+1)) (fun r => sum (List.range R.count) (fun q =>
      sum (masks D) (fun s => entry R u lo bg x (r, q, s) *
        entry R v (lo + u.length) bg (r, q, s) z))) := by
  obtain ⟨r, q, s⟩ := x
  obtain ⟨r'', q'', w⟩ := z
  obtain ⟨hr, hq, hs⟩ : r ≤ D ∧ q < R.count ∧ s.length = D := good
  by_cases c : r = r'' ∧ under s w = true
  · obtain ⟨rfl, k⟩ := c
    refine Eq.trans ?_ (sum_only r _ List.nodup_range
      (List.mem_range.mpr (Nat.lt_succ_of_le hr)) (fun r' e => sum_none (fun q' _ =>
        sum_none (fun t _ => entry_none R u v lo bg _ _ _ _ (fun a => e a.1.symm))))).symm
    rw [entry_pos R (u ++ v) lo bg (r, q, s) (r, q'', w) rfl k, List.length_append,
      places_split s w k, sum_swap (List.range R.count) (masks D), hs]
    refine sum_congr (fun t _ => ?_)
    by_cases a : under s t = true ∧ under t w = true
    · rw [ite_eq_left a]; exact (entry_mid R u v lo bg r q q'' s t w hq a.1 a.2).symm
    · rw [ite_eq_right a]
      exact (sum_none (fun q' _ => entry_none R u v lo bg _ _ _ _
        (fun b => a ⟨b.2.2.1, b.2.2.2⟩))).symm
  · rw [entry_neg R (u ++ v) lo bg _ _ c]
    exact (sum_none (fun r' _ => sum_none (fun q' _ => sum_none (fun t _ =>
      entry_none R u v lo bg _ _ _ _ (fun a =>
        c ⟨a.1.trans a.2.1, under_trans a.2.2.1 a.2.2.2⟩))))).symm

theorem gate_nil : gate R D [] lo bg = 1 := by
  funext i j
  rw [one_apply]
  show entry R [] lo bg i.val j.val = _
  by_cases e : i = j
  · rw [ite_eq_left e, e, entry_diag R [] lo bg _ _ rfl rfl]; exact bit_true rfl
  · rw [ite_eq_right e]
    by_cases c : i.val.1 = j.val.1 ∧ under i.val.2.2 j.val.2.2 = true
    · by_cases k : i.val.2.2 = j.val.2.2
      · rw [entry_diag R [] lo bg _ _ c.1 k]
        exact bit_false (fun q => e (Subtype.ext (Prod.ext c.1 (Prod.ext q k))))
      · rw [entry_pos R [] lo bg _ _ c.1 c.2, List.length_nil, places_zero c.2 k]; rfl
    · exact entry_neg R [] lo bg _ _ c

theorem gate_append :
    gate R D (u ++ v) lo bg = gate R D u lo bg * gate R D v (lo + u.length) bg := by
  funext i k
  exact (entry_append R D u v lo bg i.val k.val i.property).trans
    (cells_sum R.count D (fun y => entry R u lo bg i.val y *
      entry R v (lo + u.length) bg y k.val)).symm

theorem gate_local (len : bg.length = bg'.length)
    (same : ∀ j, lo ≤ j → j < lo + u.length →
      ∀ h, marks 0 j bg h = marks 0 j bg' h) :
    gate R D u lo bg = gate R D u lo bg' := by
  funext i j
  refine entry_shift R u lo bg' bg 0 lo i.val j.val rfl (fun k hk => ?_)
  unfold back; rw [len]; split
  · exact same _ (Nat.le_add_right lo k) (Nat.add_lt_add_left hk lo) 0
  · rfl

theorem gate_quiet
    (out : ∀ j, lo ≤ j → j < lo + u.length → marks 0 j bg 0 = []) :
    gate R D u lo bg = flow R D u := by
  funext i j
  exact entry_shift R u 0 [] bg lo lo i.val j.val (Nat.zero_add lo) (fun k hk =>
    (back_blank bg _ _ (out _ (Nat.le_add_right lo k) (Nat.add_lt_add_left hk lo))).trans
      (back_blank [] _ _ rfl).symm)

theorem gate_shift (d : Nat) :
    gate R D u (lo + d) (shift d bg) = gate R D u lo bg := by
  funext i j
  exact entry_shift R u lo bg (shift d bg) d _ i.val j.val rfl (fun k _ => by
    rw [back_shift, Nat.add_right_comm, marks_shift])

theorem flow_diag (i j : Cell R.count D) (h : i.val.1 = j.val.1)
    (k : i.val.2.2 = j.val.2.2) :
    flow R D u i j = bit (R.silent u i.val.2.1 = j.val.2.1) := by
  show entry R u 0 [] i.val j.val = _
  rw [entry_diag R u 0 [] _ _ h k, chunk_move R _ [] 0 u 0 0 _ (fun k' _ => by
    rw [back_marks, back_blank [] _ _ rfl, marks_away]; rfl),
    R.blank_chunk 0 0 _ [] u List.not_mem_nil]

noncomputable def reader_model : Model A (Cell R.count D) where
  J := flow R D
  color := R.profile.run
  colors := R.profile.size
  unit := gate_nil R D 0 []
  mult u v := (gate_append R D u v 0 []).trans
    (congrArg (flow R D u * ·) (gate_shift R D v 0 [] u.length))
  up u i j ne := under_count (Classical.byContradiction (fun c =>
    ne (entry_neg R u 0 [] i.val j.val (fun a => c a.2))))
  few := R.profile.bound
  left u v z eq := DFA.code_congr _ _ _ _ (fun j hj => by
    rw [R.silent_append, R.silent_append,
      R.code_inj u v R.count (Nat.le_refl _) eq _ (R.silent_legal z j hj)])
  right := R.profile.right
  same u v eq i j ne := by
    by_cases c : i.val.1 = j.val.1 ∧ under i.val.2.2 j.val.2.2 = true
    · by_cases e : i.val.2.2.count true = j.val.2.2.count true
      · have k := under_same c.2 e
        refine absurd ?_ ne
        rw [sub_apply, flow_diag R D u i j c.1 k, flow_diag R D v i j c.1 k,
          R.code_inj u v R.count (Nat.le_refl _) eq _ i.property.2.1]
        exact Rat.sub_self
      · exact Nat.lt_of_le_of_ne (under_count c.2) e
    · refine absurd ?_ ne
      rw [sub_apply]
      exact (congrArg (· - _) (entry_neg R u 0 [] _ _ c)).trans
        ((congrArg (0 - ·) (entry_neg R v 0 [] _ _ c)).trans Rat.sub_self)

end Words.Cover
