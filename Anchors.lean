-- The scheme of a reader
-- ======================
-- An anchor is a candidate slot; its tracks are placed on the word one
-- part at a time. A spot records, after a part: the tag, the state of the
-- one-slot test, the mask of the tracks still free, and the product of
-- the gates read so far, which counts the candidates before the anchor.
-- Its value on the rest of the word sums, over the placements of the free
-- tracks, the label test times the root of the heard count. Reading a
-- word first splits the value by the tracks placed inside it: none gives
-- the quiet spot, some give louder spots with fewer free tracks.
import Moments
import Transfer
import Correction

namespace Words.Cover

variable {A B : Type}

structure Spot (R : DFA A B) (D : Nat) where
  tag : Nat
  state : Nat
  left : Mat (Cell R.count D)
  free : List Bool
  ok : state < R.count

def hole (D r : Nat) : List Bool :=
  List.replicate r false ++ List.replicate (D - r) true

def cell {c D : Nat} (i : Nat × Nat × List Bool) (h : Good c D i) : Cell c D := ⟨i, h⟩

open Classical in
noncomputable def peek {c D : Nat} (x : Mat (Cell c D))
    (i j : Nat × Nat × List Bool) : Rat :=
  if hi : Good c D i then if hj : Good c D j then x (cell i hi) (cell j hj) else 0 else 0

-- The number of candidates the reader puts before the anchor, read off a
-- product of gates: sum over their tags, arities and accepting states.
noncomputable def heard (R : DFA A B) (t d D tag r : Nat)
    (x : Mat (Cell R.count D)) : Rat :=
  sum (List.range t) (fun tag' => sum (List.range (d+1)) (fun r' =>
    sum (List.range R.count) (fun q => bit (R.finish q).2.2 *
      peek x (r, R.start [tag, r, tag', r'], hole D r') (r, q, List.replicate D true))))

variable {R : DFA A B} {D : Nat} (t d : Nat) (c : B) (rs : List Rat)

noncomputable def Spot.term (s : Spot R D) (w : List A) (cs : List (Nat × Nat)) : Rat :=
  bit ((R.finish (R.chunk cs 0 w 0 s.state)).2.1 = some c) *
    root rs (heard R t d D s.tag s.free.length (s.left * gate R D w 0 cs))

noncomputable def Spot.val (s : Spot R D) (w : List A) : Rat :=
  sum (places s.free 0 w.length) (s.term t d c rs w)

noncomputable def Spot.quiet (s : Spot R D) (v : List A) : Spot R D :=
  ⟨s.tag, R.silent v s.state, s.left * flow R D v, s.free, R.silent_legal v _ s.ok⟩

noncomputable def Spot.after (s : Spot R D) (v : List A) (m : List Bool)
    (c1 : List (Nat × Nat)) : Spot R D :=
  ⟨s.tag, R.chunk c1 0 v 0 s.state, s.left * gate R D v 0 c1, minus s.free m,
    R.chunk_legal _ _ _ _ _ s.ok⟩

noncomputable def Spot.loud (s : Spot R D) (v : List A) : List (Spot R D) :=
  ((masks s.free.length).filter (fun m =>
    under m s.free && decide (m ≠ List.replicate s.free.length false))).flatMap
    (fun m => (places m 0 v.length).map (s.after v m))

theorem sum_filter {κ : Type} (l : List κ) (p : κ → Bool) (f : κ → Rat) :
    sum (l.filter p) f = sum l (fun k => if p k = true then f k else 0) := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : p k = true
    · rw [List.filter_cons_of_pos h, sum, sum, ih, ite_eq_left h]
    · rw [List.filter_cons_of_neg h, sum, ih, ite_eq_right h, Rat.zero_add]

theorem sum_pull {κ : Type} [DecidableEq κ] {l : List κ} (k : κ) (g : κ → Rat)
    (nodup : l.Nodup) (mem : k ∈ l) :
    sum l g = g k + sum l (fun x => if x = k then 0 else g x) := by
  rw [← sum_pick k g nodup mem, ← sum_add]
  apply sum_congr
  intro x _
  by_cases e : x = k
  · rw [ite_eq_left e, ite_eq_left e, Rat.add_zero]
  · rw [ite_eq_right e, ite_eq_right e, Rat.zero_add]

theorem minus_length {a b : List Bool} (h : a.length = b.length) :
    (minus b a).length = b.length := by
  induction b generalizing a with
  | nil => cases a <;> rfl
  | cons y b ih =>
    cases a with
    | nil => cases h
    | cons x a =>
      rw [minus, List.length_cons, List.length_cons, ih (Nat.succ.inj h)]

theorem merge_length {a b : List (Nat × Nat)} (h : a.length = b.length) :
    (merge a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b => rw [merge, List.length_cons, List.length_cons, ih (Nat.succ.inj h)]

theorem bool_count : ∀ x y : Bool, (!x || y) = true →
    (if (y && !x) == true then 1 else 0) + (if x == true then 1 else 0) =
      (if y == true then 1 else 0 : Nat) := by decide

theorem minus_count {a b : List Bool} (h : under a b = true) :
    (minus b a).count true + a.count true = b.count true := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y b => cases h
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      rw [under, Bool.and_eq_true] at h
      have rest := ih h.2
      have here := bool_count x y h.1
      rw [minus, List.count_cons, List.count_cons, List.count_cons]
      omega

theorem count_none {a : List Bool} (h : a.count true = 0) :
    a = List.replicate a.length false := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.count_cons] at h
    cases x
    · rw [List.length_cons, List.replicate_succ, ← ih h]
    · exact absurd h (Nat.succ_ne_zero _)

-- One term of the value on v ++ w: the tracks of m placed on v, the
-- others on w.
theorem Spot.term_merge (s : Spot R D) (v w : List A) (m : List Bool)
    (len : m.length = s.free.length) (sub : under m s.free = true)
    (c1 c2 : List (Nat × Nat)) (h1 : c1 ∈ places m 0 v.length)
    (h2 : c2 ∈ places (minus s.free m) 0 w.length) :
    s.term t d c rs (v ++ w) (merge c1 (shift v.length c2)) =
      (s.after v m c1).term t d c rs w c2 := by
  have h1' : c1 ∈ places (minus m (List.replicate m.length false)) 0 v.length := by
    rw [minus_none]; exact h1
  have h2' : shift v.length c2 ∈ places (minus s.free m) (0 + v.length) w.length := by
    rw [places_shift]; exact List.mem_map_of_mem h2
  have mk := marks_merge _ m s.free (under_none m) sub 0 v.length w.length h1' h2'
  have l2 : (shift v.length c2).length = c1.length := by
    rw [shift, List.length_map, places_length h2, places_length h1, minus_length len, len]
  have lm := merge_length l2.symm
  have left (q : Nat) : R.chunk (merge c1 (shift v.length c2)) 0 v 0 q = R.chunk c1 0 v 0 q :=
    chunk_congr R _ _ 0 v 0 q (fun k _ lt => by rw [mk, ite_eq_left lt])
  have right (q : Nat) : R.chunk (merge c1 (shift v.length c2)) 0 w (0 + v.length) q =
      R.chunk c2 0 w 0 q := by
    rw [← chunk_shift R c2 w 0 v.length q]
    exact chunk_congr R _ _ 0 w _ q
      (fun k ge _ => by rw [mk, ite_eq_right (Nat.not_lt.mpr ge)])
  have gl : gate R D v 0 (merge c1 (shift v.length c2)) = gate R D v 0 c1 :=
    gate_local R D v 0 _ _ lm (fun j _ lt h => by rw [mk, ite_eq_left lt])
  have gr : gate R D w (0 + v.length) (merge c1 (shift v.length c2)) = gate R D w 0 c2 := by
    rw [← gate_shift R D w 0 c2 v.length]
    exact gate_local R D w _ _ _ (lm.trans l2.symm)
      (fun j ge _ h => by rw [mk, ite_eq_right (Nat.not_lt.mpr ge)])
  unfold Spot.term Spot.after
  rw [chunk_append, left, right, gate_append, gl, gr, minus_length len, mul_assoc]

theorem Spot.val_split (s : Spot R D) (v w : List A) :
    s.val t d c rs (v ++ w) = sum (masks s.free.length) (fun m =>
      if under m s.free = true then
        sum (places m 0 v.length) (fun c1 => (s.after v m c1).val t d c rs w)
      else 0) := by
  have key := places_split (List.replicate s.free.length false) s.free
    (under_none s.free) 0 v.length w.length (s.term t d c rs (v ++ w))
  rw [minus_none, List.length_replicate] at key
  unfold Spot.val
  rw [List.length_append, key]
  apply sum_congr
  intro m hm
  have len := (masks_mem _ m).mp hm
  have low : under (List.replicate s.free.length false) m = true := by
    rw [← len]; exact under_none m
  by_cases sub : under m s.free = true
  · rw [ite_eq_left ⟨low, sub⟩, ite_eq_left sub, ← len, minus_none]
    apply sum_congr
    intro c1 h1
    rw [places_shift, sum_map]
    exact sum_congr (fun c2 h2 => s.term_merge t d c rs v w m len sub c1 c2 h1 h2)
  · rw [ite_eq_right (fun h => sub h.2), ite_eq_right sub]

theorem Spot.after_none (s : Spot R D) (v : List A) :
    s.after v (List.replicate s.free.length false)
      (List.replicate s.free.length away) = s.quiet v := by
  have out : 0 ∉ (List.replicate s.free.length away).map Prod.fst := by
    intro h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    rw [(List.mem_replicate.mp hx).2] at e
    cases e
  unfold Spot.after Spot.quiet
  rw [Spot.mk.injEq]
  exact ⟨rfl, R.blank_chunk 0 0 _ _ v out,
    by rw [gate_quiet R D v 0 _ (fun j _ _ => marks_away _ j 0)], minus_none _⟩

noncomputable def anchor (R : DFA A B) (D : Nat) (t d : Nat) (c : B) (rs : List Rat) :
    Scheme A (Spot R D) where
  rank s := s.free.count true
  quiet := Spot.quiet
  loud := Spot.loud
  val := Spot.val t d c rs
  split s v w := by
    have nd := masks_nodup s.free.length
    have mem : List.replicate s.free.length false ∈ masks s.free.length :=
      (masks_mem _ _).mpr List.length_replicate
    rw [s.val_split, sum_pull _ _ nd mem, ite_eq_left (under_none s.free), places_none,
      sum, sum, Rat.add_zero, s.after_none]
    congr 1
    unfold Spot.loud
    rw [sum_flat, sum_filter]
    apply sum_congr
    intro m _
    by_cases e : m = List.replicate s.free.length false
    · rw [ite_eq_left e, ite_eq_right]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => h.2 e
    · rw [ite_eq_right e]
      by_cases sub : under m s.free = true
      · rw [ite_eq_left sub, ite_eq_left, sum_map]
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨sub, e⟩
      · rw [ite_eq_right sub, ite_eq_right]
        rw [Bool.and_eq_true]
        exact fun h => sub h.1
  lower s v s' mem := by
    obtain ⟨m, hm, hs⟩ := List.mem_flatMap.mp mem
    obtain ⟨c1, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨inm, cond⟩ := List.mem_filter.mp hm
    rw [Bool.and_eq_true, decide_eq_true_eq] at cond
    have total := minus_count cond.1
    have some : m.count true ≠ 0 := by
      intro zero
      apply cond.2
      rw [← (masks_mem _ m).mp inm]
      exact count_none zero
    change (minus s.free m).count true < s.free.count true
    omega

end Words.Cover
