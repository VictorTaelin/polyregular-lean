-- The census is a value of the scheme
-- ===================================
-- The census of a reader on a word sums over the candidate slots. Sorted
-- by tag and arity, the candidates of one kind are the placements of the
-- free tracks of a starting spot, and the count of the candidates before
-- one of them is heard from its gate. So the census is the value of the
-- scheme of the reader at the starting spots, one for each tag and arity.
import Anchors

namespace Words.Cover

variable {A B : Type} (R : DFA A B) (D t d : Nat) (c : B) (rs : List Rat)

noncomputable def starts : List (Rat × Spot R D) :=
  (List.range t).flatMap (fun tag => (List.range (d+1)).map (fun r =>
    (1, ⟨tag, R.start [tag, r], 1, List.replicate r true, R.ready _⟩)))

theorem starts_rank (p : Rat × Spot R D) (h : p ∈ starts R D t d) :
    (anchor R D t d c rs).rank p.2 ≤ d := by
  obtain ⟨tag, _, hp⟩ := List.mem_flatMap.mp h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  change (List.replicate r true).count true ≤ d
  rw [List.count_replicate_self]
  exact Nat.le_of_lt_succ (List.mem_range.mp hr)

variable {d}

theorem read_one (u : List A) (tag : Nat) {cs : List (Nat × Nat)} (h : cs.length ≤ d) :
    R.read [u] (.one (slot d tag cs)) =
      R.finish (R.chunk cs 0 u 0 (R.start [tag, cs.length])) := by
  unfold DFA.read slot
  simp only [Test.coords, Test.tags, List.take_of_length_le h]
  rfl

theorem read_two (u : List A) (tag tag' : Nat) {cs cs' : List (Nat × Nat)}
    (h : cs.length ≤ d) (h' : cs'.length ≤ d) :
    R.read [u] (.two (slot d tag cs) (slot d tag' cs')) =
      R.finish (R.chunk (cs ++ cs') 0 u 0 (R.start [tag, cs.length, tag', cs'.length])) := by
  unfold DFA.read slot
  simp only [Test.coords, Test.tags, List.take_of_length_le h, List.take_of_length_le h']
  rfl

theorem hole_length {D r : Nat} (le : r ≤ D) : (hole D r).length = D := by
  rw [hole, List.length_append, List.length_replicate, List.length_replicate]
  omega

theorem minus_hole (r k : Nat) :
    minus (List.replicate (r + k) true) (List.replicate r false ++ List.replicate k true) =
      List.replicate r true ++ List.replicate k false := by
  induction r with
  | zero =>
    rw [Nat.zero_add, List.replicate_zero, List.nil_append, List.replicate_zero,
      List.nil_append, minus_self, List.length_replicate]
  | succ r ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, minus, ih]
    rfl

theorem places_pad (r k lo n : Nat) :
    places (List.replicate r true ++ List.replicate k false) lo n =
      (places (List.replicate r true) lo n).map (· ++ List.replicate k away) := by
  induction r with
  | zero => rw [List.replicate_zero, List.nil_append, places_none]; rfl
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, places, places, ih, List.map_flatMap]
    congr 1
    funext j
    rw [List.map_map, List.map_map]
    rfl

theorem peek_good {c D : Nat} (x : Mat (Cell c D)) {i j : Nat × Nat × List Bool}
    (hi : Good c D i) (hj : Good c D j) : peek x i j = x (cell i hi) (cell j hj) := by
  unfold peek
  split
  · rfl
  · contradiction

variable {D}

-- The candidates before an anchor, counted by the reader, are heard from
-- the gate of the word with the anchor in the background.
theorem heard_gate (le : d ≤ D) (u : List A) (tag : Nat) {cs : List (Nat × Nat)}
    (short : cs.length ≤ d) :
    sum (cands t d u.length) (fun s' => bit (R.read [u] (.two (slot d tag cs) s')).2.2) =
      heard R t d D tag cs.length (gate R D u 0 cs) := by
  unfold cands spots heard
  rw [sum_flat]
  apply sum_congr
  intro tag' _
  rw [sum_map, sum_flat]
  apply sum_congr
  intro r' hr'
  have lr : r' ≤ D := Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp hr')) le
  have full : Good R.count D (cs.length, R.start [tag, cs.length, tag', r'], hole D r') :=
    ⟨Nat.le_trans short le, R.ready _, hole_length lr⟩
  have under_hole : under (hole D r') (List.replicate D true) = true := by
    have h := under_full (hole D r')
    rw [hole_length lr] at h
    exact h
  have split : minus (List.replicate D true) (hole D r') =
      List.replicate r' true ++ List.replicate (D - r') false := by
    have h := minus_hole r' (D - r')
    rw [Nat.add_sub_cancel' lr] at h
    exact h
  have each (q : Nat) (lt : q < R.count) :
      peek (gate R D u 0 cs) (cs.length, R.start [tag, cs.length, tag', r'], hole D r')
        (cs.length, q, List.replicate D true) =
      sum (places (List.replicate r' true) 0 u.length) (fun cs' =>
        bit (R.chunk (cs ++ cs') 0 u 0 (R.start [tag, cs.length, tag', r']) = q)) := by
    rw [peek_good _ full ⟨Nat.le_trans short le, lt, List.length_replicate⟩]
    refine (entry_pos R u 0 cs (cs.length, R.start [tag, cs.length, tag', r'], hole D r')
      (cs.length, q, List.replicate D true) rfl under_hole).trans ?_
    rw [split, places_pad, sum_map]
    apply sum_congr
    intro cs' _
    rw [back, ite_eq_left rfl, ← List.append_assoc]
    congr 2
    exact chunk_congr R _ _ 0 u 0 _ (fun k _ _ => by
      rw [marks_append, marks_away, List.append_nil])
  rw [sum_congr (fun q hq => congrArg (bit (R.finish q).2.2 * ·)
    (each q (List.mem_range.mp hq)))]
  rw [sum_congr (fun q _ => (sum_mul _ _ _).symm), sum_swap]
  apply sum_congr
  intro cs' hcs
  have len : cs'.length = r' := by rw [places_length hcs, List.length_replicate]
  rw [read_two R u tag tag' short (len ▸ Nat.le_of_lt_succ (List.mem_range.mp hr')), len]
  rw [sum_congr (fun q _ => Rat.mul_comm _ _)]
  exact (sum_bit R.count _ (fun q => bit (R.finish q).2.2)
    (R.chunk_legal _ _ _ _ _ (R.ready _))).symm

theorem census_value (le : d ≤ D) (u : List A) :
    census R t d rs c u = (anchor R D t d c rs).value (starts R D t d) u := by
  unfold census Scheme.value starts cands spots
  rw [sum_flat, sum_flat]
  apply sum_congr
  intro tag _
  rw [sum_map, sum_flat, sum_map]
  apply sum_congr
  intro r hr
  have lr : r ≤ d := Nat.le_of_lt_succ (List.mem_range.mp hr)
  rw [Rat.one_mul]
  change _ = sum (places (List.replicate r true) 0 u.length) _
  apply sum_congr
  intro cs hcs
  have len : cs.length = r := by rw [places_length hcs, List.length_replicate]
  have heard := heard_gate R t le u tag (len ▸ lr : cs.length ≤ d)
  unfold cands spots at heard
  unfold Spot.term
  rw [heard, read_one R u tag (len ▸ lr : cs.length ≤ d), len,
    Lean.Grind.Semiring.one_mul, List.length_replicate]

end Words.Cover
