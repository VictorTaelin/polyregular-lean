-- Moments of the output word
-- ==========================
-- The tally of an output word sums, over the ranks 1, 2, ... that carry a
-- given letter, a product of linear factors of the rank. Two different
-- words have different tallies for some letter and some factors. The run
-- of an interpretation has a tally the reader alone determines: sum over
-- the candidate slots whose label is the letter, with the rank of a slot
-- counted as the number of candidate slots the reader puts before it.
import Template
import Places

namespace Words.Cover

variable {A B : Type} {d : Nat}

def root : List Rat → Rat → Rat
  | [], _ => 1
  | r::rs, x => (x - r) * root rs x

noncomputable def tally (rs : List Rat) (c : B) (o : List B) : Rat :=
  sum (List.range (o.length + 1)) (fun k => bit (look o k = some c) * root rs k)

def slot (d tag : Nat) (cs : List (Nat × Nat)) : Slot d :=
  ⟨tag, cs.take d, by rw [List.length_take]; exact Nat.min_le_left _ _⟩

def spots (d n : Nat) : List (List (Nat × Nat)) :=
  (List.range (d+1)).flatMap (fun r => places (List.replicate r true) 0 n)

def cands (t d n : Nat) : List (Slot d) :=
  (List.range t).flatMap (fun tag => (spots d n).map (slot d tag))

noncomputable def census (R : DFA A B) (t d : Nat) (rs : List Rat) (c : B)
    (u : List A) : Rat :=
  sum (cands t d u.length) (fun s =>
    bit ((R.read [u] (.one s)).2.1 = some c) *
    root rs (sum (cands t d u.length) (fun s' => bit (R.read [u] (.two s s')).2.2)))

-- The numbers below n other than k: the roots that single out the rank k.
def others (n k : Nat) : List Rat :=
  ((List.range n).filter (· ≠ k)).map (fun j : Nat => (j : Rat))

-- A coordinate on the word of length n stays; any other moves, off the word.
def bump (n : Nat) : Nat × Nat → Nat × Nat
  | (b, k) => (2 * b + (k + 1 - n), k)

def lift (n : Nat) (s : Slot d) : Slot d :=
  ⟨s.tag, s.coords.map (bump n), by rw [List.length_map]; exact s.arity⟩

theorem root_zero (rs : List Rat) (x : Rat) : root rs x = 0 ↔ x ∈ rs := by
  induction rs with
  | nil => exact ⟨fun (h : (1 : Rat) = 0) => absurd h (by decide), fun h => nomatch h⟩
  | cons r rs ih =>
    rw [root, Rat.mul_eq_zero, ih, List.mem_cons]
    refine or_congr_left ⟨fun h => ?_, fun h => by rw [h, Rat.sub_self]⟩
    rw [← Rat.sub_add_cancel (a := x) (b := r), h, Rat.zero_add]

theorem root_others (n k j : Nat) : root (others n k) j = 0 ↔ j < n ∧ j ≠ k := by
  rw [root_zero, others, List.mem_map]
  constructor
  · rintro ⟨i, hi, e⟩
    obtain ⟨a, b⟩ := List.mem_filter.mp hi
    rw [← Rat.natCast_inj.mp e]
    exact ⟨List.mem_range.mp a, of_decide_eq_true b⟩
  · rintro ⟨a, b⟩
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr a, decide_eq_true b⟩, rfl⟩

theorem tally_only (rs : List Rat) (c : B) (o : List B) (k : Nat)
    (h : ∀ j, j ≤ o.length → j ≠ k → root rs j = 0) :
    tally rs c o = bit (look o k = some c) * root rs k := by
  by_cases le : k ≤ o.length
  · refine (sum_congr fun j hj => ?_).trans
      (sum_pick k (fun j => bit (look o j = some c) * root rs j) List.nodup_range
        (List.mem_range.mpr (Nat.lt_succ_of_le le)))
    by_cases e : j = k
    · rw [ite_eq_left e]
    · rw [ite_eq_right e, h j (Nat.le_of_lt_succ (List.mem_range.mp hj)) e, Rat.mul_zero]
  · have dead : look o k ≠ some c := by
      cases k with
      | zero => exact absurd (Nat.zero_le _) le
      | succ i =>
        rw [look, List.getElem?_eq_none (l := o) (i := i) (by omega)]
        exact nofun
    rw [bit_false dead, Rat.zero_mul]
    exact sum_none fun j hj => by
      have lt := List.mem_range.mp hj
      rw [h j (by omega) (by omega), Rat.mul_zero]

theorem tally_apart_at (o o' : List B) (k : Nat) (c : B) (h : look o k = some c)
    (h' : look o' k ≠ some c) : ∃ rs, tally rs c o ≠ tally rs c o' := by
  refine ⟨others (o.length + o'.length + 1) k, ?_⟩
  have zero (j : Nat) (le : j ≤ o.length + o'.length) (ne : j ≠ k) :=
    (root_others (o.length + o'.length + 1) k j).mpr ⟨Nat.lt_succ_of_le le, ne⟩
  rw [tally_only _ c o k fun j le => zero j (Nat.le_trans le (Nat.le_add_right _ _)),
    tally_only _ c o' k fun j le => zero j (Nat.le_trans le (Nat.le_add_left _ _)),
    bit_true h, bit_false h', Rat.one_mul, Rat.zero_mul]
  exact fun e => ((root_others _ k k).mp e).2 rfl

theorem tally_apart (o o' : List B) (ne : o ≠ o') :
    ∃ (rs : List Rat) (c : B), tally rs c o ≠ tally rs c o' := by
  obtain ⟨i, hi⟩ := Classical.not_forall.mp fun all => ne (List.ext_getElem? all)
  cases e : o[i]? with
  | some c =>
    obtain ⟨rs, h⟩ := tally_apart_at o o' (i+1) c e fun e' => hi (e.trans e'.symm)
    exact ⟨rs, c, h⟩
  | none =>
    cases e' : o'[i]? with
    | none => exact absurd (e.trans e'.symm) hi
    | some c =>
      obtain ⟨rs, h⟩ := tally_apart_at o' o (i+1) c e' fun x => nomatch e.symm.trans x
      exact ⟨rs, c, h.symm⟩

theorem rank_pos {v : View B d} {s : Slot d} (h : v.live s) :
    v.rank s = some (v.pos s) := by
  unfold View.pos
  cases e : v.rank s with
  | none => exact absurd e h
  | some k => rfl

-- A sum over slots that only reads the rank of the live ones is a sum over
-- the ranks: every rank belongs to exactly one slot.
theorem sum_live (v : View B d) {l : List (Slot d)} (nd : l.Nodup)
    (cov : ∀ s, v.live s → s ∈ l) (g : Nat → Rat) :
    sum l (fun s => bit (v.live s) * g (v.pos s)) =
      sum (List.range (v.word.length + 1)) g := by
  have one (s : Slot d) : bit (v.live s) * g (v.pos s) =
      sum (List.range (v.word.length + 1))
        (fun k => if k = v.pos s then bit (v.live s) * g k else 0) :=
    (sum_pick (v.pos s) (fun k => bit (v.live s) * g k) List.nodup_range
      (List.mem_range.mpr (Nat.lt_succ_of_le (v.pos_le s)))).symm
  rw [sum_congr (fun s _ => one s), sum_swap]
  refine sum_congr fun k hk => ?_
  obtain ⟨s0, r0, only⟩ := v.exact_pos k (Nat.le_of_lt_succ (List.mem_range.mp hk))
  have lv : v.live s0 := fun h => nomatch r0.symm.trans h
  refine (sum_congr fun s _ => ?_).trans (sum_pick s0 (fun _ => g k) nd (cov s0 lv))
  by_cases e : s = s0
  · rw [ite_eq_left e, e, ite_eq_left (Option.some.inj (r0.symm.trans (rank_pos lv))),
      bit_true lv, Rat.one_mul]
  · rw [ite_eq_right e]
    by_cases lv' : v.live s
    · exact ite_eq_right fun p => e (only s ((rank_pos lv').trans (congrArg some p.symm)))
    · rw [bit_false lv', Rat.zero_mul, ite_self]

theorem sum_below (p n : Nat) :
    sum (List.range n) (fun k => bit (k < p)) = (min n p : Nat) := by
  induction n with
  | zero => rw [Nat.zero_min]; rfl
  | succ n ih =>
    rw [List.range_succ, sum_append, ih, sum, sum, Rat.add_zero]
    by_cases h : n < p
    · rw [bit_true h, Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h]
      exact (Rat.natCast_add n 1).symm
    · rw [bit_false h, Rat.add_zero, Nat.min_eq_right (Nat.le_of_not_lt h),
        Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt h))]

-- The census of a view over a list holding each live slot once is the
-- tally of its word.
theorem census_view (v : View B d) {l : List (Slot d)} (nd : l.Nodup)
    (cov : ∀ s, v.live s → s ∈ l) (rs : List Rat) (c : B) :
    sum l (fun s => bit (v.label s = some c) *
      root rs (sum l (fun s' => bit (v.less s s')))) = tally rs c v.word := by
  have count (s : Slot d) : sum l (fun s' => bit (v.less s s')) = (v.pos s : Nat) :=
    (sum_congr fun s' _ => bit_and (v.live s') (v.pos s' < v.pos s)).trans
      ((sum_live v nd cov fun k => bit (k < v.pos s)).trans ((sum_below _ _).trans
        (congrArg Nat.cast (Nat.min_eq_right (Nat.le_succ_of_le (v.pos_le s))))))
  refine (sum_congr fun s _ => ?_).trans
    (sum_live v nd cov fun k => bit (look v.word k = some c) * root rs k)
  rw [count s]
  by_cases lv : v.live s
  · rw [bit_true lv, Rat.one_mul]
    rfl
  · have dead : v.label s ≠ some c := by
      unfold View.label View.pos
      rw [Classical.not_not.mp lv]
      exact (Option.some_ne_none c).symm
    rw [bit_false lv, bit_false dead, Rat.zero_mul, Rat.zero_mul]

theorem marks_bump (n j : Nat) (lt : j < n) (cs : List (Nat × Nat)) (h : Nat) :
    marks 0 j (cs.map (bump n)) h = marks 0 j cs h := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b, k⟩ := c
    rw [List.map_cons, bump, marks, marks, ih]
    simp only [show (2 * b + (k + 1 - n) = 0 ∧ k = j) ↔ (b = 0 ∧ k = j) by omega]

theorem chunk_same (R : DFA A B) (cs cs' : List (Nat × Nat)) (w : List A) (j q : Nat)
    (h : ∀ k, k < j + w.length → marks 0 k cs 0 = marks 0 k cs' 0) :
    R.chunk cs 0 w j q = R.chunk cs' 0 w j q := by
  induction w generalizing j q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.chunk, DFA.chunk, h j (by rw [List.length_cons]; omega)]
    exact ih _ _ fun k hk => h k (by rw [List.length_cons]; omega)

-- Two tests with the same tags and the same marks on the one block get
-- the same answer.
theorem observe_same (T : Interpretation A B d) (u : List A) (t t' : Test d)
    (tags : t.tags = t'.tags)
    (h : ∀ k, k < u.length → marks 0 k t.coords 0 = marks 0 k t'.coords 0) :
    t.observe (T.view [u]) = t'.observe (T.view [u]) := by
  rw [← T.marked, ← T.marked]
  unfold DFA.read
  rw [tags]
  exact congrArg _ (chunk_same T.reader _ _ u 0 _ fun k hk => h k (by omega))

-- Every coordinate of a live slot is a position of the one block: the
-- slot with the other coordinates moved would be live at the same rank.
theorem live_coords (T : Interpretation A B d) (u : List A) (s : Slot d)
    (lv : (T.view [u]).live s) : ∀ c ∈ s.coords, c.1 = 0 ∧ c.2 < u.length := by
  have one := observe_same T u (.one (lift u.length s)) (.one s)
    (by simp only [Test.tags, lift, List.length_map])
    (fun k hk => marks_bump _ k hk _ _)
  have right := observe_same T u (.two s (lift u.length s)) (.two s s)
    (by simp only [Test.tags, lift, List.length_map])
    (fun k hk => by simp only [Test.coords, lift, marks_append, marks_bump _ k hk])
  have left := observe_same T u (.two (lift u.length s) s) (.two s s)
    (by simp only [Test.tags, lift, List.length_map])
    (fun k hk => by
      simp only [Test.coords, lift, marks_append, marks_bump _ k hk, List.length_map])
  have lv' : (T.view [u]).live (lift u.length s) := (congrArg Prod.fst one).mpr lv
  have no (x : (T.view [u]).less s s) : False := Nat.lt_irrefl _ x.2
  have eq : (T.view [u]).pos (lift u.length s) = (T.view [u]).pos s :=
    Nat.le_antisymm
      (Nat.le_of_not_lt fun x => no ((congrArg (·.2.2) left).mp ⟨lv, x⟩))
      (Nat.le_of_not_lt fun x => no ((congrArg (·.2.2) right).mp ⟨lv', x⟩))
  obtain ⟨s0, _, only⟩ := (T.view [u]).exact_pos _ ((T.view [u]).pos_le s)
  have same : lift u.length s = s :=
    (only _ ((rank_pos lv').trans (congrArg some eq))).trans (only _ (rank_pos lv)).symm
  intro c hc
  have fix : bump u.length c = c :=
    List.map_inj_left.mp ((congrArg Slot.coords same).trans (List.map_id _).symm) c hc
  obtain ⟨b, k⟩ := c
  rw [bump, Prod.mk.injEq] at fix
  show b = 0 ∧ k < u.length
  omega

theorem spots_length {n : Nat} {cs : List (Nat × Nat)} (h : cs ∈ spots d n) :
    cs.length ≤ d := by
  obtain ⟨r, hr, m⟩ := List.mem_flatMap.mp h
  rw [places_length m, List.length_replicate]
  exact Nat.le_of_lt_succ (List.mem_range.mp hr)

theorem spots_nodup (d n : Nat) : (spots d n).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun r _ => places_nodup _ _ _, List.nodup_range.imp ?_⟩
  intro r r' ne x hx y hy e
  apply ne
  rw [← List.length_replicate (n := r) (a := true), ← places_length hx, e,
    places_length hy, List.length_replicate]

theorem cands_nodup (t d n : Nat) : (cands t d n).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun tag _ => ?_, List.nodup_range.imp ?_⟩
  · exact List.pairwise_map.mpr ((spots_nodup d n).imp_of_mem fun hx hy ne e =>
      ne ((List.take_of_length_le (spots_length hx)).symm.trans ((congrArg Slot.coords e).trans
        (List.take_of_length_le (spots_length hy)))))
  · intro a b ne x hx y hy e
    obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨cs', _, rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Slot.tag e)

theorem cands_mem (t n : Nat) (s : Slot d) (tag : s.tag < t)
    (on : ∀ c ∈ s.coords, c.1 = 0 ∧ c.2 < n) : s ∈ cands t d n := by
  refine List.mem_flatMap.mpr ⟨s.tag, List.mem_range.mpr tag,
    List.mem_map.mpr ⟨s.coords, ?_, ?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨s.coords.length,
      List.mem_range.mpr (Nat.lt_succ_of_le s.arity), (places_full _ _ _).mpr ⟨rfl, on⟩⟩
  · exact (Slot.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, List.take_of_length_le s.arity⟩

theorem census_run (T : Interpretation A B d) (t : Nat) (tagged : T.Tagged t)
    (rs : List Rat) (c : B) (u : List A) :
    tally rs c (T.run u) = census T.reader t d rs c u := by
  have w : (T.view [u]).word = T.run u := by rw [T.word, List.flatten_singleton]
  rw [← w, ← census_view (T.view [u]) (cands_nodup t d u.length)
    (fun s lv => cands_mem t u.length s (tagged [u] s lv) (live_coords T u s lv)) rs c]
  simp only [census, T.marked, Test.observe]

end Words.Cover
