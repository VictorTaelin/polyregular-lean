-- Placements of tracks
-- ====================
-- A track is a coordinate of a slot. On a one-block input it sits at a
-- position (0, k) of the word, or away, at a coordinate no letter has. A
-- mask says which tracks to place; places lists every placement of the
-- masked tracks on n consecutive positions from lo, the others away. The
-- placements on a word u ++ v are the merges of a placement of some of
-- the tracks on u with a placement of the rest on v.
import Automata
import Matrices

namespace Words.Cover

def away : Nat × Nat := (1, 0)

def places : List Bool → Nat → Nat → List (List (Nat × Nat))
  | [], _, _ => [[]]
  | true :: m, lo, n =>
    (List.range n).flatMap (fun k => (places m lo n).map ((0, lo + k) :: ·))
  | false :: m, lo, n => (places m lo n).map (away :: ·)

def merge : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | a::as, b::bs => (if a.1 = 0 then a else b) :: merge as bs
  | _, _ => []

def shift (a : Nat) (cs : List (Nat × Nat)) : List (Nat × Nat) :=
  cs.map (fun c => if c.1 = 0 then (0, c.2 + a) else c)

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).flatMap (fun m => [false :: m, true :: m])

def under : List Bool → List Bool → Bool
  | [], [] => true
  | a::as, b::bs => (!a || b) && under as bs
  | _, _ => false

def minus : List Bool → List Bool → List Bool
  | b::bs, a::as => (b && !a) :: minus bs as
  | _, _ => []

variable {a b m : List Bool} {cs c1 c2 : List (Nat × Nat)} {lo n : Nat}

theorem masks_mem (n : Nat) (m : List Bool) : m ∈ masks n ↔ m.length = n := by
  induction n generalizing m with
  | zero => exact List.mem_singleton.trans List.length_eq_zero_iff.symm
  | succ n ih =>
    refine List.mem_flatMap.trans ⟨fun ⟨t, ht, hm⟩ => ?_, fun h => ?_⟩
    · rcases List.mem_cons.mp hm with e | hm
      · rw [e, List.length_cons, (ih t).mp ht]
      · rw [List.mem_singleton.mp hm, List.length_cons, (ih t).mp ht]
    · rcases m with _ | ⟨x, t⟩
      · exact absurd h (Nat.succ_ne_zero n).symm
      · refine ⟨t, (ih t).mpr (Nat.succ.inj h), ?_⟩
        cases x
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    have tl (t x : List Bool) (hx : x ∈ [false :: t, true :: t]) : x.tail = t :=
      (List.mem_cons.mp hx).elim (fun e => e ▸ rfl) (fun hx => List.mem_singleton.mp hx ▸ rfl)
    refine List.pairwise_flatMap.mpr ⟨fun t _ => ?_, List.Pairwise.imp ?_ ih⟩
    · exact List.pairwise_pair.mpr (fun e => Bool.false_ne_true (List.cons.inj e).1)
    · exact fun ne x hx y hy e =>
        ne ((tl _ x hx).symm.trans ((congrArg List.tail e).trans (tl _ y hy)))

theorem under_tail {x y : Bool} (h : under (x :: a) (y :: b) = true) : under a b = true :=
  (Bool.and_eq_true_iff.mp h).2

theorem under_refl (m : List Bool) : under m m = true := by
  induction m with
  | nil => rfl
  | cons x m ih => cases x <;> exact ih

theorem under_length (h : under a b = true) : a.length = b.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b => exact absurd h Bool.false_ne_true
  | cons x a ih =>
    cases b with
    | nil => exact absurd h Bool.false_ne_true
    | cons y b => exact congrArg (· + 1) (ih (under_tail h))

theorem under_none (m : List Bool) :
    under (List.replicate m.length false) m = true := by
  induction m with
  | nil => rfl
  | cons x m ih => exact ih

theorem under_full (m : List Bool) :
    under m (List.replicate m.length true) = true := by
  induction m with
  | nil => rfl
  | cons x m ih => cases x <;> exact ih

theorem under_both (h : under a b = true) :
    a.count true ≤ b.count true ∧ (a.count true = b.count true → a = b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | cons y b => exact absurd h Bool.false_ne_true
  | cons x a ih =>
    match x, b, h with
    | _, [], h => exact absurd h Bool.false_ne_true
    | true, false :: b, h => exact absurd h Bool.false_ne_true
    | false, false :: b, h =>
      rw [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_of_ne Bool.false_ne_true]
      exact ⟨(ih h).1, fun e => congrArg (false :: ·) ((ih h).2 e)⟩
    | false, true :: b, h =>
      rw [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self]
      exact ⟨Nat.le_succ_of_le (ih h).1, fun e => absurd (ih h).1 (by omega)⟩
    | true, true :: b, h =>
      rw [List.count_cons_self, List.count_cons_self]
      exact ⟨Nat.succ_le_succ (ih h).1,
        fun e => congrArg (true :: ·) ((ih h).2 (Nat.succ.inj e))⟩

theorem under_count (h : under a b = true) : a.count true ≤ b.count true :=
  (under_both h).1

theorem under_same (h : under a b = true) (e : a.count true = b.count true) :
    a = b :=
  (under_both h).2 e

theorem minus_none (m : List Bool) :
    minus m (List.replicate m.length false) = m := by
  induction m with
  | nil => rfl
  | cons x m ih => cases x <;> exact congrArg (_ :: ·) ih

theorem minus_self (m : List Bool) :
    minus m m = List.replicate m.length false := by
  induction m with
  | nil => rfl
  | cons x m ih => cases x <;> exact congrArg (false :: ·) ih

-- A placement of a mask x :: m is a first coordinate, away or placed if x
-- holds, before a placement of m.
theorem places_cons {x : Bool} (h : cs ∈ places (x :: m) lo n) :
    ∃ p c, c ∈ places m lo n ∧ p :: c = cs ∧
      (p = away ∨ x = true ∧ ∃ k, k < n ∧ p = (0, lo + k)) := by
  cases x with
  | false =>
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    exact ⟨_, c, hc, e, Or.inl rfl⟩
  | true =>
    obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hc
    exact ⟨_, c, hc, e, Or.inr ⟨rfl, k, List.mem_range.mp hk, rfl⟩⟩

theorem places_length (h : cs ∈ places m lo n) : cs.length = m.length := by
  induction m generalizing cs with
  | nil => exact congrArg List.length (List.mem_singleton.mp h)
  | cons x m ih =>
    obtain ⟨p, c, hc, rfl, _⟩ := places_cons h
    exact congrArg (· + 1) (ih hc)

theorem places_nodup (m : List Bool) (lo n : Nat) : (places m lo n).Nodup := by
  induction m with
  | nil => exact List.pairwise_singleton _ _
  | cons x m ih =>
    have tl (p : Nat × Nat) : (places m lo n).map (p :: ·) |>.Nodup :=
      List.Pairwise.map _ (fun _ _ ne e => ne (List.cons.inj e).2) ih
    cases x with
    | false => exact tl away
    | true =>
      refine List.pairwise_flatMap.mpr ⟨fun k _ => tl _, List.Pairwise.imp ?_ List.nodup_range⟩
      intro k k' ne x hx y hy e
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
      exact ne (Nat.add_left_cancel (Prod.mk.inj (List.cons.inj e).1).2)

theorem places_none (r lo n : Nat) :
    places (List.replicate r false) lo n = [List.replicate r away] := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (List.map (away :: ·)) ih

theorem places_full (r n : Nat) (cs : List (Nat × Nat)) :
    cs ∈ places (List.replicate r true) 0 n ↔
      cs.length = r ∧ ∀ c ∈ cs, c.1 = 0 ∧ c.2 < n := by
  induction r generalizing cs with
  | zero =>
    refine List.mem_singleton.trans ⟨fun e => ?_, fun h => List.length_eq_zero_iff.mp h.1⟩
    rw [e]; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | succ r ih =>
    refine List.mem_flatMap.trans ⟨fun ⟨k, hk, hm⟩ => ?_, fun ⟨hl, hc⟩ => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      obtain ⟨l, q⟩ := (ih c).mp hc
      refine ⟨congrArg (· + 1) l, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, by rw [Nat.zero_add]; exact List.mem_range.mp hk⟩
      · exact q p hp
    · rcases cs with _ | ⟨⟨b, k⟩, c⟩
      · exact absurd hl (Nat.succ_ne_zero r).symm
      · obtain ⟨rfl, hk⟩ : b = 0 ∧ k < n := hc _ List.mem_cons_self
        refine ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨c, (ih c).mpr
          ⟨Nat.succ.inj hl, fun p hp => hc p (List.mem_cons_of_mem _ hp)⟩, ?_⟩⟩
        rw [Nat.zero_add]

theorem places_range (h : cs ∈ places m lo n) :
    ∀ c ∈ cs, c = away ∨ (c.1 = 0 ∧ lo ≤ c.2 ∧ c.2 < lo + n) := by
  induction m generalizing cs with
  | nil => rw [List.mem_singleton.mp h]; exact fun _ h => absurd h List.not_mem_nil
  | cons x m ih =>
    obtain ⟨p, c, hc, rfl, hp⟩ := places_cons h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.imp id (fun ⟨_, k, hk, e⟩ =>
        e ▸ ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩)
    · exact ih hc q hq

theorem places_shift (m : List Bool) (lo d n : Nat) :
    places m (lo + d) n = (places m lo n).map (shift d) := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    cases x with
    | false =>
      show (places m (lo + d) n).map (away :: ·) =
        ((places m lo n).map (away :: ·)).map (shift d)
      rw [ih, List.map_map, List.map_map]; rfl
    | true =>
      show (List.range n).flatMap (fun k => (places m (lo + d) n).map ((0, lo + d + k) :: ·)) =
        ((List.range n).flatMap (fun k => (places m lo n).map ((0, lo + k) :: ·))).map (shift d)
      rw [ih, List.map_flatMap]
      refine congrArg (fun f => (List.range n).flatMap f) (funext fun k => ?_)
      rw [List.map_map, List.map_map, Nat.add_right_comm]; rfl

theorem sum_when {κ : Type} (c : Prop) [Decidable c] (l : List κ) (f : κ → Rat) :
    (if c then sum l f else 0) = sum l (fun k => if c then f k else 0) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact sum_congr (fun _ _ => (ite_eq_left h).symm)
  · rw [ite_eq_right h]; exact (sum_none (fun _ _ => ite_eq_right h)).symm

theorem sum_masks (n : Nat) (f : List Bool → Rat) :
    sum (masks (n + 1)) f = sum (masks n) (fun t => f (false :: t) + f (true :: t)) := by
  refine (sum_flat _ _ _).trans (sum_congr (fun t _ => ?_))
  show f (false :: t) + (f (true :: t) + 0) = _
  rw [Rat.add_zero]

theorem sum_range (d e : Nat) (f : Nat → Rat) :
    sum (List.range (d + e)) f =
      sum (List.range d) f + sum (List.range e) (fun k => f (d + k)) := by
  rw [List.range_add, sum_append, sum_map]

-- The term of a mask t between s and u in the split below.
def part (F : List (Nat × Nat) → Rat) (lo d e : Nat) (s t u : List Bool) : Rat :=
  if under s t = true ∧ under t u = true then
    sum (places (minus t s) lo d) (fun c1 =>
      sum (places (minus u t) (lo + d) e) (fun c2 => F (merge c1 c2)))
  else 0

theorem part_same (x : Bool) (F : List (Nat × Nat) → Rat) (lo d e : Nat) (s t u : List Bool) :
    part F lo d e (x :: s) (x :: t) (x :: u) =
      part (fun c => F (away :: c)) lo d e s t u := by
  cases x <;>
  · refine congrArg (fun r => if under s t = true ∧ under t u = true then r else 0) ?_
    exact (sum_map _ _ _).trans (sum_congr (fun _ _ => sum_map _ _ _))

theorem part_left (F : List (Nat × Nat) → Rat) (lo d e : Nat) (s t u : List Bool) :
    part F lo d e (false :: s) (true :: t) (true :: u) =
      sum (List.range d) (fun k => part (fun c => F ((0, lo + k) :: c)) lo d e s t u) := by
  refine Eq.trans (congrArg
    (fun r => if under s t = true ∧ under t u = true then r else 0) ?_) (sum_when _ _ _)
  exact (sum_flat _ _ _).trans (sum_congr (fun _ _ =>
    (sum_map _ _ _).trans (sum_congr (fun _ _ => sum_map _ _ _))))

theorem part_right (F : List (Nat × Nat) → Rat) (lo d e : Nat) (s t u : List Bool) :
    part F lo d e (false :: s) (false :: t) (true :: u) =
      sum (List.range e) (fun k => part (fun c => F ((0, lo + (d + k)) :: c)) lo d e s t u) := by
  refine Eq.trans (congrArg
    (fun r => if under s t = true ∧ under t u = true then r else 0) ?_) (sum_when _ _ _)
  refine (sum_map _ _ _).trans ((sum_congr (fun _ _ =>
    (sum_flat _ _ _).trans (sum_congr (fun _ _ => sum_map _ _ _)))).trans ?_)
  rw [sum_swap]
  exact sum_congr (fun k _ => by rw [Nat.add_assoc]; rfl)

-- Every placement on d + e positions is, in one way, the merge of a
-- placement of some of its tracks on the first d positions with a
-- placement of the rest on the last e.
theorem places_split (s u : List Bool) (h : under s u = true) (lo d e : Nat)
    (F : List (Nat × Nat) → Rat) :
    sum (places (minus u s) lo (d + e)) F =
    sum (masks s.length) (fun t =>
      if under s t = true ∧ under t u = true then
        sum (places (minus t s) lo d) (fun c1 =>
          sum (places (minus u t) (lo + d) e) (fun c2 => F (merge c1 c2)))
      else 0) := by
  show _ = sum (masks s.length) (fun t => part F lo d e s t u)
  induction s generalizing u F with
  | nil =>
    cases u with
    | cons y u => exact absurd h Bool.false_ne_true
    | nil =>
      show F [] + 0 = F [] + 0 + 0 + 0
      rw [Rat.add_zero, Rat.add_zero, Rat.add_zero]
  | cons x s ih =>
    rw [List.length_cons, sum_masks]
    match x, u, h with
    | _, [], h => exact absurd h Bool.false_ne_true
    | true, false :: u, h => exact absurd h Bool.false_ne_true
    | false, false :: u, h =>
      refine (sum_map _ _ _).trans ((ih u h _).trans (sum_congr (fun t _ => ?_)))
      have z : part F lo d e (false :: s) (true :: t) (false :: u) = 0 :=
        ite_eq_right (fun c => Bool.false_ne_true c.2)
      rw [part_same, z, Rat.add_zero]
    | true, true :: u, h =>
      refine (sum_map _ _ _).trans ((ih u h _).trans (sum_congr (fun t _ => ?_)))
      have z : part F lo d e (true :: s) (false :: t) (true :: u) = 0 :=
        ite_eq_right (fun c => Bool.false_ne_true c.1)
      rw [part_same, z, Rat.zero_add]
    | false, true :: u, h =>
      refine (sum_flat _ _ _).trans
        ((sum_congr (fun k _ => (sum_map _ _ _).trans (ih u h _))).trans ?_)
      rw [sum_range, sum_swap, sum_swap (List.range e), ← sum_add]
      exact sum_congr (fun t _ => by rw [part_left, part_right]; exact Rat.add_comm _ _)

theorem marks_append (i j h : Nat) (cs ds : List (Nat × Nat)) :
    marks i j (cs ++ ds) h = marks i j cs h ++ marks i j ds (h + cs.length) := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b, k⟩ := c
    rw [List.cons_append, marks, marks, List.length_cons, ih, Nat.add_right_comm h 1]
    by_cases e : b = i ∧ k = j
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e]; rfl

theorem marks_none (j h : Nat) (cs : List (Nat × Nat)) (out : (0, j) ∉ cs) :
    marks 0 j cs h = [] := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b, k⟩ := c
    have ne : ¬(b = 0 ∧ k = j) := fun e => out (e.1 ▸ e.2 ▸ List.mem_cons_self)
    exact (ite_eq_right ne).trans (ih _ (fun m => out (List.mem_cons_of_mem _ m)))

theorem marks_away (r j h : Nat) : marks 0 j (List.replicate r away) h = [] :=
  marks_none j h _ (fun m => Nat.zero_ne_one (congrArg Prod.fst (List.eq_of_mem_replicate m)))

theorem marks_shift (d j h : Nat) (cs : List (Nat × Nat)) :
    marks 0 (j + d) (shift d cs) h = marks 0 j cs h := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b, k⟩ := c
    cases b with
    | zero =>
      show marks 0 (j + d) ((0, k + d) :: shift d cs) h = marks 0 j ((0, k) :: cs) h
      rw [marks, marks, ih]
      simp only [Nat.add_right_cancel_iff]
    | succ b => exact ih (h + 1)

theorem marks_out (h : cs ∈ places m lo n) (j k : Nat) (out : j < lo ∨ lo + n ≤ j) :
    marks 0 j cs k = [] :=
  marks_none j k cs (fun mem => (places_range h _ mem).elim
    (fun e => Nat.zero_ne_one (congrArg Prod.fst e))
    (fun (r : 0 = 0 ∧ lo ≤ j ∧ j < lo + n) => by omega))

theorem marks_merge (s t u : List Bool) (h : under s t = true)
    (k : under t u = true) (lo d e : Nat) (h1 : c1 ∈ places (minus t s) lo d)
    (h2 : c2 ∈ places (minus u t) (lo + d) e) (j i : Nat) :
    marks 0 j (merge c1 c2) i =
      if j < lo + d then marks 0 j c1 i else marks 0 j c2 i := by
  induction s generalizing t u c1 c2 i with
  | nil =>
    rcases t with _ | ⟨z, t⟩
    · cases u <;>
      · rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
        exact (ite_self _).symm
    · exact absurd h Bool.false_ne_true
  | cons x s ih =>
    rcases t with _ | ⟨z, t⟩
    · exact absurd h Bool.false_ne_true
    rcases u with _ | ⟨y, u⟩
    · exact absurd k Bool.false_ne_true
    obtain ⟨p1, a1, m1, rfl, q1⟩ := places_cons h1
    obtain ⟨p2, a2, m2, rfl, q2⟩ := places_cons h2
    have r := ih t u (under_tail h) (under_tail k) m1 m2 (i + 1)
    rcases q1 with rfl | ⟨hz, v, hv, rfl⟩ <;> rcases q2 with rfl | ⟨hy, w, hw, rfl⟩
    · exact r
    · show marks 0 j ((0, lo + d + w) :: merge a1 a2) i =
        if j < lo + d then marks 0 j a1 (i + 1) else marks 0 j ((0, lo + d + w) :: a2) i
      rw [marks, marks, r]
      by_cases c : j < lo + d
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_right (fun q => by omega)]
      · rw [ite_eq_right c, ite_eq_right c]
    · show marks 0 j ((0, lo + v) :: merge a1 a2) i =
        if j < lo + d then marks 0 j ((0, lo + v) :: a1) i else marks 0 j a2 (i + 1)
      rw [marks, marks, r]
      by_cases c : j < lo + d
      · rw [ite_eq_left c, ite_eq_left c]
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right (fun q => by omega)]
    · cases z
      · exact absurd hz Bool.false_ne_true
      · cases y <;> exact absurd hy Bool.false_ne_true

end Words.Cover
