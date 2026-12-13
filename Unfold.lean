-- An interpretation on a template is a stream
-- ===========================================
-- On the members of a template a coordinate is a literal site, kept in the
-- tag, or an offset in a further copy of a loop: the offset goes to the tag
-- and the copy number stays as the slot value. Gaps of unmarked copies act
-- by the identity when empty and by one idempotent otherwise, so gap 1 and
-- period 1 decide every test. The view at n ranks the code of every live
-- slot of the interpretation on the blocks of the member at n; two alike
-- lists of codes come from slots that the reader cannot tell apart.
import Template
import Stream
import Segment
import Remap
import Real
import Encode

namespace Words

def stock (d t W : Nat) : Nat := t * (2*W+1)^d + W

namespace Unfold

variable {A B : Type} {d k : Nat}

open Classical in
noncomputable def rank (T : Interpretation A B d) (t : Nat) (τ : Template A)
    (le : d ≤ k) (n : Nat → Nat) (s : Slot k) : Option Nat :=
  if h : ∃ r, (T.view ((plan τ n).map Prod.snd)).live r ∧
      encode t (menu τ) (plan τ n) le r = s
  then (T.view ((plan τ n).map Prod.snd)).rank (Classical.choose h) else none

theorem live_of_rank {e j : Nat} (v : View B e) (s : Slot e)
    (rank : v.rank s = some j) : v.live s :=
  fun dead => nomatch dead.symm.trans rank

theorem live_real (T : Interpretation A B d) (τ : Template A) (n : Nat → Nat)
    (r : Slot d) (live : (T.view ((plan τ n).map Prod.snd)).live r) :
    ∀ c ∈ r.coords,
      c.1 < (plan τ n).length ∧ kind (plan τ n) c ∈ grid (plan τ n) := by
  intro c mem
  obtain ⟨u, here, lt⟩ := real T _ r live c mem
  exact kind_grid here lt

theorem rank_iff (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (le : d ≤ k) (n : Nat → Nat) (s : Slot k) (j : Nat) :
    rank T t τ le n s = some j ↔
      ∃ r, (T.view ((plan τ n).map Prod.snd)).rank r = some j ∧
        encode t (menu τ) (plan τ n) le r = s := by
  unfold rank
  constructor
  · intro h
    split at h
    · next ex => exact ⟨_, h, (Classical.choose_spec ex).2⟩
    · nomatch h
  · rintro ⟨r, hr, rfl⟩
    have live := live_of_rank _ r hr
    have ex : ∃ p, (T.view ((plan τ n).map Prod.snd)).live p ∧
        encode t (menu τ) (plan τ n) le p = encode t (menu τ) (plan τ n) le r :=
      ⟨r, live, rfl⟩
    have pick := Classical.choose_spec ex
    rw [dite_eq_left ex, encode_inj le (plan_nodup τ n) (fun c mem => menu_mem mem)
      (live_real T τ n _ pick.1) (live_real T τ n r live) (tT _ _ pick.1)
      (tT _ r live) pick.2]
    exact hr

noncomputable def view (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (le : d ≤ k) (n : Nat → Nat) : View B k where
  word := (T.view ((plan τ n).map Prod.snd)).word
  rank := rank T t τ le n
  valid s j h := by
    obtain ⟨r, hr, _⟩ := (rank_iff T t tT τ le n s j).mp h
    exact (T.view _).valid r j hr
  exact_pos j hj := by
    obtain ⟨r, hr, only⟩ := (T.view ((plan τ n).map Prod.snd)).exact_pos j hj
    refine ⟨encode t (menu τ) (plan τ n) le r,
      (rank_iff T t tT τ le n _ j).mpr ⟨r, hr, rfl⟩, fun s hs => ?_⟩
    obtain ⟨p, hp, rfl⟩ := (rank_iff T t tT τ le n s j).mp hs
    rw [only p hp]

theorem view_live (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (le : d ≤ k) (n : Nat → Nat) (s : Slot k)
    (live : (view T t tT τ le n).live s) :
    ∃ r, (T.view ((plan τ n).map Prod.snd)).live r ∧
      encode t (menu τ) (plan τ n) le r = s ∧
      (T.view ((plan τ n).map Prod.snd)).pos r = (view T t tT τ le n).pos s := by
  cases h : rank T t τ le n s with
  | none => exact absurd h live
  | some j =>
    obtain ⟨r, hr, enc⟩ := (rank_iff T t tT τ le n s j).mp h
    refine ⟨r, live_of_rank _ r hr, enc, ?_⟩
    show (Option.getD _ 0) = (rank T t τ le n s).getD 0
    rw [hr, h]

theorem view_rank (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (le : d ≤ k) (n : Nat → Nat) (r : Slot d)
    (live : (T.view ((plan τ n).map Prod.snd)).live r) :
    (view T t tT τ le n).live (encode t (menu τ) (plan τ n) le r) ∧
      (view T t tT τ le n).pos (encode t (menu τ) (plan τ n) le r) =
        (T.view ((plan τ n).map Prod.snd)).pos r := by
  have h := (rank_iff T t tT τ le n _ _).mpr ⟨r, rank_pos _ r live, rfl⟩
  refine ⟨live_of_rank (view T t tT τ le n) _ h, ?_⟩
  show (rank T t τ le n _).getD 0 = _
  rw [h]
  rfl

theorem label_dead (v : View B k) (s : Slot k) (dead : ¬v.live s) :
    v.label s = none := by
  unfold View.label View.pos
  rw [Classical.not_not.mp dead]
  rfl

theorem live_of_pos {e : Nat} (v : View B e) (s : Slot e) (pos : 0 < v.pos s) :
    v.live s := by
  intro dead
  unfold View.pos at pos
  rw [dead] at pos
  exact Nat.lt_irrefl 0 pos

theorem scan_shift (R : DFA A B) (τ : Template A) (loops : τ.Loops R)
    (n m : Nat → Nat) (φ : Nat → Nat → Nat) (cs : List (Nat × Nat))
    (real : ∀ c ∈ cs,
      c.1 < (plan τ n).length ∧ kind (plan τ n) c ∈ grid (plan τ n))
    (fair : ∀ g, g < τ.tail.length → Fair (n g) (m g) (φ g)
      (fun x => (g, x) ∈ (cs.map (kind (plan τ n))).filterMap value)) :
    (∀ c ∈ cs, (lift φ (kind (plan τ n) c)).1 ∈ (plan τ m).map Prod.fst) ∧
      ∀ q, q < R.count → R.scan cs ((plan τ n).map Prod.snd) 0 q =
        R.scan (shift φ (plan τ n) (plan τ m) cs) ((plan τ m).map Prod.snd) 0 q := by
  have legal (e x : Nat)
      (mem : Kind.rep e x ∈ (cs.map (kind (plan τ n))).map Prod.fst) :
      e < τ.tail.length ∧ x < n e := by
    obtain ⟨u, hu⟩ := kind_mem real mem
    exact plan_rep hu
  have fit : ∀ c ∈ cs,
      (lift φ (kind (plan τ n) c)).1 ∈ (plan τ m).map Prod.fst := by
    intro c hc
    obtain ⟨u, hu, _⟩ := mem_grid.mp (real c hc).2
    refine List.mem_map.mpr ⟨_, plan_move φ hu (fun e x eq => ?_), rfl⟩
    have mem : Kind.rep e x ∈ (cs.map (kind (plan τ n))).map Prod.fst :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, eq⟩
    have lg := legal e x mem
    exact ((fair e lg.1).edge x (mem_value.mpr mem)).2.1.mp lg.2
  refine ⟨fit, fun q hq => ?_⟩
  rw [scan_tour R _ (plan_nodup τ n) cs (fun c hc => (real c hc).1) q,
    scan_tour R _ (plan_nodup τ m) _ (shift_kind fit).1 q, (shift_kind fit).2]
  exact tour_plan R τ loops n m φ _
    (fun e he => (fair e he).mono (fun x hx => mem_value.mpr hx))
    (fun e x mem => (legal e x mem).2) q hq

theorem twin (R : DFA A B) (τ : Template A) (loops : τ.Loops R)
    (n m : Nat → Nat) (ss tt : List (Slot k))
    (alike : Alike τ.tail.length 1 1 n m ss tt) (cs : List (Nat × Nat))
    (real : ∀ c ∈ cs,
      c.1 < (plan τ n).length ∧ kind (plan τ n) c ∈ grid (plan τ n))
    (same : ss.flatMap (·.coords) = (cs.map (kind (plan τ n))).filterMap value) :
    ∃ φ : Nat → Nat → Nat,
      tt.flatMap (·.coords) = (ss.flatMap (·.coords)).map (move φ) ∧
      (∀ c ∈ cs, (lift φ (kind (plan τ n) c)).1 ∈ (plan τ m).map Prod.fst) ∧
      ∀ q, q < R.count → R.scan cs ((plan τ n).map Prod.snd) 0 q =
        R.scan (shift φ (plan τ n) (plan τ m) cs) ((plan τ m).map Prod.snd) 0 q := by
  obtain ⟨φ, moved, fair⟩ := remap alike (fun c mem => by
    rw [same] at mem
    obtain ⟨u, hu⟩ := kind_mem real (mem_value.mp mem)
    exact (plan_rep hu).1)
  exact ⟨φ, moved, scan_shift R τ loops n m φ cs real
    (fun g hg => by rw [← same]; exact fair g hg)⟩

theorem half_one (T : Interpretation A B d) (t : Nat) (τ : Template A)
    (loops : τ.Loops T.reader) (le : d ≤ k) (n m : Nat → Nat) (u : Slot k)
    (r : Slot d)
    (alike : Alike τ.tail.length 1 1 n m [encode t (menu τ) (plan τ n) le r] [u])
    (live : (T.view ((plan τ n).map Prod.snd)).live r) :
    ∃ p, encode t (menu τ) (plan τ m) le p = u ∧
      (T.view ((plan τ m).map Prod.snd)).live p ∧
      (T.view ((plan τ n).map Prod.snd)).label r =
        (T.view ((plan τ m).map Prod.snd)).label p := by
  obtain ⟨φ, moved, fit, scan⟩ := twin T.reader τ loops n m _ _ alike r.coords
    (live_real T τ n r live)
    (by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at moved
  have shape := (List.cons.inj alike.shape).1
  obtain ⟨tag, coords⟩ := encode_carry (t := t) (M := menu τ) le φ r fit
  refine ⟨carry φ (plan τ n) (plan τ m) r,
    slot_ext (tag.trans (congrArg Prod.fst shape)) (coords.trans moved.symm), ?_⟩
  have obs : T.reader.read ((plan τ n).map Prod.snd) (.one r) =
      T.reader.read ((plan τ m).map Prod.snd)
        (.one (carry φ (plan τ n) (plan τ m) r)) := by
    show T.reader.finish (T.reader.scan r.coords _ 0
        (T.reader.start [r.tag, r.coords.length])) =
      T.reader.finish (T.reader.scan (shift φ _ _ r.coords) _ 0
        (T.reader.start [r.tag, (shift φ (plan τ n) (plan τ m) r.coords).length]))
    rw [shift_length, scan _ (T.reader.ready _)]
  rw [T.marked, T.marked] at obs
  exact ⟨(Iff.of_eq (congrArg Prod.fst obs)).mp live,
    congrArg (fun a => a.2.1) obs⟩

theorem half_two (T : Interpretation A B d) (t : Nat) (τ : Template A)
    (loops : τ.Loops T.reader) (le : d ≤ k) (n m : Nat → Nat) (u v : Slot k)
    (r s : Slot d)
    (alike : Alike τ.tail.length 1 1 n m
      [encode t (menu τ) (plan τ n) le r, encode t (menu τ) (plan τ n) le s] [u, v])
    (lr : (T.view ((plan τ n).map Prod.snd)).live r)
    (ls : (T.view ((plan τ n).map Prod.snd)).live s) :
    ∃ p q, encode t (menu τ) (plan τ m) le p = u ∧
      encode t (menu τ) (plan τ m) le q = v ∧
      ((T.view ((plan τ n).map Prod.snd)).less r s ↔
        (T.view ((plan τ m).map Prod.snd)).less p q) := by
  obtain ⟨φ, moved, fit, scan⟩ := twin T.reader τ loops n m _ _ alike
    (r.coords ++ s.coords)
    (fun c mem => (List.mem_append.mp mem).elim (live_real T τ n r lr c)
      (live_real T τ n s ls c))
    (by rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.filterMap_append]; rfl)
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append] at moved
  have shr := (List.cons.inj alike.shape).1
  have shs := (List.cons.inj (List.cons.inj alike.shape).2).1
  have len : u.coords.length = ((encode t (menu τ) (plan τ n) le r).coords.map
      (move φ)).length := by
    have fst : ((encode t (menu τ) (plan τ n) le r).coords.map Prod.fst).length =
        (u.coords.map Prod.fst).length :=
      congrArg List.length (congrArg Prod.snd shr)
    rw [List.length_map, List.length_map] at fst
    rw [List.length_map, fst]
  obtain ⟨mr, ms⟩ := List.append_inj moved len
  obtain ⟨tr, cr⟩ := encode_carry (t := t) (M := menu τ) (Q := plan τ m) le φ r
    (fun c hc => fit c (List.mem_append_left _ hc))
  obtain ⟨ts, cs⟩ := encode_carry (t := t) (M := menu τ) (Q := plan τ m) le φ s
    (fun c hc => fit c (List.mem_append_right _ hc))
  refine ⟨carry φ (plan τ n) (plan τ m) r, carry φ (plan τ n) (plan τ m) s,
    slot_ext (tr.trans (congrArg Prod.fst shr)) (cr.trans mr.symm),
    slot_ext (ts.trans (congrArg Prod.fst shs)) (cs.trans ms.symm), ?_⟩
  have obs : T.reader.read ((plan τ n).map Prod.snd) (.two r s) =
      T.reader.read ((plan τ m).map Prod.snd)
        (.two (carry φ (plan τ n) (plan τ m) r) (carry φ (plan τ n) (plan τ m) s)) := by
    show T.reader.finish (T.reader.scan (r.coords ++ s.coords) _ 0
        (T.reader.start [r.tag, r.coords.length, s.tag, s.coords.length])) =
      T.reader.finish (T.reader.scan
        (shift φ _ _ r.coords ++ shift φ _ _ s.coords) _ 0
        (T.reader.start [r.tag, (shift φ (plan τ n) (plan τ m) r.coords).length,
          s.tag, (shift φ (plan τ n) (plan τ m) s.coords).length]))
    rw [shift_length, shift_length, ← shift_append, scan _ (T.reader.ready _)]
  rw [T.marked, T.marked] at obs
  exact Iff.of_eq (congrArg (fun a => a.2.2) obs)

theorem view_one (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (loops : τ.Loops T.reader) (le : d ≤ k) (n m : Nat → Nat)
    (s u : Slot k) (alike : Alike τ.tail.length 1 1 n m [s] [u])
    (live : (view T t tT τ le n).live s) :
    (view T t tT τ le m).live u ∧
      (view T t tT τ le n).label s = (view T t tT τ le m).label u := by
  obtain ⟨r, lr, rfl, pr⟩ := view_live T t tT τ le n s live
  obtain ⟨p, rfl, lp, lab⟩ := half_one T t τ loops le n m u r alike lr
  obtain ⟨lu, pu⟩ := view_rank T t tT τ le m p lp
  refine ⟨lu, ?_⟩
  show look (T.view _).word ((view T t tT τ le n).pos _) =
    look (T.view _).word ((view T t tT τ le m).pos _)
  rw [← pr, pu]
  exact lab

theorem view_two (T : Interpretation A B d) (t : Nat) (tT : T.Tagged t)
    (τ : Template A) (loops : τ.Loops T.reader) (le : d ≤ k) (n m : Nat → Nat)
    (s s' u u' : Slot k) (alike : Alike τ.tail.length 1 1 n m [s, s'] [u, u'])
    (less : (view T t tT τ le n).less s s') : (view T t tT τ le m).less u u' := by
  obtain ⟨ls', lt⟩ := less
  have ls := live_of_pos _ s (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨r, lr, rfl, pr⟩ := view_live T t tT τ le n s ls
  obtain ⟨r', lr', rfl, pr'⟩ := view_live T t tT τ le n s' ls'
  obtain ⟨p, p', rfl, rfl, iff⟩ := half_two T t τ loops le n m u u' r r' alike lr lr'
  obtain ⟨lp', ltp⟩ := iff.mp ⟨lr', by rw [pr, pr']; exact lt⟩
  have lp := live_of_pos _ p (Nat.lt_of_le_of_lt (Nat.zero_le _) ltp)
  obtain ⟨_, pu⟩ := view_rank T t tT τ le m p lp
  obtain ⟨lu', pu'⟩ := view_rank T t tT τ le m p' lp'
  exact ⟨lu', by rw [pu, pu']; exact ltp⟩

noncomputable def stream (T : Interpretation A B d) (t W : Nat)
    (tT : T.Tagged t) (τ : Template A) (small : τ.size ≤ W)
    (loops : τ.Loops T.reader) (le : d ≤ k) : Stream B k where
  view := view T t tT τ le
  width := τ.tail.length
  tags := stock d t W
  gap := 1
  period := 1
  positive := Nat.one_pos
  tagged n s live := by
    obtain ⟨r, lr, rfl, _⟩ := view_live T t tT τ le n s live
    have tag := encode_tag (k := k) le (fun c mem => menu_mem mem)
      (live_real T τ n r lr) (tT _ r lr)
    have base : (menu τ).length + 1 ≤ 2*W+1 := by
      have := menu_length τ; omega
    have := Nat.mul_le_mul_left t (Nat.pow_le_pow_left base d)
    unfold stock
    omega
  legal n s live c mem := by
    obtain ⟨r, lr, rfl, _⟩ := view_live T t tT τ le n s live
    obtain ⟨u, hu⟩ := kind_mem (live_real T τ n r lr) (mem_value.mp mem)
    exact plan_rep hu
  one n m s u alike := by
    by_cases live : (view T t tT τ le n).live s
    · obtain ⟨lu, lab⟩ := view_one T t tT τ loops le n m s u alike live
      exact ⟨⟨fun _ => lu, fun _ => live⟩, lab⟩
    · have dead : ¬(view T t tT τ le m).live u := fun lu =>
        live (view_one T t tT τ loops le m n u s (alike_symm alike) lu).1
      exact ⟨⟨fun l => absurd l live, fun l => absurd l dead⟩,
        (label_dead _ s live).trans (label_dead _ u dead).symm⟩
  two n m s s' u u' alike :=
    ⟨view_two T t tT τ loops le n m s s' u u' alike,
      view_two T t tT τ loops le m n u u' s s' (alike_symm alike)⟩

end Unfold

variable {A B : Type} {d : Nat}

theorem unfold (T : Interpretation A B d) (t W : Nat) (tT : T.Tagged t)
    (τ : Template A) (small : τ.size ≤ W) (loops : τ.Loops T.reader)
    (k : Nat) (le : d ≤ k) :
    ∃ F : Stream B k, F.tags ≤ stock d t W ∧ F.width ≤ stock d t W ∧
      F.gap = 1 ∧ F.period = 1 ∧ ∀ n, (F.view n).word = T.run (τ.word n) :=
  ⟨Unfold.stream T t W tT τ small loops le, Nat.le_refl _,
    Nat.le_trans (Nat.le_trans τ.size_count small) (Nat.le_add_left _ _),
    rfl, rfl, fun n => by
      show (T.view _).word = _
      rw [T.word, Unfold.plan_flatten]⟩

end Words
