-- Alike lists of slots, read by members
-- =====================================
-- Two lists of slots with the same shapes pair up their coordinates. For a
-- segment g the pairs of entries are the two sentinels and the paired slot
-- values in g. The lists are alike exactly when every such list of pairs is
-- tame: differences agree up to the gap, residues agree. Tameness speaks of
-- members, not of indices, so it passes to any choice of slots.
import Stream

namespace Words.Drop

variable {k : Nat} {r C D P Q : Nat} {n m : Nat → Nat}

def Tame (C P : Nat) (l : List (Int × Int)) : Prop :=
  (∀ p ∈ l, ∀ q ∈ l, gapped C (p.1 - q.1) (p.2 - q.2)) ∧
  (∀ p ∈ l, p.1 % (P : Int) = p.2 % (P : Int))

def pairs (ss tt : List (Slot k)) : List ((Nat × Nat) × (Nat × Nat)) :=
  (ss.zip tt).flatMap (fun st => st.1.coords.zip st.2.coords)

def pick (g : Nat) (c : (Nat × Nat) × (Nat × Nat)) : Option (Int × Int) :=
  if c.1.1 = g then some ((c.1.2 : Int), (c.2.2 : Int)) else none

def duo (n m : Nat → Nat) (g : Nat) (ss tt : List (Slot k)) : List (Int × Int) :=
  (-1, -1) :: ((n g : Int), (m g : Int)) :: (pairs ss tt).filterMap (pick g)

-- Gaps
-- ----

theorem gapped_neg {u v : Int} (h : gapped C u v) : gapped C (-u) (-v) :=
  h.elim (fun e => .inl (congrArg _ e)) (fun h => h.elim
    (fun a => .inr (.inr ⟨Int.neg_lt_neg a.1, Int.neg_lt_neg a.2⟩))
    (fun a => .inr (.inl ⟨by omega, by omega⟩)))

theorem gapped_mono {u v : Int} (le : C ≤ D) (h : gapped D u v) : gapped C u v :=
  h.elim .inl (fun h => h.elim
    (fun a => .inr (.inl ⟨by omega, by omega⟩))
    (fun a => .inr (.inr ⟨by omega, by omega⟩)))

-- Tame lists
-- ----------

theorem Tame.mono {l : List (Int × Int)} (le : C ≤ D) (dvd : P ∣ Q)
    (h : Tame D Q l) : Tame C P l := by
  refine ⟨fun p hp q hq => gapped_mono le (h.1 p hp q hq), fun p hp => ?_⟩
  have d : (P : Int) ∣ (Q : Int) := Int.natCast_dvd_natCast.mpr dvd
  rw [← Int.emod_emod_of_dvd p.1 d, h.2 p hp, Int.emod_emod_of_dvd p.2 d]

theorem Tame.subset {l l' : List (Int × Int)} (sub : ∀ p ∈ l', p ∈ l)
    (h : Tame C P l) : Tame C P l' :=
  ⟨fun p hp q hq => h.1 p (sub p hp) q (sub q hq), fun p hp => h.2 p (sub p hp)⟩

theorem tame_diag {l : List (Int × Int)} (same : ∀ p ∈ l, p.2 = p.1) : Tame C P l :=
  ⟨fun p hp q hq => .inl (by rw [same p hp, same q hq]),
    fun p hp => by rw [same p hp]⟩

theorem tame_snoc {l : List (Int × Int)} {p : Int × Int} (h : Tame C P l)
    (new : ∀ q ∈ l, gapped C (q.1 - p.1) (q.2 - p.2))
    (res : p.1 % (P : Int) = p.2 % (P : Int)) : Tame C P (l ++ [p]) := by
  constructor
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.1 a ha b hb
      · rw [List.mem_singleton.mp hb]; exact new a ha
    · rw [List.mem_singleton.mp ha]
      rcases List.mem_append.mp hb with hb | hb
      · have := gapped_neg (new b hb)
        rwa [Int.neg_sub, Int.neg_sub] at this
      · rw [List.mem_singleton.mp hb, Int.sub_self, Int.sub_self]; exact .inl rfl
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.2 a ha
    · rw [List.mem_singleton.mp ha]; exact res

theorem tame_shift {l : List (Int × Int)} {δ : Int} (dvd : (P : Int) ∣ δ)
    (lo : -(D : Int) ≤ δ) (hi : δ ≤ D)
    (kind : ∀ p ∈ l, p.2 = p.1 ∨ p.2 = p.1 + δ)
    (far : ∀ p ∈ l, ∀ q ∈ l, p.2 = p.1 + δ → q.2 = q.1 →
      ((C + D : Nat) : Int) < p.1 - q.1 ∨ p.1 - q.1 < -((C + D : Nat) : Int)) :
    Tame C P l := by
  constructor
  · intro p hp q hq
    rcases kind p hp with a | a <;> rcases kind q hq with b | b
    · exact .inl (by rw [a, b])
    · rcases far q hq p hp b a with f | f
      · exact .inr (.inr ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases far p hp q hq a b with f | f
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inl (by omega)
  · intro p hp
    rcases kind p hp with a | a
    · rw [a]
    · obtain ⟨c, e⟩ := dvd
      rw [a, e, Int.add_mul_emod_self_left]

-- Pairs of coordinates
-- --------------------

theorem mem_pairs {ss tt : List (Slot k)} {c : (Nat × Nat) × (Nat × Nat)} :
    c ∈ pairs ss tt ↔ ∃ st ∈ ss.zip tt, c ∈ st.1.coords.zip st.2.coords :=
  List.mem_flatMap

theorem pairs_append {ss tt ss' tt' : List (Slot k)} (len : ss.length = tt.length) :
    pairs (ss ++ ss') (tt ++ tt') = pairs ss tt ++ pairs ss' tt' := by
  rw [pairs, List.zip_append len, List.flatMap_append]; rfl

theorem pairs_one (s t : Slot k) : pairs [s] [t] = s.coords.zip t.coords :=
  List.append_nil _

theorem mem_duo {g : Nat} {ss tt : List (Slot k)} {p : Int × Int} :
    p ∈ duo n m g ss tt ↔ p = (-1, -1) ∨ p = ((n g : Int), (m g : Int)) ∨
      ∃ c ∈ pairs ss tt, c.1.1 = g ∧ p = ((c.1.2 : Int), (c.2.2 : Int)) := by
  rw [duo, List.mem_cons, List.mem_cons, List.mem_filterMap]
  refine or_congr_right (or_congr_right (exists_congr fun c => and_congr_right fun _ => ?_))
  unfold pick
  by_cases e : c.1.1 = g
  · rw [ite_eq_left e]; exact ⟨fun h => ⟨e, (Option.some.inj h).symm⟩, fun h => congrArg _ h.2.symm⟩
  · rw [ite_eq_right e]; exact ⟨fun h => (nomatch h), fun h => (e h.1).elim⟩

theorem pick_coords (g : Nat) : ∀ (cs ds : List (Nat × Nat)),
    cs.map Prod.fst = ds.map Prod.fst →
    ((cs.zip ds).filterMap (pick g)).map Prod.fst = cs.filterMap (chosen g) ∧
    ((cs.zip ds).filterMap (pick g)).map Prod.snd = ds.filterMap (chosen g)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | c :: cs, d :: ds, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨a, b⟩ := pick_coords g cs ds h.2
    rw [List.zip_cons_cons]
    by_cases e : c.1 = g
    · have pc : pick g (c, d) = some ((c.2 : Int), (d.2 : Int)) := ite_eq_left e
      have cc : chosen g c = some (c.2 : Int) := ite_eq_left e
      have cd : chosen g d = some (d.2 : Int) := ite_eq_left (h.1 ▸ e)
      rw [List.filterMap_cons_some pc, List.filterMap_cons_some cc,
        List.filterMap_cons_some cd, List.map_cons, List.map_cons, a, b]
      exact ⟨rfl, rfl⟩
    · have pc : pick g (c, d) = none := ite_eq_right e
      have cc : chosen g c = none := ite_eq_right e
      have cd : chosen g d = none := ite_eq_right (h.1 ▸ e)
      rw [List.filterMap_cons_none pc, List.filterMap_cons_none cc,
        List.filterMap_cons_none cd]
      exact ⟨a, b⟩

theorem pick_slots (g : Nat) : ∀ (ss tt : List (Slot k)),
    ss.map shape = tt.map shape →
    ((pairs ss tt).filterMap (pick g)).map Prod.fst =
      (ss.flatMap (·.coords)).filterMap (chosen g) ∧
    ((pairs ss tt).filterMap (pick g)).map Prod.snd =
      (tt.flatMap (·.coords)).filterMap (chosen g)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | s :: ss, t :: tt, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨a, b⟩ := pick_slots g ss tt h.2
    obtain ⟨c, d⟩ := pick_coords g s.coords t.coords (Prod.mk.inj h.1).2
    have e : pairs (s :: ss) (t :: tt) = s.coords.zip t.coords ++ pairs ss tt := rfl
    rw [e, List.filterMap_append, List.map_append, List.map_append, List.flatMap_cons,
      List.flatMap_cons, List.filterMap_append, List.filterMap_append, a, b, c, d]
    exact ⟨rfl, rfl⟩

theorem zip_entries {g : Nat} {ss tt : List (Slot k)} (h : ss.map shape = tt.map shape) :
    (entries n g ss).zip (entries m g tt) = duo n m g ss tt := by
  obtain ⟨a, b⟩ := pick_slots g ss tt h
  rw [entries, entries, List.zip_cons_cons, List.zip_cons_cons, ← List.zip_of_prod a b]
  rfl

theorem duo_left {g : Nat} {ss tt : List (Slot k)} (h : ss.map shape = tt.map shape) :
    ∀ q ∈ duo n n g ss ss, q.2 = q.1 ∧ ∃ p ∈ duo n m g ss tt, p.1 = q.1 := by
  intro q hq
  obtain ⟨a, _⟩ := pick_slots g ss tt h
  rw [← zip_entries rfl] at hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have x := List.getElem?_zip_eq_some.mp hi
  refine ⟨Option.some.inj (x.2.symm.trans x.1), ?_⟩
  have e : entries n g ss = (duo n m g ss tt).map Prod.fst := by
    rw [entries, duo, List.map_cons, List.map_cons, a]
  have := List.mem_of_getElem? x.1
  rw [e] at this
  obtain ⟨p, hp, e⟩ := List.mem_map.mp this
  exact ⟨p, hp, e⟩

theorem duo_right {g : Nat} {ss tt : List (Slot k)} (h : ss.map shape = tt.map shape) :
    ∀ q ∈ duo m m g tt tt, q.2 = q.1 ∧ ∃ p ∈ duo n m g ss tt, p.2 = q.1 := by
  intro q hq
  obtain ⟨_, b⟩ := pick_slots g ss tt h
  rw [← zip_entries rfl] at hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have x := List.getElem?_zip_eq_some.mp hi
  refine ⟨Option.some.inj (x.2.symm.trans x.1), ?_⟩
  have e : entries m g tt = (duo n m g ss tt).map Prod.snd := by
    rw [entries, duo, List.map_cons, List.map_cons, b]
  have := List.mem_of_getElem? x.1
  rw [e] at this
  obtain ⟨p, hp, e⟩ := List.mem_map.mp this
  exact ⟨p, hp, e⟩

-- Alike, by members
-- -----------------

theorem tame_zip (e e' : List Int) : Tame C P (e.zip e') ↔
    (∀ (i j : Nat) (a b c d : Int), e[i]? = some a → e[j]? = some b →
      e'[i]? = some c → e'[j]? = some d → gapped C (a - b) (c - d)) ∧
    (∀ (i : Nat) (a c : Int), e[i]? = some a → e'[i]? = some c →
      a % (P : Int) = c % (P : Int)) := by
  have get (i : Nat) (a c : Int) (x : e[i]? = some a) (y : e'[i]? = some c) :
      (a, c) ∈ e.zip e' :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨x, y⟩)
  constructor
  · intro h
    exact ⟨fun i j a b c d x y z w => h.1 _ (get i a c x z) _ (get j b d y w),
      fun i a c x y => h.2 _ (get i a c x y)⟩
  · intro h
    constructor
    · intro p hp q hq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      have x := List.getElem?_zip_eq_some.mp hi
      have y := List.getElem?_zip_eq_some.mp hj
      exact h.1 i j _ _ _ _ x.1 y.1 x.2 y.2
    · intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      have x := List.getElem?_zip_eq_some.mp hi
      exact h.2 i _ _ x.1 x.2

theorem alike_iff {ss tt : List (Slot k)} : Alike r C P n m ss tt ↔
    ss.map shape = tt.map shape ∧ ∀ g, g < r → Tame C P (duo n m g ss tt) := by
  constructor
  · intro h
    refine ⟨h.shape, fun g hg => ?_⟩
    rw [← zip_entries h.shape]
    exact (tame_zip _ _).mpr ⟨h.near g hg, h.residue g hg⟩
  · intro h
    have t (g : Nat) (hg : g < r) := (tame_zip (C := C) (P := P) _ _).mp
      (zip_entries (n := n) (m := m) (g := g) h.1 ▸ h.2 g hg)
    exact ⟨h.1, fun g hg => (t g hg).1, fun g hg => (t g hg).2⟩

theorem alike_mono {ss tt : List (Slot k)} (le : C ≤ D) (dvd : P ∣ Q)
    (h : Alike r D Q n m ss tt) : Alike r C P n m ss tt :=
  have a := alike_iff.mp h
  alike_iff.mpr ⟨a.1, fun g hg => (a.2 g hg).mono le dvd⟩

theorem alike_same (ss : List (Slot k)) (same : ∀ g, g < r → n g = m g) :
    Alike r C P n m ss ss := by
  refine alike_iff.mpr ⟨rfl, fun g hg => tame_diag fun p hp => ?_⟩
  rcases mem_duo.mp hp with e | e | ⟨c, hc, _, e⟩
  · rw [e]
  · rw [e, same g hg]
  · obtain ⟨st, hst, hc⟩ := mem_pairs.mp hc
    have x : st.1 = st.2 := by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hst
      have y := List.getElem?_zip_eq_some.mp hi
      exact Option.some.inj (y.1.symm.trans y.2)
    rw [x] at hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have y := List.getElem?_zip_eq_some.mp hi
    rw [e, Option.some.inj (y.1.symm.trans y.2)]

theorem zip_of_map {α β : Type} {f : α → β} : ∀ (l l' : List α),
    l.map f = l'.map f → ∀ st ∈ l.zip l', f st.1 = f st.2
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | a :: l, b :: l', e, st, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at e
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact e.1
    · exact zip_of_map l l' e.2 st h

theorem map_of_zip {α β : Type} {f : α → β} : ∀ (l l' : List α),
    l.length = l'.length → (∀ st ∈ l.zip l', f st.1 = f st.2) → l.map f = l'.map f
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, b :: l', h, e => by
    rw [List.map_cons, List.map_cons, e (a, b) (List.mem_cons_self ..),
      map_of_zip l l' (Nat.succ.inj h) fun st hst => e st (List.mem_cons_of_mem _ hst)]

theorem alike_pick {ss tt ss' tt' : List (Slot k)} (h : Alike r C P n m ss tt)
    (len : ss'.length = tt'.length) (sub : ∀ st ∈ ss'.zip tt', st ∈ ss.zip tt) :
    Alike r C P n m ss' tt' := by
  have a := alike_iff.mp h
  refine alike_iff.mpr ⟨map_of_zip _ _ len fun st hst =>
    zip_of_map _ _ a.1 st (sub st hst), fun g hg => (a.2 g hg).subset fun p hp => ?_⟩
  rcases mem_duo.mp hp with e | e | ⟨c, hc, x, e⟩
  · exact mem_duo.mpr (.inl e)
  · exact mem_duo.mpr (.inr (.inl e))
  · obtain ⟨st, hst, hc⟩ := mem_pairs.mp hc
    exact mem_duo.mpr (.inr (.inr ⟨c, mem_pairs.mpr ⟨st, sub st hst, hc⟩, x, e⟩))

end Words.Drop
