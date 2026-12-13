-- A slot with all its freedom sits at a dead place
-- ================================================
-- Let every kept slot of a layer have at most j+1 free coordinates at reach
-- Γ, and let X keep j+1 free coordinates at a much larger reach Γ'. Nudge
-- the island of one free coordinate by the period, to the side that comes
-- before X, and take the latest such slot Y. Every kept slot between Y and
-- X has each coordinate near a sentinel or near a coordinate of X, so
-- there are boundedly many. X and Y have the same type, hence look back at
-- the same labels: the labels before X repeat with a small period.
import Loose
import Layer
import Census

namespace Words.Drop
noncomputable section
open scoped Classical

variable {L L' : Type} {k : Nat} {F : Stream L k} {A : Layer F L'}
variable {T C P Γ Γ' M Cd : Nat} {n : Nat → Nat}

def Layer.Loose (A : Layer F L') (Γ j : Nat) : Prop :=
  ∀ n s, A.live n s → free Γ n s ≤ j

def cand (r : Nat) (n : Nat → Nat) (s : Slot k) (a E : Nat) : List (Nat × Nat) :=
  (List.range r).flatMap
    (fun g => (List.range a).flatMap (fun v => [(g, v), (g, n g - 1 - v)])) ++
  s.coords.flatMap (fun c => (List.range (2 * E + 1)).map (fun v => (c.1, c.2 + v - E)))

def enum (T : Nat) (cs : List (Nat × Nat)) : List (Slot k) :=
  (List.range T).flatMap (fun tag => (tuples cs k).map (mk tag))

def Wide (Γ Γ' M : Nat) (n : Nat → Nat) (X : Slot k) : Prop :=
  ∀ i ∈ frees Γ n X, ∀ g x, X.coords[i]? = some (g, x) →
    Isle n X g x (k * Γ) M ∧ Γ' < x + 1 ∧ x + Γ' < n g ∧
    ∀ j y, j < i → X.coords[j]? = some (g, y) → ¬(x ≤ y + Γ' ∧ y ≤ x + Γ')

def Step (A : Layer F L') (P Γ : Nat) (n : Nat → Nat) (X Y : Slot k) : Prop :=
  ∃ i ∈ frees Γ n X, ∃ g x, ∃ δ : Int, X.coords[i]? = some (g, x) ∧ δ ≠ 0 ∧
    (P : Int) ∣ δ ∧ -(P : Int) ≤ δ ∧ δ ≤ P ∧ Y = nudge X g x (k * Γ) δ ∧
    A.live n Y ∧ (F.view n).less X Y

-- A bounded pool of slots
-- -----------------------

theorem cand_length (r : Nat) (n : Nat → Nat) (s : Slot k) (a E : Nat) :
    (cand r n s a E).length ≤ 2 * (r * a) + k * (2 * E + 1) := by
  have x := flat_length (List.range r)
    (fun g => (List.range a).flatMap (fun v => [(g, v), (g, n g - 1 - v)])) (a * 2)
    (fun g _ => by
      have := flat_length (List.range a) (fun v => [(g, v), (g, n g - 1 - v)]) 2
        (fun _ _ => Nat.le_refl 2)
      rwa [List.length_range] at this)
  have y := flat_length s.coords
    (fun c => (List.range (2 * E + 1)).map (fun v => (c.1, c.2 + v - E))) (2 * E + 1)
    (fun c _ => by rw [List.length_map, List.length_range]; exact Nat.le_refl _)
  have z : s.coords.length * (2 * E + 1) ≤ k * (2 * E + 1) := Nat.mul_le_mul_right _ s.arity
  have w : r * (a * 2) = 2 * (r * a) := by rw [← Nat.mul_assoc, Nat.mul_comm]
  rw [List.length_range] at x
  unfold cand
  rw [List.length_append]
  omega

theorem cand_left {r : Nat} {s : Slot k} {a E g v : Nat} (hg : g < r) (hv : v < a) :
    (g, v) ∈ cand r n s a E :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_cons_self ..⟩⟩)

theorem cand_right {r : Nat} {s : Slot k} {a E g v : Nat} (hg : g < r) (lt : v < n g)
    (h : n g ≤ v + a) : (g, v) ∈ cand r n s a E := by
  have e : n g - 1 - (n g - 1 - v) = v := by omega
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨n g - 1 - v, List.mem_range.mpr (by omega), ?_⟩⟩)
  rw [e]
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem cand_near {r : Nat} {s : Slot k} {a E : Nat} {c : Nat × Nat} (hc : c ∈ s.coords)
    (v : Nat) (h1 : v ≤ c.2 + E) (h2 : c.2 ≤ v + E) : (c.1, v) ∈ cand r n s a E := by
  have e : c.2 + (v + E - c.2) - E = v := by omega
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc,
    List.mem_map.mpr ⟨v + E - c.2, List.mem_range.mpr (by omega), ?_⟩⟩)
  rw [e]

theorem mem_enum {cs : List (Nat × Nat)} (z : Slot k) (ht : z.tag < T)
    (all : ∀ c ∈ z.coords, c ∈ cs) : z ∈ enum T cs :=
  List.mem_flatMap.mpr ⟨z.tag, List.mem_range.mpr ht,
    List.mem_map.mpr ⟨z.coords, mem_tuples cs k z.coords all z.arity, mk_self z⟩⟩

theorem enum_length (T : Nat) (cs : List (Nat × Nat)) :
    (enum T cs : List (Slot k)).length ≤ T * (cs.length + 1) ^ k := by
  have := flat_length (List.range T) (fun tag => (tuples cs k).map (mk (k := k) tag))
    ((cs.length + 1) ^ k) (fun _ _ => by rw [List.length_map]; exact tuples_length cs k)
  rwa [List.length_range] at this

-- Few slots between two slots
-- ---------------------------

theorem Layer.crowd {X Y : Slot k} (liveY : A.live n Y) (before : (F.view n).less X Y)
    (pool : List (Slot k)) (hY : Y ∈ pool)
    (all : ∀ z, A.live n z → (F.view n).pos Y < (F.view n).pos z →
      (F.view n).pos z < (F.view n).pos X → z ∈ pool) :
    A.idx n Y < A.idx n X ∧ A.idx n X ≤ A.idx n Y + pool.length := by
  obtain ⟨e, _⟩ := spot_pos _ (A.sub n Y liveY)
  have on : A.on n ((F.view n).pos Y) = true := (A.on_iff n _).mpr (e.symm ▸ liveY)
  have split := countP_split (A.on n) ((F.view n).pos Y) ((F.view n).pos X) before.2
  rw [ite_eq_left on, List.countP_eq_length_filter
    (p := fun i => A.on n i && decide ((F.view n).pos Y < i))] at split
  have small (i : Nat) (hi : i ∈ (List.range ((F.view n).pos X)).filter
      (fun i => A.on n i && decide ((F.view n).pos Y < i))) :
      i ≤ (F.view n).word.length ∧ A.live n (spot (F.view n) i) ∧
        (F.view n).pos Y < i ∧ i < (F.view n).pos X := by
    obtain ⟨a, b⟩ := List.mem_filter.mp hi
    rw [Bool.and_eq_true, decide_eq_true_eq, A.on_iff] at b
    have lt := List.mem_range.mp a
    have := (F.view n).pos_le X
    exact ⟨by omega, b.1, b.2, lt⟩
  have nd : (Y :: ((List.range ((F.view n).pos X)).filter
      (fun i => A.on n i && decide ((F.view n).pos Y < i))).map (spot (F.view n))).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, hi, x⟩ := List.mem_map.mp h
      have s := small i hi
      have := congrArg (F.view n).pos x
      rw [pos_spot _ s.1] at this
      omega
    · refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb lt x => ?_)
        (List.Pairwise.filter _ List.pairwise_lt_range)
      have := congrArg (F.view n).pos x
      rw [pos_spot _ (small a ha).1, pos_spot _ (small b hb).1] at this
      omega
  have sub : ∀ z ∈ Y :: ((List.range ((F.view n).pos X)).filter
      (fun i => A.on n i && decide ((F.view n).pos Y < i))).map (spot (F.view n)),
      z ∈ pool := by
    intro z hz
    rcases List.mem_cons.mp hz with x | hz
    · rw [x]; exact hY
    · obtain ⟨i, hi, x⟩ := List.mem_map.mp hz
      have s := small i hi
      rw [← x]
      exact all _ s.2.1 (by rw [pos_spot _ s.1]; exact s.2.2.1)
        (by rw [pos_spot _ s.1]; exact s.2.2.2)
  have := nd.length_le_of_subset sub
  rw [List.length_cons, List.length_map] at this
  unfold Layer.idx
  omega

-- Nudges of a wide slot
-- ---------------------

theorem wide_of_same {X : Slot k} (hΓ : 2 * (k * Γ) + M ≤ Γ')
    (same : ∀ i, i < X.coords.length → ¬Bound Γ n X i → ¬Bound Γ' n X i) :
    Wide Γ Γ' M n X := by
  intro i hi g x e
  obtain ⟨lt, fi⟩ := mem_frees.mp hi
  exact ⟨isle_of_free hΓ same e fi, free_at e (same i lt fi)⟩

theorem nudge_ne {X : Slot k} {i g x ρ : Nat} {δ : Int} (is : Isle n X g x ρ M)
    (e : X.coords[i]? = some (g, x)) (ne : δ ≠ 0) (lo : -(M : Int) ≤ δ) :
    nudge X g x ρ δ ≠ X := by
  intro h
  have a : (nudge X g x ρ δ).coords[i]? = some (hop g x ρ δ (g, x)) := by
    show (X.coords.map _)[i]? = _
    rw [List.getElem?_map, e]; rfl
  rw [h, e] at a
  have b := congrArg Prod.snd (Option.some.inj a)
  rcases hop_cases (δ := δ) is lo (g, x) with c | c
  · have := c.2.2
    rw [← b] at this
    omega
  · exact c.1 ⟨rfl, Nat.le_add_right x ρ, Nat.le_add_right x ρ⟩

theorem bk_shift {α : Type} (v : List α) (i b j : Nat) (h : b ≤ i) :
    bk v i (j + b) = bk v (i - b) j := by
  unfold bk
  by_cases a : j + b ≤ i
  · rw [ite_eq_left a, ite_eq_left (by omega), show i - (j + b) = i - b - j by omega]
  · rw [ite_eq_right a, ite_eq_right (by omega)]

theorem Layer.side (fr : Frame F T C P) (typed : A.Typed C P) (hCd : C ≤ Cd)
    {X : Slot k} (w : Wide Γ Γ' (Cd + 2 * P) n X) (live : A.live n X) {i g x : Nat}
    (hi : i ∈ frees Γ n X) (e : X.coords[i]? = some (g, x)) :
    ∃ δ : Int, δ ≠ 0 ∧ (P : Int) ∣ δ ∧ -(P : Int) ≤ δ ∧ δ ≤ P ∧
      A.live n (nudge X g x (k * Γ) δ) ∧ (F.view n).less X (nudge X g x (k * Γ) δ) ∧
      Alike F.width Cd P n n [X] [nudge X g x (k * Γ) δ] := by
  have pos := fr.pos
  obtain ⟨is, _⟩ := w i hi g x e
  have one (δ : Int) (ne : δ ≠ 0) (dv : (P : Int) ∣ δ) (lo : -(P : Int) ≤ δ) (up : δ ≤ P) :
      Alike F.width Cd P n n [X] [nudge X g x (k * Γ) δ] :=
    isle_one is (by omega) ne dv lo up
  have kept (δ : Int) (a : Alike F.width Cd P n n [X] [nudge X g x (k * Γ) δ]) :
      A.live n (nudge X g x (k * Γ) δ) :=
    (typed n n X _ (alike_mono hCd (Nat.dvd_refl P) a)).1.mp live
  have ap := one P (by omega) (Int.dvd_refl _) (by omega) (Int.le_refl _)
  have am := one (-(P : Int)) (by omega) (Int.dvd_neg.mpr (Int.dvd_refl _)) (Int.le_refl _)
    (by omega)
  by_cases hp : (F.view n).less X (nudge X g x (k * Γ) P)
  · exact ⟨P, by omega, Int.dvd_refl _, by omega, Int.le_refl _, kept _ ap, hp, ap⟩
  · have two := fr.less (isle_two (r := F.width) (C := C) is (by omega) pos)
    have lm := kept _ am
    have ne := nudge_ne (δ := -(P : Int)) is e (by omega) (by omega)
    have a : ¬(F.view n).pos X < (F.view n).pos (nudge X g x (k * Γ) (-(P : Int))) :=
      fun h => hp (two.mp ⟨A.sub n X live, h⟩)
    have b : (F.view n).pos (nudge X g x (k * Γ) (-(P : Int))) ≠ (F.view n).pos X :=
      fun h => ne (pos_inj _ (A.sub n _ lm) (A.sub n X live) h)
    exact ⟨-(P : Int), by omega, Int.dvd_neg.mpr (Int.dvd_refl _), Int.le_refl _, by omega,
      lm, ⟨A.sub n _ lm, by omega⟩, am⟩

-- The slots between the latest nudge and X
-- ----------------------------------------

theorem Layer.near (fr : Frame F T C P) (hCd : C ≤ Cd) {X Y z : Slot k}
    (w : Wide Γ Γ' (Cd + 2 * P) n X) (top : ∀ Y', Step A P Γ n X Y' →
      (F.view n).pos Y' ≤ (F.view n).pos Y)
    (side : ∀ i ∈ frees Γ n X, ∀ g x, X.coords[i]? = some (g, x) → ∃ δ : Int, δ ≠ 0 ∧
      (P : Int) ∣ δ ∧ -(P : Int) ≤ δ ∧ δ ≤ P ∧ A.live n (nudge X g x (k * Γ) δ) ∧
      (F.view n).less X (nudge X g x (k * Γ) δ))
    (zb : (F.view n).live z) (after : (F.view n).pos Y < (F.view n).pos z)
    (before : (F.view n).pos z < (F.view n).pos X) {i g x : Nat} (hi : i ∈ frees Γ n X)
    (e : X.coords[i]? = some (g, x)) :
    ∃ c ∈ z.coords, c.1 = g ∧ c.2 ≤ x + (k * Γ + C + P) ∧ x ≤ c.2 + (k * Γ + C + P) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨δ, ne, dv, lo, up, lv, bf⟩ := side i hi g x e
  obtain ⟨is, _⟩ := w i hi g x e
  have far := isle_far (r := F.width) (C := C) (z := z) is (by omega) ne dv lo up
    (fun c hc cg => by
      have h := fun h => no ⟨c, hc, cg, h⟩
      rcases Nat.lt_or_ge (x + (k * Γ + C + P)) c.2 with a | a
      · exact .inr (by omega)
      · have := Nat.lt_of_not_le fun b => h ⟨a, b⟩
        exact .inl (by omega))
  have := ((fr.less far).mp ⟨zb, before⟩).2
  have := top _ ⟨i, hi, g, x, δ, e, ne, dv, lo, up, rfl, lv, bf⟩
  omega

theorem Layer.between (fr : Frame F T C P) {X z : Slot k}
    (loose : A.Loose Γ (free Γ n X)) (hCd : C ≤ Cd)
    (hΓ : 4 * (k * Γ) + 2 * Cd + 2 * P ≤ Γ') (w : Wide Γ Γ' (Cd + 2 * P) n X)
    (near : ∀ i ∈ frees Γ n X, ∀ g x, X.coords[i]? = some (g, x) → ∃ c ∈ z.coords,
      c.1 = g ∧ c.2 ≤ x + (k * Γ + C + P) ∧ x ≤ c.2 + (k * Γ + C + P))
    (lz : A.live n z) :
    z ∈ enum T (cand F.width n X (k * Γ) (3 * (k * Γ) + C + P)) := by
  have len {s : Slot k} {j : Nat} {c : Nat × Nat} (h : s.coords[j]? = some c) :
      j < s.coords.length := by
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp h
    exact h
  have zb := A.sub n z lz
  let rel (i f : Nat) : Prop := ∃ g x y, X.coords[i]? = some (g, x) ∧
    z.coords[f]? = some (g, y) ∧ y ≤ x + (2 * (k * Γ) + C + P) ∧ x ≤ y + (2 * (k * Γ) + C + P)
  have link : ∀ i ∈ frees Γ n X, ∃ f ∈ frees Γ n z, rel i f := by
    intro i hi
    obtain ⟨d, e⟩ : ∃ d : Nat × Nat, X.coords[i]? = some (d.1, d.2) :=
      ⟨_, List.getElem?_eq_getElem (mem_frees.mp hi).1⟩
    obtain ⟨_, a, b, _⟩ := w i hi _ _ e
    obtain ⟨c, hc, cg, c1, c2⟩ := near i hi _ _ e
    obtain ⟨l, el⟩ := List.mem_iff_getElem?.mp hc
    have el : z.coords[l]? = some (d.1, c.2) := by rw [el, ← cg]
    rcases anchor_k Γ n z el with h | h | ⟨f, y, ff, ef, y1, y2⟩
    · omega
    · omega
    · exact ⟨f, mem_frees.mpr ⟨len ef, ff⟩, _, _, y, e, ef, by omega, by omega⟩
  have inj : ∀ i ∈ frees Γ n X, ∀ i' ∈ frees Γ n X, ∀ f, rel i f → rel i' f → i = i' := by
    intro i hi i' hi' f ⟨g, x, y, e, ef, a1, a2⟩ ⟨g', x', y', e', ef', b1, b2⟩
    have same := Prod.mk.inj (Option.some.inj (ef.symm.trans ef'))
    rw [← same.1] at e'
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := (w i' hi' _ _ e').2.2.2 i x lt e
      omega
    · have := (w i hi _ _ e).2.2.2 i' x' lt e'
      omega
  have onto := pigeon_onto rel (frees Γ n X) (frees Γ n z) (loose n z lz)
    (List.Pairwise.filter _ List.nodup_range) link inj
  refine mem_enum z (Nat.lt_of_lt_of_le (F.tagged n z zb) fr.tags) fun c hc => ?_
  obtain ⟨l, el⟩ := List.mem_iff_getElem?.mp hc
  have fc := F.legal n z zb c hc
  rcases anchor_k Γ n z (show z.coords[l]? = some (c.1, c.2) from el) with h | h | h
  · exact cand_left fc.1 (by omega)
  · exact cand_right fc.1 fc.2 h
  · obtain ⟨f, y, ff, ef, y1, y2⟩ := h
    obtain ⟨i, _, g, x, y', e, ef', d1, d2⟩ := onto f (mem_frees.mpr ⟨len ef, ff⟩)
    have same := Prod.mk.inj (Option.some.inj (ef.symm.trans ef'))
    rw [← same.1] at e
    exact cand_near (c := (c.1, x)) (List.mem_of_getElem? e) c.2 (by omega) (by omega)

-- The verdict
-- -----------

theorem Layer.doomed (fr : Frame F T C P) (typed : A.Typed C P) {j R : Nat}
    (loose : A.Loose Γ (j+1)) (hCd : C ≤ Cd) (le : Γ ≤ Γ')
    (back : ∀ n s t, A.live n s → Alike F.width Cd P n n [s] [t] →
      ∀ i, i ≤ 3 * R → A.back n s i = A.back n t i)
    (hΓ : 4 * (k * Γ) + 2 * Cd + 2 * P ≤ Γ')
    (hR : T * (2 * (F.width * (k * Γ)) + k * (2 * (3 * (k * Γ) + C + P) + 1) + 1) ^ k ≤ R)
    {X : Slot k} (live : A.live n X) (gen : free Γ' n X = j + 1) :
    Dead R (A.word n) (A.idx n X) := by
  have fX : free Γ n X = j + 1 := by
    have := loose n X live
    have := free_mono (n := n) X le
    omega
  have w : Wide Γ Γ' (Cd + 2 * P) n X :=
    wide_of_same (by omega) (free_same le (gen.trans fX.symm))
  have side (i : Nat) (hi : i ∈ frees Γ n X) (g x : Nat) (e : X.coords[i]? = some (g, x)) :=
    A.side fr typed hCd w live hi e
  obtain ⟨i0, h0⟩ : ∃ i, i ∈ frees Γ n X :=
    List.exists_mem_of_length_pos (by show 0 < free Γ n X; omega)
  obtain ⟨d0, e0⟩ : ∃ d : Nat × Nat, X.coords[i0]? = some (d.1, d.2) :=
    ⟨_, List.getElem?_eq_getElem (mem_frees.mp h0).1⟩
  obtain ⟨δ0, n0, dv0, lo0, up0, l0, b0, _⟩ := side i0 h0 _ _ e0
  obtain ⟨Y, qY, top⟩ := exists_max_nat (Step A P Γ n X) (fun Y => (F.view n).pos Y)
    ((F.view n).pos X) (fun Y q => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, b⟩ := q
      exact b.2)
    ⟨_, i0, h0, _, _, δ0, e0, n0, dv0, lo0, up0, rfl, l0, b0⟩
  obtain ⟨i, hi, g, x, δ, e, ne, dv, lo, up, rfl, lY, bY⟩ := qY
  obtain ⟨is, _⟩ := w i hi g x e
  have inY : nudge X g x (k * Γ) δ ∈
      enum T (cand F.width n X (k * Γ) (3 * (k * Γ) + C + P)) := by
    refine mem_enum _ (Nat.lt_of_lt_of_le (F.tagged n X (A.sub n X live)) fr.tags)
      fun c hc => ?_
    obtain ⟨c0, m0, x0⟩ := List.mem_map.mp hc
    rw [← x0]
    rcases hop_cases (δ := δ) is (by omega) c0 with h | h
    · have v := h.2.2
      have := cand_near (r := F.width) (n := n) (a := k * Γ) (E := 3 * (k * Γ) + C + P) m0
        (hop g x (k * Γ) δ c0).2 (by omega) (by omega)
      rwa [← hop_fst g x (k * Γ) δ c0] at this
    · rw [h.2]
      exact cand_near m0 c0.2 (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have others : ∀ z, A.live n z →
      (F.view n).pos (nudge X g x (k * Γ) δ) < (F.view n).pos z →
      (F.view n).pos z < (F.view n).pos X →
      z ∈ enum T (cand F.width n X (k * Γ) (3 * (k * Γ) + C + P)) :=
    fun z lz after before => A.between fr (fX ▸ loose) hCd hΓ w
      (fun i hi g x e => A.near fr hCd w top
        (fun i hi g x e => by
          obtain ⟨δ, a, b, c, d, l, m, _⟩ := side i hi g x e
          exact ⟨δ, a, b, c, d, l, m⟩)
        (A.sub n z lz) after before hi e) lz
  have cr := A.crowd lY bY _ inY others
  have plen := Nat.le_trans (enum_length (k := k) T _) (Nat.le_trans (Nat.mul_le_mul_left T
    (Nat.pow_le_pow_left (Nat.succ_le_succ (cand_length F.width n X _ _)) k)) hR)
  obtain ⟨_, _, _, _, _, _, _, same⟩ := side i hi g x e
  refine ⟨A.idx n X - A.idx n (nudge X g x (k * Γ) δ), by omega, by omega, fun j hj => ?_⟩
  have := back n X _ live (isle_one is (by omega) ne dv lo up) j (by omega)
  unfold Layer.back at this
  rw [bk_shift _ _ _ _ (Nat.sub_le _ _), show A.idx n X - (A.idx n X -
    A.idx n (nudge X g x (k * Γ) δ)) = A.idx n (nudge X g x (k * Γ) δ) by omega]
  exact this

theorem Layer.prune_loose (fr : Frame F T C P) (typed : A.Typed C P) {j R : Nat}
    (loose : A.Loose Γ (j+1)) (hCd : C ≤ Cd) (le : Γ ≤ Γ')
    (back : ∀ n s t, A.live n s → Alike F.width Cd P n n [s] [t] →
      ∀ i, i ≤ 3 * R → A.back n s i = A.back n t i)
    (hΓ : 4 * (k * Γ) + 2 * Cd + 2 * P ≤ Γ')
    (hR : T * (2 * (F.width * (k * Γ)) + k * (2 * (3 * (k * Γ) + C + P) + 1) + 1) ^ k ≤ R)
    (q : Nat) : (A.prune R q).Loose Γ' j := by
  intro n s h
  have a := loose n s h.1
  have b := free_mono (n := n) s le
  apply Classical.byContradiction
  intro x
  exact h.2 (A.doomed fr typed loose hCd le back hΓ hR h.1 (by omega))

end
end Words.Drop
