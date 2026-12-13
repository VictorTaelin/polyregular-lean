-- What a slot sees of its layer
-- =============================
-- In a layer whose kept slots and labels depend only on the type, a slot
-- determines by its type at a larger gap: its index and the length of the
-- word, each through a gauge; the labels of the kept slots a bounded number
-- of places before it; hence whether its place is dead. So a pruned layer
-- again depends only on the type. With no slot fixed the same count gives
-- the first letters of the word from the type of the exponents alone.
import Bridge

namespace Words.Drop
noncomputable section
open scoped Classical

variable {L L' : Type} {k : Nat} {F : Stream L k} {T C P r : Nat} {n m : Nat → Nat}

-- Choices of slots
-- ----------------

theorem alike_third {s y z t y' z' : Slot k} (h : Alike r C P n m [s, y, z] [t, y', z']) :
    Alike r C P n m [z] [z'] :=
  alike_pick h rfl fun st hst => by
    rw [List.mem_singleton.mp hst]; exact .tail _ (.tail _ (.head _))

theorem alike_ends {s y z t y' z' : Slot k} (h : Alike r C P n m [s, y, z] [t, y', z']) :
    Alike r C P n m [s, z] [t, z'] :=
  alike_pick h rfl fun st hst => by
    rcases List.mem_cons.mp hst with e | hst
    · rw [e]; exact .head _
    · rw [List.mem_singleton.mp hst]; exact .tail _ (.tail _ (.head _))

theorem alike_swap {s y z t y' z' : Slot k} (h : Alike r C P n m [s, y, z] [t, y', z']) :
    Alike r C P n m [z, y] [z', y'] :=
  alike_pick h rfl fun st hst => by
    rcases List.mem_cons.mp hst with e | hst
    · rw [e]; exact .tail _ (.tail _ (.head _))
    · rw [List.mem_singleton.mp hst]; exact .tail _ (.head _)

theorem alike_twice {s t : Slot k} (h : Alike r C P n m [s] [t]) :
    Alike r C P n m [s, s] [t, t] :=
  alike_pick h rfl fun st hst => by
    rcases List.mem_cons.mp hst with e | hst
    · rw [e]; exact .head _
    · rw [List.mem_singleton.mp hst]; exact .head _

theorem alike_none {s t : Slot k} (h : Alike r C P n m [s] [t]) :
    Alike r C P n m ([] : List (Slot k)) [] :=
  alike_pick h rfl fun _ hst => nomatch hst

theorem alike_void (h : Alike r C P n m ([] : List (Slot k)) []) :
    Alike r C P n m [(mk 0 [] : Slot k), mk 0 []] [mk 0 [], mk 0 []] :=
  alike_bare 0 (alike_bare 0 h)

theorem void_fits (n : Nat → Nat) : ∀ c ∈ (mk 0 [] : Slot k).coords, c.2 < n c.1 := by
  rw [mk_coords (Nat.zero_le k)]
  exact fun _ h => nomatch h

theorem fits_live (F : Stream L k) {s : Slot k} (h : (F.view n).live s) :
    ∀ c ∈ s.coords, c.2 < n c.1 :=
  fun c hc => (F.legal n s h c hc).2

-- Index, length and between, through a gauge
-- ------------------------------------------

variable {A : Layer F L'}

theorem Layer.idx_typed (fr : Frame F T C P) (typed : A.Typed C P) (𝔤 : Gauge)
    {s t : Slot k}
    (h : Alike F.width (lift 𝔤 k (C, P)).1 (lift 𝔤 k (C, P)).2 n m [s] [t]) :
    𝔤.rel (A.idx n s) (A.idx m t) := by
  have base := alike_mono (lift_base 𝔤 C P k).1 (lift_base 𝔤 C P k).2 h
  by_cases live : (F.view n).live s
  · have live' := (fr.live base).mp live
    rw [A.idx_census fr.tags n s, A.idx_census fr.tags m t]
    exact census_pair 𝔤 (fun n s _ z => A.live n z ∧ (F.view n).less s z)
      (fun n m _ _ z _ _ z' a => and_congr (typed n m z z' (alike_third a)).1
        (fr.less (alike_ends a)))
      (fits_live F live) (fits_live F live) (fits_live F live') (fits_live F live')
      (alike_twice h)
  · have live' : ¬(F.view m).live t := fun x => live ((fr.live base).mpr x)
    rw [A.idx_dead live, A.idx_dead live']
    exact 𝔤.refl 0

theorem Layer.len_typed (fr : Frame F T C P) (typed : A.Typed C P) (𝔤 : Gauge)
    (h : Alike F.width (lift 𝔤 k (C, P)).1 (lift 𝔤 k (C, P)).2 n m
      ([] : List (Slot k)) []) :
    𝔤.rel (A.word n).length (A.word m).length := by
  rw [A.len_census fr.tags n, A.len_census fr.tags m]
  exact census_pair 𝔤 (fun n _ _ z => A.live n z)
    (fun n m _ _ z _ _ z' a => (typed n m z z' (alike_third a)).1)
    (void_fits n) (void_fits n) (void_fits m) (void_fits m) (alike_void h)

theorem Layer.btw_typed (fr : Frame F T C P) (typed : A.Typed C P) (𝔤 : Gauge)
    {s y t y' : Slot k}
    (hs : (F.view n).live s) (hy : (F.view n).live y)
    (ht : (F.view m).live t) (hy' : (F.view m).live y')
    (h : Alike F.width (lift 𝔤 k (C, P)).1 (lift 𝔤 k (C, P)).2 n m [s, y] [t, y']) :
    𝔤.rel (A.btw T n s y) (A.btw T m t y') :=
  census_pair 𝔤 (fun n s y z => A.live n z ∧ (F.view n).less s z ∧ (F.view n).less z y)
    (fun n m _ _ z _ _ z' a => and_congr (typed n m z z' (alike_third a)).1
      (and_congr (fr.less (alike_ends a)) (fr.less (alike_swap a))))
    (fits_live F hs) (fits_live F hy) (fits_live F ht) (fits_live F hy') h

-- Looking back
-- ------------

theorem census_pos (hT : F.tags ≤ T) (n : Nat → Nat) (q : Slot k → Prop)
    (sup : ∀ z, q z → (F.view n).live z) :
    1 ≤ census F.width T k q n ↔ ∃ z, q z := by
  rw [count_row hT n q sup]
  constructor
  · intro h
    obtain ⟨i, _, x⟩ := List.countP_pos_iff.mp h
    exact ⟨_, of_decide_eq_true x⟩
  · rintro ⟨z, x⟩
    obtain ⟨e, le⟩ := spot_pos _ (sup z x)
    exact List.countP_pos_iff.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le le),
      decide_eq_true (e.symm ▸ x)⟩

theorem Layer.back_iff (hT : F.tags ≤ T) {s : Slot k} (J j : Nat)
    (h1 : 1 ≤ j) (hJ : j ≤ J) (a : L') :
    A.back n s j = some a ↔ ∃ y, A.live n y ∧ A.label n y = a ∧
      (F.view n).less s y ∧ min (A.btw T n s y) J = j - 1 := by
  unfold Layer.back bk
  constructor
  · intro h
    by_cases le : j ≤ A.idx n s
    · rw [ite_eq_left le] at h
      obtain ⟨y, live, lab, ix⟩ := A.word_get h
      have before : (F.view n).less s y := by
        refine ⟨A.sub n y live, Nat.lt_of_not_le fun x => ?_⟩
        have := List.Sublist.countP_le (p := A.on n) (List.range_sublist.mpr x)
        unfold Layer.idx at ix le
        omega
      have := A.btw_eq hT live before
      exact ⟨y, live, lab, before, by omega⟩
    · rw [ite_eq_right le] at h; exact nomatch h
  · rintro ⟨y, live, lab, before, x⟩
    have := A.btw_eq hT live before
    rw [ite_eq_left (by omega), show A.idx n s - j = A.idx n y by omega, A.word_idx live, lab]

theorem Layer.back_typed (fr : Frame F T C P) (typed : A.Typed C P) (J : Nat)
    {s t : Slot k} (live : A.live n s)
    (h : Alike F.width (recall k J (C, P)).1
      (recall k J (C, P)).2 n m [s] [t]) :
    ∀ j, j ≤ J → A.back n s j = A.back m t j := by
  have b1 := alike_mono (lift_base (Gauge.cap 1) _ _ k).1 (lift_base (Gauge.cap 1) _ _ k).2 h
  have b0 := alike_mono (lift_base (Gauge.cap J) C P k).1 (lift_base (Gauge.cap J) C P k).2 b1
  have ty := typed n m s t b0
  have live' := ty.1.mp live
  intro j hj
  cases j with
  | zero =>
    show bk _ _ 0 = bk _ _ 0
    unfold bk
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero,
      A.word_idx live, A.word_idx live', ty.2 live]
  | succ j =>
    refine option_ext fun a => ?_
    rw [A.back_iff fr.tags J (j+1) (Nat.succ_pos j) hj a,
      A.back_iff fr.tags J (j+1) (Nat.succ_pos j) hj a,
      ← census_pos fr.tags n _ fun z x => A.sub n z x.1,
      ← census_pos fr.tags m _ fun z x => A.sub m z x.1]
    have key := census_pair (T := T) (Gauge.cap 1)
      (fun n s (_ : Slot k) y => A.live n y ∧ A.label n y = a ∧
        (F.view n).less s y ∧ min (A.btw T n s y) J = j + 1 - 1)
      (fun n m s _ y t _ y' a3 => by
        have ay := alike_mono (lift_base (Gauge.cap J) C P k).1
          (lift_base (Gauge.cap J) C P k).2 (alike_third a3)
        have ty := typed n m y y' ay
        have asy := alike_ends a3
        have hl := fr.less (alike_mono (lift_base (Gauge.cap J) C P k).1
          (lift_base (Gauge.cap J) C P k).2 asy)
        constructor
        · rintro ⟨l, e, b, c⟩
          have b' := hl.mp b
          have x : min (A.btw T n s y) J = min (A.btw T m t y') J :=
            A.btw_typed fr typed (Gauge.cap J) (less_live b).1 (less_live b).2
              (less_live b').1 (less_live b').2 asy
          exact ⟨ty.1.mp l, (ty.2 l).symm.trans e, b', x.symm.trans c⟩
        · rintro ⟨l', e, b', c⟩
          have b := hl.mpr b'
          have l := ty.1.mpr l'
          have x : min (A.btw T n s y) J = min (A.btw T m t y') J :=
            A.btw_typed fr typed (Gauge.cap J) (less_live b).1 (less_live b).2
              (less_live b').1 (less_live b').2 asy
          exact ⟨l, (ty.2 l).trans e, b, x.trans c⟩)
      (fits_live F (A.sub n s live)) (fits_live F (A.sub n s live))
      (fits_live F (A.sub m t live')) (fits_live F (A.sub m t live')) (alike_twice h)
    have key : min _ 1 = min _ 1 := key
    omega

theorem Layer.dead_typed (fr : Frame F T C P) (typed : A.Typed C P) (R : Nat)
    {s t : Slot k} (live : A.live n s)
    (h : Alike F.width (recall k (3 * R) (C, P)).1
      (recall k (3 * R) (C, P)).2 n m [s] [t]) :
    Dead R (A.word n) (A.idx n s) ↔ Dead R (A.word m) (A.idx m t) :=
  dead_congr R _ _ _ _ (A.back_typed fr typed (3 * R) live h)

theorem Layer.prune_typed (fr : Frame F T C P) (typed : A.Typed C P) (R q : Nat)
    (qpos : 0 < q) {C' P' : Nat}
    (hd : (recall k (3 * R) (C, P)).1 ≤ C')
    (hdP : (recall k (3 * R) (C, P)).2 ∣ P')
    (hq : (lift (Gauge.mod q qpos) k (C, P)).1 ≤ C')
    (hqP : (lift (Gauge.mod q qpos) k (C, P)).2 ∣ P') :
    (A.prune R q).Typed C' P' := by
  intro n m s t h
  have hm := alike_mono hq hqP h
  have ty := typed n m s t
    (alike_mono (lift_base _ C P k).1 (lift_base _ C P k).2 hm)
  have dead (l : A.live n s) := A.dead_typed fr typed R l (alike_mono hd hdP h)
  constructor
  · exact ⟨fun x => ⟨ty.1.mp x.1, fun y => x.2 ((dead x.1).mpr y)⟩,
      fun x => ⟨ty.1.mpr x.1, fun y => x.2 ((dead (ty.1.mpr x.1)).mp y)⟩⟩
  · intro x
    have i : A.idx n s % q = A.idx m t % q := A.idx_typed fr typed (Gauge.mod q qpos) hm
    have l : (A.word n).length % q = (A.word m).length % q :=
      A.len_typed fr typed (Gauge.mod q qpos) (alike_none hm)
    show (A.label n s, A.idx n s % q, (A.word n).length % q) = _
    rw [ty.2 x.1, i, l]
    rfl

-- The first letters of the word
-- -----------------------------

theorem Layer.nth_typed (fr : Frame F T C P) (typed : A.Typed C P) (ρ : Nat)
    (h : Alike F.width (recall k ρ (C, P)).1
      (recall k ρ (C, P)).2 n m ([] : List (Slot k)) []) :
    ∀ i, i < ρ → (A.word n)[i]? = (A.word m)[i]? := by
  intro i lt
  refine option_ext fun a => ?_
  have at_ (ν : Nat → Nat) : (A.word ν)[i]? = some a ↔
      1 ≤ census F.width T k
        (fun z => A.live ν z ∧ A.label ν z = a ∧ min (A.idx ν z) ρ = i) ν := by
    rw [census_pos fr.tags ν _ fun z x => A.sub ν z x.1]
    constructor
    · intro x
      obtain ⟨z, live, lab, ix⟩ := A.word_get x
      exact ⟨z, live, lab, by omega⟩
    · rintro ⟨z, live, lab, ix⟩
      rw [show i = A.idx ν z by omega, A.word_idx live, lab]
  rw [at_ n, at_ m]
  have key := census_pair (T := T) (Gauge.cap 1)
    (fun n (_ _ : Slot k) z => A.live n z ∧ A.label n z = a ∧ min (A.idx n z) ρ = i)
    (fun n m _ _ z _ _ z' a3 => by
      have az := alike_third a3
      have ty := typed n m z z' (alike_mono (lift_base (Gauge.cap ρ) C P k).1
        (lift_base (Gauge.cap ρ) C P k).2 az)
      have x : min (A.idx n z) ρ = min (A.idx m z') ρ :=
        A.idx_typed fr typed (Gauge.cap ρ) az
      exact ⟨fun ⟨l, e, c⟩ => ⟨ty.1.mp l, (ty.2 l).symm.trans e, x.symm.trans c⟩,
        fun ⟨l', e, c⟩ => ⟨ty.1.mpr l', (ty.2 (ty.1.mpr l')).trans e, x.trans c⟩⟩)
    (void_fits n) (void_fits n) (void_fits m) (void_fits m) (alike_void h)
  have key : min _ 1 = min _ 1 := key
  omega

end
end Words.Drop
