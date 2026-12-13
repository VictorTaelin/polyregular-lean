-- The census reads only the type
-- ==============================
-- Fix some slots and count the slots z with a property of the fixed slots
-- and z. If the property depends only on the type of the fixed slots and z,
-- then the count, read through a gauge, depends only on the type of the
-- fixed slots at a larger gap and a multiple of the period: one step of
-- `lift` for each coordinate that is summed out.
import Census

namespace Words.Drop
noncomputable section
open scoped Classical

variable {k : Nat} {r T C P : Nat} {n m : Nat → Nat}

def lift (𝔤 : Gauge) : Nat → Nat × Nat → Nat × Nat
  | 0, d => d
  | j+1, d => (2 * (lift 𝔤 j d).1 + 2 + (lift 𝔤 j d).2 * (𝔤.need + 1),
      (lift 𝔤 j d).2 * 𝔤.step)

theorem lift_mono (𝔤 : Gauge) (d : Nat × Nat) (j : Nat) : ∀ i,
    (lift 𝔤 j d).1 ≤ (lift 𝔤 (j+i) d).1 ∧ (lift 𝔤 j d).2 ∣ (lift 𝔤 (j+i) d).2
  | 0 => ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  | i+1 => by
    obtain ⟨a, b⟩ := lift_mono 𝔤 d j i
    refine ⟨Nat.le_trans a ?_, Nat.dvd_trans b (Nat.dvd_mul_right _ _)⟩
    show _ ≤ 2 * (lift 𝔤 (j+i) d).1 + 2 + _
    omega

def recall (k J : Nat) (d : Nat × Nat) : Nat × Nat :=
  lift (Gauge.cap 1) k (lift (Gauge.cap J) k d)

theorem lift_base (𝔤 : Gauge) (C P j : Nat) :
    C ≤ (lift 𝔤 j (C, P)).1 ∧ P ∣ (lift 𝔤 j (C, P)).2 := by
  have := lift_mono 𝔤 (C, P) 0 j
  rwa [Nat.zero_add] at this

-- Entries of legal slots lie between the sentinels
-- ------------------------------------------------

theorem pairs_fits {ss tt : List (Slot k)} (h : ss.map shape = tt.map shape)
    (hs : ∀ s ∈ ss, ∀ c ∈ s.coords, c.2 < n c.1)
    (ht : ∀ t ∈ tt, ∀ c ∈ t.coords, c.2 < m c.1) :
    ∀ c ∈ pairs ss tt, c.1.2 < n c.1.1 ∧ c.2.2 < m c.1.1 := by
  intro c hc
  obtain ⟨st, hst, hc⟩ := mem_pairs.mp hc
  have e := zip_of_map _ _ (Prod.mk.inj (zip_of_map _ _ h st hst)).2 c hc
  have x := List.of_mem_zip (show (st.1, st.2) ∈ ss.zip tt from hst)
  have y := List.of_mem_zip (show (c.1, c.2) ∈ st.1.coords.zip st.2.coords from hc)
  exact ⟨hs _ x.1 _ y.1, e ▸ ht _ x.2 _ y.2⟩

theorem duo_inside {g : Nat} {ss tt : List (Slot k)} (h : ss.map shape = tt.map shape)
    (hs : ∀ s ∈ ss, ∀ c ∈ s.coords, c.2 < n c.1)
    (ht : ∀ t ∈ tt, ∀ c ∈ t.coords, c.2 < m c.1) :
    ∀ p ∈ duo n m g ss tt,
      -1 ≤ p.1 ∧ p.1 ≤ (n g : Int) ∧ -1 ≤ p.2 ∧ p.2 ≤ (m g : Int) := by
  intro p hp
  rcases mem_duo.mp hp with e | e | ⟨c, hc, x, e⟩
  · rw [e]; exact ⟨Int.le_refl _, by omega, Int.le_refl _, by omega⟩
  · rw [e]; exact ⟨by omega, Int.le_refl _, by omega, Int.le_refl _⟩
  · have f := pairs_fits h hs ht c hc
    rw [x] at f
    rw [e]; exact ⟨by omega, by omega, by omega, by omega⟩

-- Growing the last slot by one coordinate
-- ---------------------------------------

theorem last_fits {ss : List (Slot k)} {tag : Nat} {cs : List (Nat × Nat)}
    (le : cs.length ≤ k) (hs : ∀ s ∈ ss, ∀ c ∈ s.coords, c.2 < n c.1)
    (hc : ∀ c ∈ cs, c.2 < n c.1) :
    ∀ s ∈ ss ++ [mk tag cs], ∀ c ∈ s.coords, c.2 < n c.1 := by
  intro s h
  rcases List.mem_append.mp h with h | h
  · exact hs s h
  · rw [List.mem_singleton.mp h, mk_coords le]; exact hc

theorem alike_bare {ss tt : List (Slot k)} (tag : Nat) (h : Alike r C P n m ss tt) :
    Alike r C P n m (ss ++ [mk tag []]) (tt ++ [mk tag []]) := by
  have a := alike_iff.mp h
  have len : ss.length = tt.length := by
    have := congrArg List.length a.1
    rwa [List.length_map, List.length_map] at this
  refine alike_iff.mpr ⟨by rw [List.map_append, List.map_append, a.1], fun g hg => ?_⟩
  have e : duo n m g (ss ++ [mk tag []]) (tt ++ [mk tag []]) = duo n m g ss tt := by
    rw [duo, pairs_append len, pairs_one, mk_coords (Nat.zero_le k)]
    exact congrArg (fun l => _ :: _ :: List.filterMap (pick g) l) (List.append_nil _)
  rw [e]; exact a.2 g hg

theorem alike_grow {ss tt : List (Slot k)} {tag tag' : Nat} {cs cs' : List (Nat × Nat)}
    (g y y' : Nat) (le : cs.length + 1 ≤ k) (le' : cs'.length + 1 ≤ k)
    (h : Alike r C P n m (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']))
    (new : g < r → (∀ p ∈ duo n m g (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']),
      gapped C (p.1 - y) (p.2 - y')) ∧ (y : Int) % (P : Int) = (y' : Int) % (P : Int)) :
    Alike r C P n m (ss ++ [mk tag (cs ++ [(g, y)])])
      (tt ++ [mk tag' (cs' ++ [(g, y')])]) := by
  have a := alike_iff.mp h
  have lc : cs.length ≤ k := Nat.le_of_succ_le le
  have lc' : cs'.length ≤ k := Nat.le_of_succ_le le'
  have lg : (cs ++ [(g, y)]).length ≤ k := by rw [List.length_append]; exact le
  have lg' : (cs' ++ [(g, y')]).length ≤ k := by rw [List.length_append]; exact le'
  have b := a.1
  rw [List.map_append, List.map_append] at b
  obtain ⟨sh, last⟩ := List.append_inj' b rfl
  have last := Prod.mk.inj (List.cons.inj last).1
  rw [mk_tag, mk_tag] at last
  have fst := last.2
  rw [mk_coords lc, mk_coords lc'] at fst
  have len : ss.length = tt.length := by
    have := congrArg List.length sh
    rwa [List.length_map, List.length_map] at this
  have lcs : cs.length = cs'.length := by
    have := congrArg List.length fst
    rwa [List.length_map, List.length_map] at this
  refine alike_iff.mpr ⟨?_, fun g' hg' => ?_⟩
  · rw [List.map_append, List.map_append, sh]
    refine congrArg _ (congrArg (· :: []) ?_)
    unfold shape
    rw [mk_tag, mk_tag, mk_coords lg, mk_coords lg', List.map_append, List.map_append,
      last.1, fst]
    rfl
  · have e : duo n m g' (ss ++ [mk tag (cs ++ [(g, y)])])
        (tt ++ [mk tag' (cs' ++ [(g, y')])]) =
        duo n m g' (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']) ++
          (if g = g' then [((y : Int), (y' : Int))] else []) := by
      unfold duo
      rw [pairs_append len, pairs_one, mk_coords lg, mk_coords lg', List.zip_append lcs,
        pairs_append len, pairs_one, mk_coords lc, mk_coords lc', ← List.append_assoc,
        List.filterMap_append, List.cons_append, List.cons_append]
      refine congrArg (fun l => _ :: _ :: (_ ++ l)) ?_
      have z : [(g, y)].zip [(g, y')] = [((g, y), (g, y'))] := rfl
      rw [z]
      by_cases x : g = g'
      · have pc : pick g' ((g, y), (g, y')) = some ((y : Int), (y' : Int)) := ite_eq_left x
        rw [ite_eq_left x, List.filterMap_cons_some pc]
        rfl
      · have pc : pick g' ((g, y), (g, y')) = none := ite_eq_right x
        rw [ite_eq_right x, List.filterMap_cons_none pc]
        rfl
    rw [e]
    by_cases x : g = g'
    · subst x
      rw [ite_eq_left rfl]
      exact tame_snoc (a.2 g hg') (new hg').1 (new hg').2
    · rw [ite_eq_right x, List.append_nil]; exact a.2 g' hg'

-- The count of typed completions is typed
-- ---------------------------------------

theorem tot_typed (𝔤 : Gauge) (p : (Nat → Nat) → List (Slot k) → Slot k → Prop)
    (typed : ∀ n m ss tt z z', Alike r C P n m (ss ++ [z]) (tt ++ [z']) →
      (p n ss z ↔ p m tt z')) :
    ∀ (j : Nat) (n m : Nat → Nat) (ss tt : List (Slot k)) (tag tag' : Nat)
      (cs cs' : List (Nat × Nat)), cs.length + j ≤ k → cs'.length + j ≤ k →
    (∀ s ∈ ss, ∀ c ∈ s.coords, c.2 < n c.1) → (∀ c ∈ cs, c.2 < n c.1) →
    (∀ t ∈ tt, ∀ c ∈ t.coords, c.2 < m c.1) → (∀ c ∈ cs', c.2 < m c.1) →
    Alike r (lift 𝔤 j (C, P)).1 (lift 𝔤 j (C, P)).2 n m
      (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']) →
    𝔤.rel (tot (p n ss) r n tag j cs) (tot (p m tt) r m tag' j cs')
  | 0, n, m, ss, tt, tag, tag', cs, cs', _, _, _, _, _, _, h => by
    have e : tot (p n ss) r n tag 0 cs = tot (p m tt) r m tag' 0 cs' :=
      ite_congr (propext (typed n m ss tt _ _ h)) (fun _ => rfl) (fun _ => rfl)
    rw [e]; exact 𝔤.refl _
  | j+1, n, m, ss, tt, tag, tag', cs, cs', le, le', hs, hc, ht, hc', h => by
    refine nsum_rel 𝔤 fun g hg => ?_
    have a := alike_iff.mp h
    have low : Alike r (lift 𝔤 j (C, P)).1 (lift 𝔤 j (C, P)).2 n m
        (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']) :=
      alike_mono (lift_mono 𝔤 (C, P) j 1).1 (lift_mono 𝔤 (C, P) j 1).2 h
    have grown (ν : Nat → Nat) (ds : List (Nat × Nat)) (hd : ∀ c ∈ ds, c.2 < ν c.1)
        (y : Int) (y0 : 0 ≤ y) (yn : y < (ν g : Int)) :
        ∀ c ∈ ds ++ [(g, y.toNat)], c.2 < ν c.1 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hd c hc
      · rw [List.mem_singleton.mp hc]; show y.toNat < ν g; omega
    have key := sum_typed 𝔤 (lift 𝔤 j (C, P)).1 (lift 𝔤 j (C, P)).2
      (duo n m g (ss ++ [mk tag cs]) (tt ++ [mk tag' cs']))
      (n g) (m g) (fun x => tot (p n ss) r n tag j (cs ++ [(g, x.toNat)]))
      (fun x => tot (p m tt) r m tag' j (cs' ++ [(g, x.toNat)]))
      (mem_duo.mpr (.inl rfl)) (mem_duo.mpr (.inr (.inl rfl)))
      (duo_inside a.1 (last_fits (by omega) hs hc) (last_fits (by omega) ht hc'))
      (a.2 g hg).1 (a.2 g hg).2
      (fun y y' y0 yn y0' yn' tp res =>
        tot_typed 𝔤 p typed j n m ss tt tag tag' _ _
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega)
          hs (grown n cs hc y y0 yn) ht (grown m cs' hc' y' y0' yn')
          (alike_grow g _ _ (by omega) (by omega) low fun _ => by
            rw [Int.toNat_of_nonneg y0, Int.toNat_of_nonneg y0']; exact ⟨tp, res⟩))
      (fun y y' y0 yn y0' yn' tp res =>
        tot_typed 𝔤 p typed j n n ss ss tag tag _ _
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega)
          hs (grown n cs hc y y0 yn) hs (grown n cs hc y' y0' yn')
          (alike_grow g _ _ (by omega) (by omega) (alike_same _ fun _ _ => rfl)
            fun _ => by
            rw [Int.toNat_of_nonneg y0, Int.toNat_of_nonneg y0']
            refine ⟨fun q hq => ?_, res⟩
            obtain ⟨e, p, hp, x⟩ := duo_left (m := m) a.1 q hq
            rw [e, ← x]; exact tp p hp))
      (fun y y' y0 yn y0' yn' tp res =>
        tot_typed 𝔤 p typed j m m tt tt tag' tag' _ _
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega)
          ht (grown m cs' hc' y y0 yn) ht (grown m cs' hc' y' y0' yn')
          (alike_grow g _ _ (by omega) (by omega) (alike_same _ fun _ _ => rfl)
            fun _ => by
            rw [Int.toNat_of_nonneg y0, Int.toNat_of_nonneg y0']
            refine ⟨fun q hq => ?_, res⟩
            obtain ⟨e, p, hp, x⟩ := duo_right (n := n) a.1 q hq
            rw [e, ← x]; exact tp p hp))
    rw [nsum_isum, nsum_isum]
    exact key

theorem census_typed (𝔤 : Gauge) (p : (Nat → Nat) → List (Slot k) → Slot k → Prop)
    (typed : ∀ n m ss tt z z', Alike r C P n m (ss ++ [z]) (tt ++ [z']) →
      (p n ss z ↔ p m tt z'))
    (n m : Nat → Nat) (ss tt : List (Slot k))
    (hs : ∀ s ∈ ss, ∀ c ∈ s.coords, c.2 < n c.1)
    (ht : ∀ t ∈ tt, ∀ c ∈ t.coords, c.2 < m c.1)
    (h : Alike r (lift 𝔤 k (C, P)).1 (lift 𝔤 k (C, P)).2 n m ss tt) :
    𝔤.rel (census r T k (p n ss) n) (census r T k (p m tt) m) := by
  refine nsum_rel 𝔤 fun tag _ => nsum_rel 𝔤 fun j hj => ?_
  have mono := lift_mono 𝔤 (C, P) j (k - j)
  rw [show j + (k - j) = k by omega] at mono
  exact tot_typed 𝔤 p typed j n m ss tt tag tag [] []
    (by rw [List.length_nil]; omega) (by rw [List.length_nil]; omega)
    hs (fun _ h => nomatch h) ht (fun _ h => nomatch h)
    (alike_bare tag (alike_mono mono.1 mono.2 h))

end
end Words.Drop
