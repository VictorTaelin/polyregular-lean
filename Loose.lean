-- Free coordinates and islands
-- ============================
-- A coordinate of a slot is bound at reach Γ when it lies within Γ of a
-- sentinel of its segment or of an earlier coordinate there; the others are
-- free. Every coordinate lies within (its index + 1)·Γ of a sentinel or of a
-- free coordinate. If a larger reach Γ' binds no further coordinate, the
-- coordinates within k·Γ of a free one form an island: the rest of the
-- segment is far away. An island may be nudged by the period without a
-- change of type.
import Akin
import Lists

namespace Words.Drop
noncomputable section
open scoped Classical

variable {k : Nat} {r C P Γ Γ' M ρ : Nat} {n : Nat → Nat}

def Bound (Γ : Nat) (n : Nat → Nat) (s : Slot k) (i : Nat) : Prop :=
  ∃ g x, s.coords[i]? = some (g, x) ∧ (x + 1 ≤ Γ ∨ n g ≤ x + Γ ∨
    ∃ j y, j < i ∧ s.coords[j]? = some (g, y) ∧ x ≤ y + Γ ∧ y ≤ x + Γ)

def frees (Γ : Nat) (n : Nat → Nat) (s : Slot k) : List Nat :=
  (List.range s.coords.length).filter (fun i => decide (¬Bound Γ n s i))

def free (Γ : Nat) (n : Nat → Nat) (s : Slot k) : Nat := (frees Γ n s).length

def hop (g x ρ : Nat) (δ : Int) (c : Nat × Nat) : Nat × Nat :=
  if c.1 = g ∧ c.2 ≤ x + ρ ∧ x ≤ c.2 + ρ then (c.1, ((c.2 : Int) + δ).toNat) else c

def nudge (s : Slot k) (g x ρ : Nat) (δ : Int) : Slot k :=
  ⟨s.tag, s.coords.map (hop g x ρ δ), by rw [List.length_map]; exact s.arity⟩

structure Isle (n : Nat → Nat) (s : Slot k) (g x ρ M : Nat) : Prop where
  left : ρ + M < x + 1
  right : x + ρ + M < n g
  apart : ∀ c ∈ s.coords, c.1 = g →
    (c.2 ≤ x + ρ ∧ x ≤ c.2 + ρ) ∨ c.2 + ρ + M < x ∨ x + ρ + M < c.2

-- Bound and free
-- --------------

theorem bound_mono {s : Slot k} {i : Nat} (le : Γ ≤ Γ') (h : Bound Γ n s i) :
    Bound Γ' n s i := by
  obtain ⟨g, x, e, h⟩ := h
  refine ⟨g, x, e, ?_⟩
  rcases h with h | h | ⟨j, y, a, b, c, d⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr ⟨j, y, a, b, by omega, by omega⟩)

theorem free_mono (s : Slot k) (le : Γ ≤ Γ') : free Γ' n s ≤ free Γ n s := by
  unfold free frees
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun i _ h => ?_
  rw [decide_eq_true_eq] at h ⊢
  exact fun b => h (bound_mono le b)

theorem free_le (s : Slot k) : free Γ n s ≤ k := by
  unfold free frees
  exact Nat.le_trans (List.length_filter_le _ _)
    (by rw [List.length_range]; exact s.arity)

theorem free_same {s : Slot k} (le : Γ ≤ Γ') (eq : free Γ' n s = free Γ n s) :
    ∀ i, i < s.coords.length → ¬Bound Γ n s i → ¬Bound Γ' n s i := by
  unfold free frees at eq
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at eq
  intro i lt h
  have imp : ∀ i ∈ List.range s.coords.length,
      decide (¬Bound Γ' n s i) = true → decide (¬Bound Γ n s i) = true := by
    intro i _ h
    rw [decide_eq_true_eq] at h ⊢
    exact fun b => h (bound_mono le b)
  exact of_decide_eq_true (countP_mono_eq _ _ _ imp eq i (List.mem_range.mpr lt)
    (decide_eq_true h))

theorem mem_frees {s : Slot k} {i : Nat} :
    i ∈ frees Γ n s ↔ i < s.coords.length ∧ ¬Bound Γ n s i := by
  unfold frees
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem free_at {s : Slot k} {i g x : Nat} (e : s.coords[i]? = some (g, x))
    (h : ¬Bound Γ n s i) : Γ < x + 1 ∧ x + Γ < n g ∧
      ∀ j y, j < i → s.coords[j]? = some (g, y) → ¬(x ≤ y + Γ ∧ y ≤ x + Γ) := by
  refine ⟨Nat.lt_of_not_le fun a => h ⟨g, x, e, .inl a⟩,
    Nat.lt_of_not_le fun a => h ⟨g, x, e, .inr (.inl a)⟩, fun j y lt b c => ?_⟩
  exact h ⟨g, x, e, .inr (.inr ⟨j, y, lt, b, c.1, c.2⟩)⟩

theorem anchor (Γ : Nat) (n : Nat → Nat) (s : Slot k) : ∀ (i g x : Nat),
    s.coords[i]? = some (g, x) →
    x + 1 ≤ (i+1) * Γ ∨ n g ≤ x + (i+1) * Γ ∨ ∃ f y, f ≤ i ∧ ¬Bound Γ n s f ∧
      s.coords[f]? = some (g, y) ∧ x ≤ y + (i+1) * Γ ∧ y ≤ x + (i+1) * Γ := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro g x e
    have mul : (i+1) * Γ = i * Γ + Γ := Nat.succ_mul i Γ
    by_cases b : Bound Γ n s i
    · obtain ⟨g', x', e', h⟩ := b
      have same := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
      rw [← same.1, ← same.2] at h
      rcases h with h | h | ⟨j, y, lt, ej, c, d⟩
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · have step : (j+1) * Γ ≤ i * Γ := Nat.mul_le_mul_right Γ lt
        rcases ih j lt g y ej with a | a | ⟨f, w, le, fr, ef, c', d'⟩
        · exact .inl (by omega)
        · exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨f, w, by omega, fr, ef, by omega, by omega⟩)
    · exact .inr (.inr ⟨i, x, Nat.le_refl i, b, e, by omega, by omega⟩)

theorem anchor_k (Γ : Nat) (n : Nat → Nat) (s : Slot k) {i g x : Nat}
    (e : s.coords[i]? = some (g, x)) :
    x + 1 ≤ k * Γ ∨ n g ≤ x + k * Γ ∨ ∃ f y, ¬Bound Γ n s f ∧
      s.coords[f]? = some (g, y) ∧ x ≤ y + k * Γ ∧ y ≤ x + k * Γ := by
  have lt : i < s.coords.length := by
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp e
    exact h
  have le : (i+1) * Γ ≤ k * Γ := Nat.mul_le_mul_right Γ (Nat.le_trans lt s.arity)
  rcases anchor Γ n s i g x e with a | a | ⟨f, y, _, fr, ef, c, d⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr ⟨f, y, fr, ef, by omega, by omega⟩)

theorem isle_of_free {s : Slot k} (hΓ : 2 * (k * Γ) + M ≤ Γ')
    (same : ∀ i, i < s.coords.length → ¬Bound Γ n s i → ¬Bound Γ' n s i)
    {i g x : Nat} (e : s.coords[i]? = some (g, x)) (fi : ¬Bound Γ n s i) :
    Isle n s g x (k * Γ) M := by
  have len {j : Nat} {c : Nat × Nat} (h : s.coords[j]? = some c) : j < s.coords.length := by
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp h
    exact h
  obtain ⟨a, b, far⟩ := free_at e (same i (len e) fi)
  refine ⟨by omega, by omega, fun c hc cg => ?_⟩
  obtain ⟨l, el⟩ := List.mem_iff_getElem?.mp hc
  have el : s.coords[l]? = some (g, c.2) := by rw [el, ← cg]
  rcases anchor_k Γ n s el with h | h | ⟨f, y, ff, ef, c1, c2⟩
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))
  · by_cases x' : f = i
    · rw [x'] at ef
      have := (Prod.mk.inj (Option.some.inj (e.symm.trans ef))).2
      exact .inl (by omega)
    · have ff' := same f (len ef) ff
      by_cases lt : f < i
      · have := far f y lt ef
        omega
      · have := (free_at ef ff').2.2 i x (by omega) e
        omega

-- Nudging an island
-- -----------------

theorem hop_fst (g x ρ : Nat) (δ : Int) (c : Nat × Nat) : (hop g x ρ δ c).1 = c.1 := by
  unfold hop; split <;> rfl

theorem nudge_shape (s : Slot k) (g x ρ : Nat) (δ : Int) :
    shape (nudge s g x ρ δ) = shape s := by
  unfold shape nudge
  refine congrArg (Prod.mk s.tag) ?_
  rw [List.map_map]
  exact List.map_congr_left fun c _ => hop_fst g x ρ δ c

theorem mem_zip_map {α β : Type} {f : α → β} {l : List α} {c : α × β}
    (h : c ∈ l.zip (l.map f)) : c.1 ∈ l ∧ c.2 = f c.1 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.mp hi
  rw [List.getElem?_map, a] at b
  exact ⟨List.mem_of_getElem? a, (Option.some.inj b).symm⟩

theorem mem_map_zip {α β : Type} {f : α → β} {l : List α} {c : β × α}
    (h : c ∈ (l.map f).zip l) : c.2 ∈ l ∧ c.1 = f c.2 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.mp hi
  rw [List.getElem?_map, b] at a
  exact ⟨List.mem_of_getElem? b, (Option.some.inj a).symm⟩

theorem mem_zip_self {α : Type} {l : List α} {c : α × α} (h : c ∈ l.zip l) :
    c.1 ∈ l ∧ c.2 = c.1 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.mp hi
  exact ⟨List.mem_of_getElem? a, Option.some.inj (b.symm.trans a)⟩

theorem hop_cases {s : Slot k} {g x : Nat} {δ : Int} (is : Isle n s g x ρ M)
    (lo : -(M : Int) ≤ δ) (c : Nat × Nat) :
    ((c.1 = g ∧ c.2 ≤ x + ρ ∧ x ≤ c.2 + ρ) ∧ (hop g x ρ δ c).1 = g ∧
      ((hop g x ρ δ c).2 : Int) = c.2 + δ) ∨
    (¬(c.1 = g ∧ c.2 ≤ x + ρ ∧ x ≤ c.2 + ρ) ∧ hop g x ρ δ c = c) := by
  unfold hop
  by_cases h : c.1 = g ∧ c.2 ≤ x + ρ ∧ x ≤ c.2 + ρ
  · rw [ite_eq_left h]
    have := is.left
    exact .inl ⟨h, h.1, Int.toNat_of_nonneg (by omega)⟩
  · rw [ite_eq_right h]
    exact .inr ⟨h, rfl⟩

-- Shifting some entries of one segment
-- ------------------------------------

theorem alike_shift {ss tt : List (Slot k)} (sh : ss.map shape = tt.map shape)
    (g : Nat) {δ : Int} {D : Nat} (ne : δ ≠ 0) (dvd : (P : Int) ∣ δ)
    (lo : -(D : Int) ≤ δ) (hi : δ ≤ D)
    (kind : ∀ c ∈ pairs ss tt, c.2 = c.1 ∨ (c.1.1 = g ∧ (c.2.2 : Int) = c.1.2 + δ))
    (far : ∀ c ∈ pairs ss tt, c.1.1 = g → (c.2.2 : Int) = c.1.2 + δ →
      C + D < c.1.2 + 1 ∧ c.1.2 + (C + D) < n g ∧ ∀ d ∈ pairs ss tt, d.1.1 = g →
        d.2 = d.1 → d.1.2 + (C + D) < c.1.2 ∨ c.1.2 + (C + D) < d.1.2) :
    Alike r C P n n ss tt := by
  refine alike_iff.mpr ⟨sh, fun g' hg' => ?_⟩
  by_cases e : g' = g
  · rw [e]
    refine tame_shift dvd lo hi (fun p hp => ?_) (fun p hp q hq mp fq => ?_)
    · rcases mem_duo.mp hp with x | x | ⟨c, hc, _, x⟩
      · rw [x]; exact .inl rfl
      · rw [x]; exact .inl rfl
      · rw [x]
        rcases kind c hc with y | y
        · exact .inl (by rw [y])
        · exact .inr y.2
    · rcases mem_duo.mp hp with x | x | ⟨c, hc, cg, x⟩
      · rw [x] at mp; exact absurd mp (by omega)
      · rw [x] at mp; exact absurd mp (by omega)
      · rw [x] at mp ⊢
        obtain ⟨f1, f2, f3⟩ := far c hc cg mp
        rcases mem_duo.mp hq with y | y | ⟨d, hd, dg, y⟩
        · rw [y]; exact .inl (by omega)
        · rw [y]; exact .inr (by omega)
        · rw [y] at fq ⊢
          have fixed : d.2 = d.1 := by
            rcases kind d hd with z | z
            · exact z
            · exact absurd z.2 (by omega)
          rcases f3 d hd dg fixed with z | z
          · exact .inl (by omega)
          · exact .inr (by omega)
  · refine tame_diag fun p hp => ?_
    rcases mem_duo.mp hp with x | x | ⟨c, hc, cg, x⟩
    · rw [x]
    · rw [x]
    · rw [x]
      rcases kind c hc with y | y
      · rw [y]
      · exact absurd (cg.symm.trans y.1) e

theorem isle_one {s : Slot k} {g x : Nat} {δ : Int} (is : Isle n s g x ρ M)
    (hM : C + P ≤ M) (ne : δ ≠ 0) (dvd : (P : Int) ∣ δ) (lo : -(P : Int) ≤ δ)
    (hi : δ ≤ P) : Alike r C P n n [s] [nudge s g x ρ δ] := by
  refine alike_shift (congrArg (· :: []) (nudge_shape s g x ρ δ).symm) g ne dvd lo hi
    (fun c hc => ?_) (fun c hc cg mv => ?_)
  · obtain ⟨_, e⟩ := mem_zip_map (pairs_one s _ ▸ hc)
    rcases hop_cases (δ := δ) is (by omega) c.1 with h | h
    · exact .inr ⟨h.1.1, e ▸ h.2.2⟩
    · exact .inl (e.trans h.2)
  · obtain ⟨_, e⟩ := mem_zip_map (pairs_one s _ ▸ hc)
    have il := is.left
    have ir := is.right
    rcases hop_cases (δ := δ) is (by omega) c.1 with h | h
    · refine ⟨by omega, by omega, fun d hd dg fx => ?_⟩
      obtain ⟨md, ed⟩ := mem_zip_map (pairs_one s _ ▸ hd)
      rcases hop_cases (δ := δ) is (by omega) d.1 with y | y
      · rw [fx] at ed
        have := y.2.2
        rw [← ed] at this
        omega
      · rcases is.apart d.1 md dg with z | z | z
        · exact absurd ⟨dg, z⟩ y.1
        · exact .inl (by omega)
        · exact .inr (by omega)
    · rw [e, h.2] at mv
      omega

theorem isle_two {s : Slot k} {g x : Nat} (is : Isle n s g x ρ M) (hM : C + 2 * P ≤ M)
    (pos : 0 < P) :
    Alike r C P n n [nudge s g x ρ (-(P : Int)), s] [s, nudge s g x ρ (P : Int)] := by
  have mem {c : (Nat × Nat) × (Nat × Nat)}
      (hc : c ∈ pairs [nudge s g x ρ (-(P : Int)), s] [s, nudge s g x ρ (P : Int)]) :
      (c.2 ∈ s.coords ∧ c.1 = hop g x ρ (-(P : Int)) c.2) ∨
      (c.1 ∈ s.coords ∧ c.2 = hop g x ρ (P : Int) c.1) := by
    have e : pairs [nudge s g x ρ (-(P : Int)), s] [s, nudge s g x ρ (P : Int)] =
        (s.coords.map (hop g x ρ (-(P : Int)))).zip s.coords ++
          (s.coords.zip (s.coords.map (hop g x ρ (P : Int))) ++ []) := rfl
    rw [e, List.append_nil] at hc
    rcases List.mem_append.mp hc with h | h
    · exact .inl (mem_map_zip h)
    · exact .inr (mem_zip_map h)
  have il := is.left
  have ir := is.right
  refine alike_shift (D := P) (by
      show [shape (nudge s g x ρ _), shape s] = [shape s, shape (nudge s g x ρ _)]
      rw [nudge_shape, nudge_shape]) g (by omega)
    (Int.dvd_refl _) (by omega) (Int.le_refl _) (fun c hc => ?_) (fun c hc cg mv => ?_)
  · rcases mem hc with ⟨_, e⟩ | ⟨_, e⟩
    · rcases hop_cases (δ := -(P : Int)) is (by omega) c.2 with h | h
      · exact .inr ⟨e ▸ h.2.1, by rw [e, h.2.2]; omega⟩
      · exact .inl (e.trans h.2).symm
    · rcases hop_cases (δ := (P : Int)) is (by omega) c.1 with h | h
      · exact .inr ⟨h.1.1, e ▸ h.2.2⟩
      · exact .inl (e.trans h.2)
  · have near : x ≤ c.1.2 + ρ + P ∧ c.1.2 ≤ x + ρ := by
      rcases mem hc with ⟨_, e⟩ | ⟨_, e⟩
      · rcases hop_cases (δ := -(P : Int)) is (by omega) c.2 with h | h
        · have := h.2.2
          rw [← e] at this
          omega
        · rw [e, h.2] at mv; omega
      · rcases hop_cases (δ := (P : Int)) is (by omega) c.1 with h | h
        · omega
        · rw [e, h.2] at mv; omega
    refine ⟨by omega, by omega, fun d hd dg fx => ?_⟩
    have out : d.1 ∈ s.coords ∧ ¬(d.1.1 = g ∧ d.1.2 ≤ x + ρ ∧ x ≤ d.1.2 + ρ) := by
      rcases mem hd with ⟨md, e⟩ | ⟨md, e⟩
      · rw [fx] at md e
        rcases hop_cases (δ := -(P : Int)) is (by omega) d.1 with y | y
        · have := y.2.2
          rw [← e] at this
          omega
        · exact ⟨md, y.1⟩
      · rcases hop_cases (δ := (P : Int)) is (by omega) d.1 with y | y
        · rw [fx] at e
          have := y.2.2
          rw [← e] at this
          omega
        · exact ⟨md, y.1⟩
    rcases is.apart d.1 out.1 dg with z | z | z
    · exact absurd ⟨dg, z⟩ out.2
    · exact .inl (by omega)
    · exact .inr (by omega)

theorem isle_far {s z : Slot k} {g x : Nat} {δ : Int} (is : Isle n s g x ρ M)
    (hM : C + P ≤ M) (ne : δ ≠ 0) (dvd : (P : Int) ∣ δ) (lo : -(P : Int) ≤ δ)
    (hi : δ ≤ P)
    (hz : ∀ c ∈ z.coords, c.1 = g → c.2 + ρ + (C + P) < x ∨ x + ρ + (C + P) < c.2) :
    Alike r C P n n [s, z] [nudge s g x ρ δ, z] := by
  have mem {c : (Nat × Nat) × (Nat × Nat)} (hc : c ∈ pairs [s, z] [nudge s g x ρ δ, z]) :
      (c.1 ∈ s.coords ∧ c.2 = hop g x ρ δ c.1) ∨ (c.1 ∈ z.coords ∧ c.2 = c.1) := by
    have e : pairs [s, z] [nudge s g x ρ δ, z] =
        s.coords.zip (s.coords.map (hop g x ρ δ)) ++ (z.coords.zip z.coords ++ []) := rfl
    rw [e, List.append_nil] at hc
    rcases List.mem_append.mp hc with h | h
    · exact .inl (mem_zip_map h)
    · exact .inr (mem_zip_self h)
  have il := is.left
  have ir := is.right
  refine alike_shift (by
      show [shape s, shape z] = [shape (nudge s g x ρ δ), shape z]
      rw [nudge_shape]) g ne dvd lo hi (fun c hc => ?_) (fun c hc cg mv => ?_)
  · rcases mem hc with ⟨_, e⟩ | ⟨_, e⟩
    · rcases hop_cases (δ := δ) is (by omega) c.1 with h | h
      · exact .inr ⟨h.1.1, e ▸ h.2.2⟩
      · exact .inl (e.trans h.2)
    · exact .inl e
  · have near : c.1.2 ≤ x + ρ ∧ x ≤ c.1.2 + ρ := by
      rcases mem hc with ⟨_, e⟩ | ⟨_, e⟩
      · rcases hop_cases (δ := δ) is (by omega) c.1 with h | h
        · exact h.1.2
        · rw [e, h.2] at mv; omega
      · rw [e] at mv; omega
    refine ⟨by omega, by omega, fun d hd dg fx => ?_⟩
    rcases mem hd with ⟨md, e⟩ | ⟨md, _⟩
    · rcases hop_cases (δ := δ) is (by omega) d.1 with y | y
      · rw [fx] at e
        have := y.2.2
        rw [← e] at this
        omega
      · rcases is.apart d.1 md dg with w | w | w
        · exact absurd ⟨dg, w⟩ y.1
        · exact .inl (by omega)
        · exact .inr (by omega)
    · rcases hz d.1 md dg with w | w
      · exact .inl (by omega)
      · exact .inr (by omega)

end
end Words.Drop
