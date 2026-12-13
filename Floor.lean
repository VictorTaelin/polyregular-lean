-- Layers without free coordinates
-- ===============================
-- The word of a layer is no longer than any list that holds its kept slots.
-- If no kept slot has a free coordinate, every coordinate lies near a
-- sentinel, so the word has bounded length whatever the exponents are, and
-- its letters are read off the type of the exponents: the word does not
-- change when each exponent above a threshold is cut down to its residue
-- class just above the threshold.
import Recall
import Period

namespace Words.Drop
noncomputable section
open scoped Classical

variable {L L' : Type} {k : Nat} {F : Stream L k} {A : Layer F L'}
variable {T C P Γ W : Nat} {n : Nat → Nat}

def squash (C P x : Nat) : Nat :=
  if x ≤ C then x else C + 1 + (x - C - 1) % P

-- Short words
-- -----------

theorem Layer.few (A : Layer F L') (n : Nat → Nat) (pool : List (Slot k))
    (all : ∀ z, A.live n z → z ∈ pool) : (A.word n).length ≤ pool.length := by
  have small (i : Nat) (hi : i ∈ (List.range ((F.view n).word.length + 1)).filter (A.on n)) :
      i ≤ (F.view n).word.length ∧ A.live n (spot (F.view n) i) := by
    obtain ⟨a, b⟩ := List.mem_filter.mp hi
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp a), (A.on_iff n i).mp b⟩
  have nd : (((List.range ((F.view n).word.length + 1)).filter (A.on n)).map
      (spot (F.view n))).Nodup := by
    refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb lt x => ?_)
      (List.Pairwise.filter _ List.pairwise_lt_range)
    have := congrArg (F.view n).pos x
    rw [pos_spot _ (small a ha).1, pos_spot _ (small b hb).1] at this
    omega
  have sub : ∀ z ∈ ((List.range ((F.view n).word.length + 1)).filter (A.on n)).map
      (spot (F.view n)), z ∈ pool := by
    intro z hz
    obtain ⟨i, hi, x⟩ := List.mem_map.mp hz
    rw [← x]
    exact all _ (small i hi).2
  have := nd.length_le_of_subset sub
  rw [List.length_map] at this
  unfold Layer.word
  rw [List.length_map]
  exact this

theorem Layer.short (fr : Frame F T C P) (A : Layer F L') (hW : F.width ≤ T) {ν : Nat}
    (hν : ∀ g, g < T → n g ≤ ν) : (A.word n).length ≤ T * (T * ν + 1) ^ k := by
  have len := flat_length (List.range T) (fun g => (List.range ν).map (fun x => (g, x))) ν
    (fun _ _ => by rw [List.length_map, List.length_range]; exact Nat.le_refl ν)
  rw [List.length_range] at len
  refine Nat.le_trans (A.few n (enum T ((List.range T).flatMap
    (fun g => (List.range ν).map (fun x => (g, x))))) fun z lz => ?_)
    (Nat.le_trans (enum_length T _) (Nat.mul_le_mul_left T
      (Nat.pow_le_pow_left (Nat.succ_le_succ len) k)))
  have zb := A.sub n z lz
  refine mem_enum z (Nat.lt_of_lt_of_le (F.tagged n z zb) fr.tags) fun c hc => ?_
  have fc := F.legal n z zb c hc
  have lt : c.1 < T := Nat.lt_of_lt_of_le fc.1 hW
  exact List.mem_flatMap.mpr ⟨c.1, List.mem_range.mpr lt, List.mem_map.mpr
    ⟨c.2, List.mem_range.mpr (Nat.lt_of_lt_of_le fc.2 (hν c.1 lt)), rfl⟩⟩

theorem Layer.bounded (fr : Frame F T C P) (loose : A.Loose Γ 0) (hW : F.width ≤ W)
    (n : Nat → Nat) :
    (A.word n).length ≤ T * (2 * (W * (k * Γ)) + k * (2 * 0 + 1) + 1) ^ k := by
  have wide : 2 * (F.width * (k * Γ)) + k * (2 * 0 + 1) + 1 ≤
      2 * (W * (k * Γ)) + k * (2 * 0 + 1) + 1 :=
    Nat.succ_le_succ (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hW)) _)
  refine Nat.le_trans (A.few n (enum T (cand F.width n (Drop.mk 0 []) (k * Γ) 0)) fun z lz => ?_)
    (Nat.le_trans (enum_length T _) (Nat.mul_le_mul_left T (Nat.pow_le_pow_left
      (Nat.le_trans (Nat.succ_le_succ (cand_length F.width n _ _ _)) wide) k)))
  have zb := A.sub n z lz
  refine mem_enum z (Nat.lt_of_lt_of_le (F.tagged n z zb) fr.tags) fun c hc => ?_
  obtain ⟨l, el⟩ := List.mem_iff_getElem?.mp hc
  have fc := F.legal n z zb c hc
  rcases anchor_k Γ n z (show z.coords[l]? = some (c.1, c.2) from el) with h | h | h
  · exact cand_left fc.1 (by omega)
  · exact cand_right fc.1 fc.2 h
  · obtain ⟨f, y, ff, ef, _⟩ := h
    have lt : f < z.coords.length := by
      obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp ef
      exact h
    have mem : f ∈ frees Γ n z := mem_frees.mpr ⟨lt, ff⟩
    have none : frees Γ n z = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (loose n z lz))
    rw [none] at mem
    exact nomatch mem

-- Cutting the exponents down
-- --------------------------

theorem squash_le (C x : Nat) (pos : 0 < P) : squash C P x ≤ C + P := by
  unfold squash
  have := Nat.mod_lt (x - C - 1) pos
  split <;> omega

theorem squash_alike (r C P : Nat) (n : Nat → Nat) :
    Alike r C P n (fun g => squash C P (n g)) ([] : List (Slot k)) [] := by
  refine alike_iff.mpr ⟨rfl, fun g _ => ?_⟩
  have gap : gapped C ((n g : Int) + 1) ((squash C P (n g) : Nat) + 1) ∧
      (n g : Int) % (P : Int) = ((squash C P (n g) : Nat) : Int) % (P : Int) := by
    unfold squash
    by_cases h : n g ≤ C
    · rw [ite_eq_left h]; exact ⟨.inl rfl, rfl⟩
    · rw [ite_eq_right h]
      refine ⟨.inr (.inl ⟨by omega, by omega⟩), ?_⟩
      rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.add_mod_mod,
        show C + 1 + (n g - C - 1) = n g by omega]
  have e : duo n (fun g => squash C P (n g)) g ([] : List (Slot k)) [] =
      [(-1, -1), ((n g : Int), ((squash C P (n g) : Nat) : Int))] := rfl
  rw [e]
  constructor
  · intro p hp q hq
    rcases List.mem_cons.mp hp with a | hp
    · rcases List.mem_cons.mp hq with b | hq
      · rw [a, b]; exact .inl rfl
      · rw [a, List.mem_singleton.mp hq]
        rcases gap.1 with x | x | x
        · exact .inl (by omega)
        · exact .inr (.inr ⟨by omega, by omega⟩)
        · exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [List.mem_singleton.mp hp]
      rcases List.mem_cons.mp hq with b | hq
      · rw [b]
        rcases gap.1 with x | x | x
        · exact .inl (by omega)
        · exact .inr (.inl ⟨by omega, by omega⟩)
        · exact .inr (.inr ⟨by omega, by omega⟩)
      · rw [List.mem_singleton.mp hq, Int.sub_self, Int.sub_self]; exact .inl rfl
  · intro p hp
    rcases List.mem_cons.mp hp with a | hp
    · rw [a]
    · rw [List.mem_singleton.mp hp]; exact gap.2

theorem Layer.floor (fr : Frame F T C P) (typed : A.Typed C P) (loose : A.Loose Γ 0)
    {ρ : Nat} (hW : F.width ≤ W)
    (hρ : T * (2 * (W * (k * Γ)) + k * (2 * 0 + 1) + 1) ^ k < ρ) (n : Nat → Nat) :
    A.word n = A.word
      (fun g => squash (recall k ρ (C, P)).1 (recall k ρ (C, P)).2 (n g)) := by
  apply List.ext_getElem?
  intro i
  by_cases lt : i < ρ
  · exact A.nth_typed fr typed ρ (squash_alike _ _ _ n) i lt
  · have a := A.bounded fr loose hW n
    have b := A.bounded fr loose hW
      (fun g => squash (recall k ρ (C, P)).1 (recall k ρ (C, P)).2 (n g))
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end
end Words.Drop
