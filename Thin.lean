-- Thinning a word
-- ===============
-- A place of a word is dead when the letters before it repeat with a small
-- period b and its own letter goes on with that period. Thinning drops the
-- dead places and tags every kept letter with its index and the length of
-- the word, both modulo q. The kept letters with exact indices and the
-- length give the word back, so two different words of length below 4^e
-- are told apart by some q between e+1 and 2e+1.
import Sieve

namespace Words.Drop

variable {α : Type}

def bk (v : List α) (i j : Nat) : Option α :=
  if j ≤ i then v[i - j]? else none

def Dead (R : Nat) (v : List α) (i : Nat) : Prop :=
  ∃ b, 1 ≤ b ∧ b ≤ R ∧ ∀ j, j ≤ 2 * R → bk v i j = bk v i (j + b)

open Classical in
noncomputable def thin (R q : Nat) (v : List α) : List (α × Nat × Nat) :=
  (v.zipIdx.filter (fun ai => decide (¬Dead R v ai.2))).map
    (fun ai => (ai.1, ai.2 % q, v.length % q))

theorem dead_congr (R : Nat) (v w : List α) (i i' : Nat)
    (same : ∀ j, j ≤ 3 * R → bk v i j = bk w i' j) :
    Dead R v i ↔ Dead R w i' :=
  ⟨fun ⟨b, h1, h2, h⟩ => ⟨b, h1, h2, fun j hj =>
      (same j (by omega)).symm.trans ((h j hj).trans (same (j + b) (by omega)))⟩,
   fun ⟨b, h1, h2, h⟩ => ⟨b, h1, h2, fun j hj =>
      (same j (by omega)).trans ((h j hj).trans (same (j + b) (by omega)).symm)⟩⟩

theorem thin_length (R q : Nat) (v : List α) :
    (thin R q v).length ≤ v.length := by
  unfold thin
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_zipIdx)

-- The kept places of a word: each letter that is not dead, with its index.
open Classical in
private noncomputable def kept (R : Nat) (v : List α) : List (α × Nat) :=
  v.zipIdx.filter (fun ai => decide (¬Dead R v ai.2))

open Classical in
private theorem kept_mem (R : Nat) (v : List α) (a : α) (i : Nat) :
    (a, i) ∈ kept R v ↔ v[i]? = some a ∧ ¬Dead R v i := by
  unfold kept
  rw [List.mem_filter, List.mk_mem_zipIdx_iff_getElem?, decide_eq_true_eq]

private theorem bk_zero (v : List α) (i : Nat) : bk v i 0 = v[i]? :=
  ite_eq_left (Nat.zero_le i)

-- The first place is never dead: nothing lies before it.
private theorem dead_zero (R : Nat) (v : List α) (a : α) (h : v[0]? = some a) : ¬Dead R v 0 :=
  fun ⟨b, h1, _, d⟩ => by
    have t := d 0 (Nat.zero_le _)
    rw [bk_zero, h] at t
    unfold bk at t
    rw [ite_eq_right (by omega)] at t
    exact nomatch t

private theorem kept_nil (R : Nat) (v : List α) (h : kept R v = []) : v = [] := by
  cases v with
  | nil => rfl
  | cons a t =>
    have m := (kept_mem R (a :: t) a 0).mpr ⟨rfl, dead_zero R (a :: t) a rfl⟩
    rw [h] at m
    exact nomatch m

-- Two numbers below 4^e that agree modulo every q from e+1 to 2e+1 are equal.
private theorem near (e i j : Nat) (hj : j < 4 ^ e) (le : i ≤ j)
    (all : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 → i % q = j % q) : i = j := by
  have := sieve e (j - i) (fun q h1 h2 =>
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (all q h1 h2).symm)) (by omega)
  omega

private theorem same_mod (e i j : Nat) (hi : i < 4 ^ e) (hj : j < 4 ^ e)
    (all : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 → i % q = j % q) : i = j :=
  (Nat.le_total i j).elim (fun le => near e i j hj le all)
    (fun le => (near e j i hi le (fun q a b => (all q a b).symm)).symm)

-- Equal thinnings for every q give the same kept place at each position,
-- and the same length as soon as one place is kept.
private theorem kept_at (R e : Nat) (v w : List α) (hv : v.length < 4 ^ e) (hw : w.length < 4 ^ e)
    (same : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 → thin R q v = thin R q w) (p : Nat) :
    (kept R v)[p]? = (kept R w)[p]? ∧ ((kept R v)[p]? ≠ none → v.length = w.length) := by
  have h : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 →
      (kept R v)[p]?.map (fun ai => (ai.1, ai.2 % q, v.length % q))
        = (kept R w)[p]?.map (fun ai => (ai.1, ai.2 % q, w.length % q)) := fun q a b => by
    rw [← List.getElem?_map, ← List.getElem?_map]
    exact congrArg (·[p]?) (same q a b)
  have h0 := h (e + 1) (Nat.le_refl _) (by omega)
  cases hx : (kept R v)[p]? with
  | none => cases hy : (kept R w)[p]? with
    | none => exact ⟨rfl, fun n => (n rfl).elim⟩
    | some y => rw [hx, hy] at h0; exact nomatch h0
  | some x => cases hy : (kept R w)[p]? with
    | none => rw [hx, hy] at h0; exact nomatch h0
    | some y =>
      obtain ⟨a, i⟩ := x
      obtain ⟨b, j⟩ := y
      have g : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 →
          a = b ∧ i % q = j % q ∧ v.length % q = w.length % q := fun q h1 h2 => by
        have t := h q h1 h2
        rw [hx, hy] at t
        have s := Prod.mk.inj (Option.some.inj t)
        exact ⟨s.1, (Prod.mk.inj s.2).1, (Prod.mk.inj s.2).2⟩
      have li := (List.getElem?_eq_some_iff.mp ((kept_mem R v a i).mp (List.mem_of_getElem? hx)).1).1
      have lj := (List.getElem?_eq_some_iff.mp ((kept_mem R w b j).mp (List.mem_of_getElem? hy)).1).1
      have ab := (g (e + 1) (Nat.le_refl _) (by omega)).1
      have ij := same_mod e i j (by omega) (by omega) (fun q h1 h2 => (g q h1 h2).2.1)
      exact ⟨by rw [ab, ij], fun _ => same_mod e _ _ hv hw (fun q h1 h2 => (g q h1 h2).2.2)⟩

-- Same kept places and same length: the words agree at every index. A place
-- dead in both words repeats the letters before it, which already agree.
private theorem agree (R : Nat) (v w : List α) (hK : kept R v = kept R w)
    (len : v.length = w.length) : ∀ i : Nat, v[i]? = w[i]? := fun i =>
  Nat.strongRecOn i fun i ih => by
    by_cases lt : i < v.length
    · have hx : v[i]? = some v[i] := List.getElem?_eq_getElem lt
      have hy : w[i]? = some w[i] := List.getElem?_eq_getElem (len ▸ lt)
      by_cases dv : Dead R v i
      · by_cases dw : Dead R w i
        · obtain ⟨b0, p0, q0, h0⟩ := dv
          obtain ⟨b1, p1, q1, h1⟩ := dw
          have E : ∀ j, 1 ≤ j → bk v i j = bk w i j := fun j hj => by
            unfold bk
            by_cases c : j ≤ i
            · rw [ite_eq_left c, ite_eq_left c]; exact ih (i - j) (by omega)
            · rw [ite_eq_right c, ite_eq_right c]
          calc v[i]? = bk v i 0 := (bk_zero v i).symm
            _ = bk v i (0 + b0) := h0 0 (Nat.zero_le _)
            _ = bk w i (0 + b0) := E _ (by omega)
            _ = bk w i (b0 + b1) := by rw [Nat.zero_add]; exact h1 b0 (by omega)
            _ = bk v i (b1 + b0) := by rw [Nat.add_comm]; exact (E _ (by omega)).symm
            _ = bk v i b1 := (h0 b1 (by omega)).symm
            _ = bk w i b1 := E _ p1
            _ = bk w i (0 + b1) := by rw [Nat.zero_add]
            _ = bk w i 0 := (h1 0 (Nat.zero_le _)).symm
            _ = w[i]? := bk_zero w i
        · exact (((kept_mem R v _ i).mp (hK ▸ (kept_mem R w _ i).mpr ⟨hy, dw⟩)).2 dv).elim
      · exact hx.trans ((kept_mem R w _ i).mp (hK ▸ (kept_mem R v _ i).mpr ⟨hx, dv⟩)).1.symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem thin_eq (R e : Nat) (v w : List α) (hv : v.length < 4 ^ e) (hw : w.length < 4 ^ e)
    (same : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 → thin R q v = thin R q w) : v = w := by
  have ka := kept_at R e v w hv hw same
  have hK : kept R v = kept R w := List.ext_getElem? (fun p => (ka p).1)
  cases hx : (kept R v)[0]? with
  | none =>
    have nv : kept R v = [] := List.eq_nil_of_length_eq_zero
      (by have := List.getElem?_eq_none_iff.mp hx; omega)
    rw [kept_nil R v nv, kept_nil R w (hK ▸ nv)]
  | some x =>
    exact List.ext_getElem? (agree R v w hK ((ka 0).2 (by rw [hx]; exact nofun)))

theorem thin_sep (R e : Nat) (v w : List α) (hv : v.length < 4 ^ e)
    (hw : w.length < 4 ^ e) (ne : v ≠ w) :
    ∃ q, e + 1 ≤ q ∧ q ≤ 2 * e + 1 ∧ thin R q v ≠ thin R q w :=
  Classical.byContradiction fun h =>
    ne (thin_eq R e v w hv hw fun q h1 h2 =>
      Classical.byContradiction fun n => h ⟨q, h1, h2, n⟩)

end Words.Drop
