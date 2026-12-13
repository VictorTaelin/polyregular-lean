-- Finitely many templates suffice
-- ===============================
-- Two interpretations that differ on some word differ on a member of a
-- template of bounded size, all of whose loops are loops of both readers.
-- The two readers give one model, their transfer matrices side by side.
-- A difference of the outputs is a difference of two tallies, which the
-- readers compute as values of their schemes. A combination of such values
-- that vanishes on the words made of a few known words, with single
-- letters between them, vanishes everywhere, because the known words are
-- dense; and those words are members of bounded templates.
import Template
import Shapes
import Quiet
import Starts
import Joint

namespace Words

namespace Cover

variable {A B σ κ : Type}

theorem Scheme.value_neg (S : Scheme A σ) (X : List (Rat × σ)) (w : List A) :
    S.value (X.map (fun p => (-p.1, p.2))) w = - S.value X w := by
  unfold Scheme.value
  rw [sum_map]
  induction X with
  | nil => exact Rat.neg_zero.symm
  | cons p X ih => rw [sum, sum, ih]; grind

theorem Span.words {K : List κ} {H : List A → Prop} {φ : List A → κ → Rat}
    {x : κ → Rat} (h : Span K (fun y => ∃ z, H z ∧ y = φ z) x) :
    ∃ l : List (Rat × List A), (∀ p ∈ l, H p.2) ∧
      ∀ k ∈ K, x k = sum l (fun p => p.1 * φ p.2 k) := by
  obtain ⟨l, mem, eq⟩ := h
  suffices words : ∃ m : List (Rat × List A), (∀ p ∈ m, H p.2) ∧
      ∀ k, sum l (fun p => p.1 * p.2 k) = sum m (fun p => p.1 * φ p.2 k) by
    obtain ⟨m, hm, e⟩ := words
    exact ⟨m, hm, fun k hk => (eq k hk).trans (e k)⟩
  clear eq
  induction l with
  | nil => exact ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩⟩
  | cons p l ih =>
    obtain ⟨m, hm, e⟩ := ih (fun q hq => mem q (List.mem_cons_of_mem p hq))
    obtain ⟨z, hz, pz⟩ := mem p List.mem_cons_self
    refine ⟨(p.1, z) :: m, ?_, fun k => ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · exact hz
      · exact hm q h
    · rw [sum, sum, e k, pz]

theorem loop_of_code (R : DFA A B) (y : List A)
    (h : R.profile.run (y ++ y) = R.profile.run y) : R.Loop y :=
  fun q lt => R.code_inj (y ++ y) y R.count (Nat.le_refl _) h q lt

end Cover

open Cover

variable {A B : Type} {d e : Nat}

def reach (cT cU a d e : Nat) : Nat :=
  let big := max d e
  let cells := (big + 1) * cT * 2 ^ big + (big + 1) * cU * 2 ^ big
  let colors := (cT + 1) ^ cT * (cU + 1) ^ cU
  let limit := (geom (cells * cells) (big + 1) + 1) * colors
  let cost := geom a (limit + 1) * (2 * ((big + 1) * colors) + limit + 1) + 2
  ((big + 1) * ramsey colors (2 * (big + 1) + 4) + big) * cost

theorem reduce (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (T : Interpretation A B d) (U : Interpretation A B e) (t : Nat)
    (tT : T.Tagged t) (tU : U.Tagged t) (w : List A)
    (diff : T.run w ≠ U.run w) :
    ∃ (τ : Template A) (n : Nat → Nat),
      τ.size ≤ reach T.reader.count U.reader.count alphabet.length d e ∧
      τ.Loops T.reader ∧ τ.Loops U.reader ∧
      T.run (τ.word n) ≠ U.run (τ.word n) := by
  obtain ⟨rs, c, ne⟩ := tally_apart _ _ diff
  let D := max d e
  let M := (reader_model T.reader D).join (reader_model U.reader D)
  let S := (anchor T.reader D t d c rs).join (anchor U.reader D t e c rs)
  let X : List (Rat × (Spot T.reader D ⊕ Spot U.reader D)) :=
    (starts T.reader D t d).map (fun p => (p.1, .inl p.2)) ++
      ((starts U.reader D t e).map (fun p => (-p.1, p.2))).map (fun p => (p.1, .inr p.2))
  have value (z : List A) : S.value X z = tally rs c (T.run z) - tally rs c (U.run z) := by
    rw [census_run T t tT, census_run U t tU,
      census_value T.reader t c rs (Nat.le_max_left d e),
      census_value U.reader t c rs (Nat.le_max_right d e), Rat.sub_eq_add_neg,
      ← Scheme.value_neg]
    exact Scheme.join_value _ _ _ _ z
  let K := tuples (pairs : List ((Cell T.reader.count D ⊕ Cell U.reader.count D) ×
    (Cell T.reader.count D ⊕ Cell U.reader.count D))) (rs.length + 1)
  let f : List ((Cell T.reader.count D ⊕ Cell U.reader.count D) ×
      (Cell T.reader.count D ⊕ Cell U.reader.count D)) → List A → Rat :=
    fun k z => mono k (M.J z)
  have poly (s : Spot T.reader D ⊕ Spot U.reader D) (z : List A) :
      ∃ cf : _ → Rat, ∀ v, S.val (S.quiet s v) z = sum K (fun k => cf k * f k v) := by
    cases s with
    | inl s => exact anchor_poly (J := M.J) Sum.inl (fun _ _ _ => rfl) t d c rs s z
    | inr s => exact anchor_poly (J := M.J) Sum.inr (fun _ _ _ => rfl) t e c rs s z
  have dens (u : List A) (a : A) (_ : M.Known alphabet u) :
      ∃ l : List (Rat × List A), (∀ p ∈ l, M.Known alphabet p.2) ∧
        ∀ k ∈ K, f k (u ++ [a]) = sum l (fun p => p.1 * f k p.2) := by
    refine Span.words (φ := fun z k => f k z) (dual K (tuples_nodup pairs_nodup _)
      (fun y => ∃ z, M.Known alphabet z ∧ y = fun k => f k z) (fun k => f k (u ++ [a]))
      (fun cf zero => ?_))
    exact M.dense alphabet all (u ++ [a]) (fun x => sum K (fun k => cf k * mono k x))
      (Form.pol ⟨cf, fun _ => rfl⟩) (fun y ⟨z, kz, e⟩ => by
        rw [e]; exact zero _ ⟨z, kz, rfl⟩)
  have small : ∀ p ∈ X, S.rank p.2 ≤ max d e := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact Nat.le_trans (starts_rank T.reader D t d c rs q hq) (Nat.le_max_left d e)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact Nat.le_trans (starts_rank U.reader D t e c rs r hr) (Nat.le_max_right d e)
  obtain ⟨z, rz, vz⟩ : ∃ z, Reach (M.Known alphabet) (max d e) z ∧ S.value X z ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply ne
    have zero := S.correct (M.Known alphabet) K f (M.known_nil alphabet) poly dens
      (max d e) X small
      (fun z rz => Classical.byContradiction (fun h => no ⟨z, rz, h⟩)) w
    rw [value] at zero
    grind
  obtain ⟨τ, len, tame, n, rfl⟩ := M.reached alphabet _ z rz
  have loops := tame.loops (alphabet := alphabet)
  refine ⟨⟨[], τ.flatMap (M.lay alphabet)⟩, n, ?_, ?_, ?_, ?_⟩
  · have height : Graded.height (Cell T.reader.count D ⊕ Cell U.reader.count D) = D + 1 :=
      Nat.max_self _
    have cells : (Enum.all : List (Cell T.reader.count D ⊕ Cell U.reader.count D)).length =
        (D + 1) * T.reader.count * 2 ^ D + (D + 1) * U.reader.count * 2 ^ D := by
      rw [all_sum, List.length_append, List.length_map, List.length_map, cells_length,
        cells_length]
    have limit : M.limit = (geom (((D + 1) * T.reader.count * 2 ^ D +
        (D + 1) * U.reader.count * 2 ^ D) * ((D + 1) * T.reader.count * 2 ^ D +
        (D + 1) * U.reader.count * 2 ^ D)) (D + 1) + 1) *
        ((T.reader.count + 1) ^ T.reader.count * (U.reader.count + 1) ^ U.reader.count) := by
      unfold Model.limit
      rw [monos_count, height, cells]
      rfl
    have bound := Nat.le_trans (tame.span (alphabet := alphabet))
      (Nat.mul_le_mul_right (M.cost alphabet.length) len)
    unfold Model.cost Model.width at bound
    rw [limit, height] at bound
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) bound
  · intro p hp
    exact loop_of_code _ _ ((Model.join_color _ _ _ _).mp (loops p hp)).1
  · intro p hp
    exact loop_of_code _ _ ((Model.join_color _ _ _ _).mp (loops p hp)).2
  · intro eq
    apply vz
    rw [value]
    change tally rs c (T.run (unroll _ n)) - tally rs c (U.run (unroll _ n)) = 0
    have same : T.run (unroll (τ.flatMap (M.lay alphabet)) n) =
        U.run (unroll (τ.flatMap (M.lay alphabet)) n) := eq
    rw [same, Rat.sub_self]

end Words
