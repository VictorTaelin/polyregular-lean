-- Two models side by side
-- =======================
-- The direct sum of two matrix algebras, on the disjoint union of the
-- index types, and of two models of the same words: the matrices sit in
-- two diagonal blocks and the color is the pair of the colors.
import Matrices

namespace Words.Cover

variable {A ι κ : Type}

theorem nodup_map {f : ι → κ} (inj : ∀ a b, f a = f b → a = b) {l : List ι}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun ne e => ne (inj _ _ e))

instance [Enum ι] [Enum κ] : Enum (ι ⊕ κ) where
  all := Enum.all.map .inl ++ Enum.all.map .inr
  mem
    | .inl i => List.mem_append_left _ (List.mem_map_of_mem (Enum.mem i))
    | .inr i => List.mem_append_right _ (List.mem_map_of_mem (Enum.mem i))
  nodup := List.nodup_append.mpr ⟨nodup_map (fun _ _ => Sum.inl.inj) Enum.nodup,
    nodup_map (fun _ _ => Sum.inr.inj) Enum.nodup, fun a ha b hb e => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      cases e⟩

theorem all_sum [Enum ι] [Enum κ] :
    (Enum.all : List (ι ⊕ κ)) = Enum.all.map .inl ++ Enum.all.map .inr := rfl

instance [Graded ι] [Graded κ] : Graded (ι ⊕ κ) where
  grade := Sum.elim Graded.grade Graded.grade
  height := max (Graded.height ι) (Graded.height κ)
  low
    | .inl i => Nat.lt_of_lt_of_le (Graded.low i) (Nat.le_max_left _ _)
    | .inr i => Nat.lt_of_lt_of_le (Graded.low i) (Nat.le_max_right _ _)

theorem grade_inl [Graded ι] [Graded κ] (i : ι) :
    Graded.grade (.inl i : ι ⊕ κ) = Graded.grade i := rfl

theorem grade_inr [Graded ι] [Graded κ] (i : κ) :
    Graded.grade (.inr i : ι ⊕ κ) = Graded.grade i := rfl

def join (x : Mat ι) (y : Mat κ) : Mat (ι ⊕ κ)
  | .inl i, .inl j => x i j
  | .inr i, .inr j => y i j
  | _, _ => 0

section
variable (x x' : Mat ι) (y y' : Mat κ)

theorem join_inl (i j : ι) : join x y (.inl i) (.inl j) = x i j := rfl
theorem join_inr (i j : κ) : join x y (.inr i) (.inr j) = y i j := rfl
theorem join_inl_inr (i : ι) (j : κ) : join x y (.inl i) (.inr j) = 0 := rfl
theorem join_inr_inl (i : κ) (j : ι) : join x y (.inr i) (.inl j) = 0 := rfl

theorem join_sub : join (x - x') (y - y') = join x y - join x' y' := by
  funext a b
  cases a <;> cases b
  · rfl
  · exact Rat.sub_self.symm
  · exact Rat.sub_self.symm
  · rfl

theorem join_mul [Enum ι] [Enum κ] :
    join (x * x') (y * y') = join x y * join x' y' := by
  funext a b
  rw [mul_apply, all_sum, sum_append, sum_map, sum_map]
  cases a <;> cases b <;>
    simp only [join_inl, join_inr, join_inl_inr, join_inr_inl, mul_apply, Rat.zero_mul,
      Rat.mul_zero, sum_zero, Rat.add_zero, Rat.zero_add]

theorem join_one [DecidableEq ι] [DecidableEq κ] :
    join (1 : Mat ι) (1 : Mat κ) = 1 := by
  funext a b
  cases a <;> cases b
  · exact ite_congr (propext ⟨congrArg _, Sum.inl.inj⟩) (fun _ => rfl) (fun _ => rfl)
  · exact ((one_apply _ _).trans (ite_eq_right nofun)).symm
  · exact ((one_apply _ _).trans (ite_eq_right nofun)).symm
  · exact ite_congr (propext ⟨congrArg _, Sum.inr.inj⟩) (fun _ => rfl) (fun _ => rfl)

theorem Up.join [Graded ι] [Graded κ] {r : Nat} {x : Mat ι} {y : Mat κ}
    (h : Up r x) (k : Up r y) : Up r (join x y)
  | .inl i, .inl j, ne => h i j ne
  | .inr i, .inr j, ne => k i j ne
  | .inl _, .inr _, ne => absurd rfl ne
  | .inr _, .inl _, ne => absurd rfl ne

end

-- Two numbers written in base n with a last digit each are equal exactly
-- when the digits and the rests are.
theorem pair_eq {a b c d n : Nat} (hb : b < n) (hd : d < n) :
    a * n + b = c * n + d ↔ a = c ∧ b = d := by
  refine ⟨fun e => ?_, fun ⟨p, q⟩ => by rw [p, q]⟩
  have q := congrArg (· / n) e
  simp only [Nat.add_comm (_ * n), Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hb),
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, Nat.zero_add] at q
  subst q
  exact ⟨rfl, Nat.add_left_cancel e⟩

variable [DecidableEq ι] [DecidableEq κ] [Enum ι] [Enum κ] [Graded ι] [Graded κ]

def Model.join (M : Model A ι) (N : Model A κ) : Model A (ι ⊕ κ) where
  J u := Words.Cover.join (M.J u) (N.J u)
  color u := M.color u * N.colors + N.color u
  colors := M.colors * N.colors
  unit := (congr (congrArg Words.Cover.join M.unit) N.unit).trans join_one
  mult u v := (congr (congrArg Words.Cover.join (M.mult u v)) (N.mult u v)).trans
    (join_mul _ _ _ _)
  up u := (M.up u).join (N.up u)
  few u := Nat.lt_of_lt_of_le
    (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (N.few u) _)
    (Nat.mul_le_mul_right _ (M.few u))
  left u v z e :=
    have ⟨a, b⟩ := (pair_eq (N.few u) (N.few v)).mp e
    (pair_eq (N.few _) (N.few _)).mpr ⟨M.left u v z a, N.left u v z b⟩
  right u v z e :=
    have ⟨a, b⟩ := (pair_eq (N.few u) (N.few v)).mp e
    (pair_eq (N.few _) (N.few _)).mpr ⟨M.right u v z a, N.right u v z b⟩
  same u v e :=
    have ⟨a, b⟩ := (pair_eq (N.few u) (N.few v)).mp e
    join_sub _ _ _ _ ▸ (M.same u v a).join (N.same u v b)

theorem Model.join_color (M : Model A ι) (N : Model A κ) (u v : List A) :
    (M.join N).color u = (M.join N).color v ↔
      M.color u = M.color v ∧ N.color u = N.color v :=
  pair_eq (N.few u) (N.few v)

end Words.Cover
