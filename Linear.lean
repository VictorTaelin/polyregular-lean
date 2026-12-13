-- Linear dependence
-- =================
-- Vectors are rational functions on a list of coordinates. A vector lies
-- in the span of a set, or some linear form kills the set and not the
-- vector. More vectors than coordinates are dependent: one of them is a
-- combination of the earlier ones. Hence the values of a finite family of
-- word functions, closed under appending a letter, are spanned by its
-- values at short words of the same color.
import Matrices

open scoped Classical

namespace Words.Cover

def Span {κ : Type} (K : List κ) (s : (κ → Rat) → Prop) (x : κ → Rat) : Prop :=
  ∃ l : List (Rat × (κ → Rat)), (∀ p ∈ l, s p.2) ∧
    ∀ k ∈ K, x k = sum l (fun p => p.1 * p.2 k)

variable {κ A : Type} {K : List κ} {s r : (κ → Rat) → Prop} {x : κ → Rat}

theorem Span.base (h : s x) : Span K s x :=
  ⟨[(1, x)], fun _ hp => List.mem_singleton.mp hp ▸ h,
    fun k _ => ((Rat.add_zero _).trans (Rat.one_mul (x k))).symm⟩

theorem Span.mono (sub : ∀ y, s y → r y) (h : Span K s x) : Span K r x :=
  let ⟨l, hl, e⟩ := h
  ⟨l, fun p hp => sub _ (hl p hp), e⟩

-- The span holds a vector of it plus a multiple of another.
theorem Span.add {y z : κ → Rat} (c : Rat) (hx : Span K s x) (hy : Span K s y)
    (e : ∀ k ∈ K, z k = x k + c * y k) : Span K s z := by
  obtain ⟨l, hl, el⟩ := hx
  obtain ⟨m, hm, em⟩ := hy
  refine ⟨l ++ m.map (fun p => (c * p.1, p.2)), fun p hp => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact hl p h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact hm q hq
  · rw [e k hk, el k hk, em k hk, sum_append, sum_map, ← sum_mul]
    exact congrArg _ (sum_congr fun q _ => (Rat.mul_assoc _ _ _).symm)

-- The span holds every combination of vectors of it, here the values of g.
theorem Span.comb {α : Type} {g : α → κ → Rat} (l : List (Rat × α))
    (sub : ∀ p ∈ l, Span K s (g p.2))
    (e : ∀ k ∈ K, x k = sum l (fun p => p.1 * g p.2 k)) : Span K s x := by
  induction l generalizing x with
  | nil => exact ⟨[], nofun, e⟩
  | cons p l ih =>
    refine (ih (fun q hq => sub q (List.mem_cons_of_mem _ hq)) (fun _ _ => rfl)).add p.1
      (sub p List.mem_cons_self) (fun k hk => ?_)
    rw [e k hk, sum, Rat.add_comm]

theorem Span.trans (sub : ∀ y, s y → Span K r y) (h : Span K s x) :
    Span K r x :=
  let ⟨l, hl, e⟩ := h
  Span.comb (g := fun y => y) l (fun p hp => sub _ (hl p hp)) e

-- A vector spanned by values of g is a combination of g at listed places.
theorem Span.lift {α : Type} {g : α → κ → Rat} {S : α → Prop}
    (h : Span K (fun y => ∃ v, S v ∧ y = g v) x) :
    ∃ l : List (Rat × α), (∀ p ∈ l, S p.2) ∧
      ∀ k ∈ K, x k = sum l (fun p => p.1 * g p.2 k) := by
  obtain ⟨l, hl, e⟩ := h
  induction l generalizing x with
  | nil => exact ⟨[], nofun, e⟩
  | cons p l ih =>
    obtain ⟨v, hv, ev⟩ := hl p List.mem_cons_self
    obtain ⟨m, hm, em⟩ := ih (x := fun k => sum l (fun q => q.1 * q.2 k))
      (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun _ _ => rfl)
    refine ⟨(p.1, v) :: m, fun q hq => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hv
      · exact hm q hq
    · rw [e k hk, sum, sum, ev]
      exact congrArg _ (em k hk)

-- Vectors that are zero at a coordinate stay combined there.
theorem Span.grow {k0 : κ} {L : List κ} (sub : ∀ k ∈ L, k = k0 ∨ k ∈ K)
    (zero : ∀ y, s y → y k0 = 0) (x0 : x k0 = 0) (h : Span K s x) : Span L s x := by
  obtain ⟨l, hl, e⟩ := h
  refine ⟨l, hl, fun k hk => ?_⟩
  rcases sub k hk with rfl | hk
  · exact x0.trans (sum_none fun p hp => by rw [zero p.2 (hl p hp), Rat.mul_zero]).symm
  · exact e k hk

-- The vector y less the multiple of b that makes it zero at k0.
def clear (k0 : κ) (b y : κ → Rat) : κ → Rat :=
  fun k => y k + -(y k0 / b k0) * b k

theorem clear_self {k0 : κ} {b : κ → Rat} (b0 : b k0 ≠ 0) (y : κ → Rat) :
    clear k0 b y k0 = 0 := by
  rw [clear, Rat.neg_mul, Rat.div_mul_cancel b0, Rat.add_neg_cancel]

-- A combination of cleared vectors gives one of the vectors and the pivot b.
theorem Span.pivot {k0 : κ} {b : κ → Rat} {L : List κ} (b0 : b k0 ≠ 0) (sb : s b)
    (sub : ∀ k ∈ L, k = k0 ∨ k ∈ K)
    (h : Span K (fun z => ∃ y, s y ∧ z = clear k0 b y) (clear k0 b x)) : Span L s x := by
  refine ((h.grow sub (fun z ⟨y, _, e⟩ => e ▸ clear_self b0 y) (clear_self b0 x)).trans
    ?_).add (x k0 / b k0) (Span.base sb) (fun k _ => ?_)
  · rintro z ⟨y, hy, rfl⟩
    exact (Span.base hy).add (-(y k0 / b k0)) (Span.base sb) (fun _ _ => rfl)
  · rw [clear, Rat.add_assoc, ← Rat.add_mul, Rat.neg_add_cancel, Rat.zero_mul, Rat.add_zero]

theorem mul_swap (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

-- A linear form on K extended by a value at a new coordinate.
theorem sum_ext {k0 : κ} (out : k0 ∉ K) (a : Rat) (c y : κ → Rat) :
    sum (k0 :: K) (fun k => (if k = k0 then a else c k) * y k) =
      a * y k0 + sum K (fun k => c k * y k) := by
  rw [sum, ite_eq_left rfl]
  exact congrArg _ (sum_congr fun k hk => by
    rw [ite_eq_right fun (e : k = k0) => out (e ▸ hk)])

-- Extended by the value that kills b, a form takes y as it took y cleared.
theorem sum_clear {k0 : κ} (out : k0 ∉ K) (b c y : κ → Rat) :
    sum (k0 :: K) (fun k =>
      (if k = k0 then -(sum K (fun k => c k * b k) / b k0) else c k) * y k) =
      sum K (fun k => c k * clear k0 b y k) := by
  have e : sum K (fun k => c k * clear k0 b y k) =
      sum K (fun k => c k * y k) + -(y k0 / b k0) * sum K (fun k => c k * b k) := by
    rw [← sum_mul, ← sum_add]
    exact sum_congr fun k _ => by rw [clear, Rat.mul_add, mul_swap]
  rw [sum_ext out, e]
  grind

-- A vector that every linear form killing the set kills is in its span.
theorem dual (K : List κ) (nodup : K.Nodup) (s : (κ → Rat) → Prop) (x : κ → Rat)
    (kill : ∀ c : κ → Rat, (∀ y, s y → sum K (fun k => c k * y k) = 0) →
      sum K (fun k => c k * x k) = 0) : Span K s x := by
  induction K generalizing s x with
  | nil => exact ⟨[], nofun, nofun⟩
  | cons k0 K ih =>
    obtain ⟨out, rest⟩ := List.nodup_cons.mp nodup
    by_cases hb : ∃ b, s b ∧ b k0 ≠ 0
    · obtain ⟨b, sb, b0⟩ := hb
      refine Span.pivot b0 sb (fun _ => List.mem_cons.mp) (ih rest _ _ fun c hc => ?_)
      rw [← sum_clear out]
      exact kill _ fun y hy => (sum_clear out b c y).trans (hc _ ⟨y, hy, rfl⟩)
    · have zero : ∀ y, s y → y k0 = 0 := fun y hy =>
        Classical.byContradiction fun ne => hb ⟨y, hy, ne⟩
      have x0 := kill (fun k => if k = k0 then 1 else 0) fun y hy => by
        rw [sum_ext out, sum_mul, Rat.zero_mul, Rat.add_zero, Rat.one_mul]
        exact zero y hy
      rw [sum_ext out, sum_mul, Rat.zero_mul, Rat.add_zero, Rat.one_mul] at x0
      refine Span.grow (fun _ => List.mem_cons.mp) zero x0 (ih rest s x fun c hc => ?_)
      have h := kill (fun k => if k = k0 then 0 else c k) fun y hy => by
        rw [sum_ext out, Rat.zero_mul, Rat.zero_add]
        exact hc y hy
      rwa [sum_ext out, Rat.zero_mul, Rat.zero_add] at h

-- Among more values of g than coordinates one is spanned by those before it.
theorem dependent_map {α : Type} (g : α → κ → Rat) (ws : List α) (K : List κ)
    (many : K.length < ws.length) :
    ∃ pre w post, ws = pre ++ w :: post ∧
      Span K (fun y => ∃ v, v ∈ pre ∧ y = g v) (g w) := by
  induction ws generalizing K g with
  | nil => exact absurd many (Nat.not_lt_zero _)
  | cons w ws ih =>
    by_cases h : ∀ k ∈ K, g w k = 0
    · exact ⟨[], w, ws, rfl, [], nofun, h⟩
    · obtain ⟨k0, hk⟩ := Classical.not_forall.mp h
      obtain ⟨mem, b0⟩ := not_imp.mp hk
      obtain ⟨K1, K2, rfl⟩ := List.append_of_mem mem
      obtain ⟨pre, v, post, e, hs⟩ := ih (fun u => clear k0 (g w) (g u)) (K1 ++ K2) (by
        simp only [List.length_append, List.length_cons] at many ⊢; omega)
      refine ⟨w :: pre, v, post, congrArg (w :: ·) e,
        Span.pivot b0 ⟨w, List.mem_cons_self, rfl⟩ (fun k hk => ?_) (hs.mono
          fun z ⟨u, hu, ez⟩ => ⟨g u, ⟨u, List.mem_cons_of_mem _ hu, rfl⟩, ez⟩)⟩
      simp only [List.mem_append, List.mem_cons] at hk ⊢
      exact or_left_comm.mp hk

-- Among more vectors than coordinates one is spanned by those before it.
theorem dependent (K : List κ) (vs : List (κ → Rat)) (many : K.length < vs.length) :
    ∃ pre x post, vs = pre ++ x :: post ∧ Span K (fun y => y ∈ pre) x :=
  let ⟨pre, x, post, e, h⟩ := dependent_map (fun v => v) vs K many
  ⟨pre, x, post, e, h.mono fun _ ⟨_, hv, ev⟩ => ev ▸ hv⟩

-- More than n * m places in fewer than m colors: a color has more than n.
theorem crowd {α : Type} (f : α → Nat) (n m : Nat) (l : List α)
    (few : ∀ x ∈ l, f x < m) (many : n * m < l.length) :
    ∃ c, n < (l.filter (fun x => f x == c)).length := by
  induction m generalizing l with
  | zero =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos many
    exact absurd (few x hx) (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases h : n < (l.filter (fun x => f x == m)).length
    · exact ⟨m, h⟩
    · have split := List.length_eq_countP_add_countP (fun x => f x == m) (l := l)
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at split
      obtain ⟨c, hc⟩ := ih (l.filter fun x => decide ¬(f x == m) = true) (fun x hx => by
        have ⟨a, b⟩ := List.mem_filter.mp hx
        have := few x a
        simp only [beq_iff_eq, decide_eq_true_eq] at b
        omega) (by rw [Nat.mul_succ] at many; omega)
      exact ⟨c, Nat.lt_of_lt_of_le hc (List.filter_sublist.filter _).length_le⟩

-- A combination of values of φ stays one when a word is appended to all.
theorem span_push {φ : List A → κ → Rat}
    (step : ∀ a, ∀ k ∈ K, ∃ c : κ → Rat,
      ∀ u, φ (u ++ [a]) k = sum K (fun j => c j * φ u j))
    {α : Type} (l : List (Rat × α)) (z : List A) : ∀ (w : α → List A) (v : List A),
    (∀ k ∈ K, φ v k = sum l (fun p => p.1 * φ (w p.2) k)) →
    ∀ k ∈ K, φ (v ++ z) k = sum l (fun p => p.1 * φ (w p.2 ++ z) k) := by
  induction z with
  | nil => intro w v e; simpa only [List.append_nil] using e
  | cons a z ih =>
    intro w v e
    have h := ih (fun i => w i ++ [a]) (v ++ [a]) fun k hk => by
      obtain ⟨c, hc⟩ := step a k hk
      refine (hc v).trans ((sum_congr fun j hj => ?_).trans
        ((sum_swap K l fun j p => c j * (p.1 * φ (w p.2) j)).trans (sum_congr fun p _ => ?_)))
      · rw [e j hj]; exact (sum_mul _ _ _).symm
      · rw [hc, ← sum_mul]; exact sum_congr fun j _ => mul_swap _ _ _
    simpa only [List.append_assoc, List.singleton_append] using h

-- φ gives each word a vector; appending a letter acts linearly on it.
theorem short_span (K : List κ) (φ : List A → κ → Rat) (color : List A → Nat)
    (m : Nat) (few : ∀ u, color u < m)
    (right : ∀ u v z, color u = color v → color (u ++ z) = color (v ++ z))
    (step : ∀ a, ∀ k ∈ K, ∃ c : κ → Rat,
      ∀ u, φ (u ++ [a]) k = sum K (fun j => c j * φ u j))
    (u : List A) :
    Span K (fun x => ∃ v, v.length ≤ K.length * m ∧ color v = color u ∧ x = φ v)
      (φ u) := by
  induction u using (InvImage.wf List.length Nat.lt_wfRel.wf).induction with
  | h u ih =>
    by_cases short : u.length ≤ K.length * m
    · exact Span.base ⟨u, short, rfl, rfl⟩
    obtain ⟨c, many⟩ := crowd (fun i => color (u.take i)) K.length m
      (List.range (K.length * m + 1)) (fun i _ => few _)
      (by rw [List.length_range]; exact Nat.lt_succ_self _)
    obtain ⟨pre, i, post, e, sp⟩ := dependent_map (fun i => φ (u.take i)) _ K many
    have sorted : (pre ++ i :: post).Pairwise (· < ·) :=
      e ▸ List.pairwise_lt_range.filter _
    have mem : ∀ j ∈ pre ++ i :: post, j ≤ K.length * m ∧ color (u.take j) = c := by
      intro j hj
      rw [← e, List.mem_filter, List.mem_range, beq_iff_eq] at hj
      exact ⟨Nat.le_of_lt_succ hj.1, hj.2⟩
    obtain ⟨l, hl, el⟩ := sp.lift
    have key := span_push step l (u.drop i) (fun j => u.take j) (u.take i) el
    rw [List.take_append_drop] at key
    refine Span.comb (g := fun j => φ (u.take j ++ u.drop i)) l (fun p hp => ?_) key
    have lt := (List.pairwise_append.mp sorted).2.2 p.2 (hl p hp) i List.mem_cons_self
    have hi := mem i (List.mem_append_right _ List.mem_cons_self)
    have col := right _ _ (u.drop i)
      ((mem p.2 (List.mem_append_left _ (hl p hp))).2.trans hi.2.symm)
    rw [List.take_append_drop] at col
    have small := ih (u.take p.2 ++ u.drop i) (by
      show (u.take p.2 ++ u.drop i).length < u.length
      simp only [List.length_append, List.length_take, List.length_drop]; omega)
    rwa [col] at small

end Words.Cover
