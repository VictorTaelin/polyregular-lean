-- Short words span the charts
-- ===========================
-- Sandwich the matrix of a word u between two copies of a fixed matrix c
-- and apply a series around p. Each entry of the result is a polynomial of
-- degree below the height in the entries of the matrix of u, so a fixed
-- combination of the monomials of fewer than height entries. Those
-- monomials are closed under appending a letter. Hence the series of every
-- word is a combination of the series of short words of the same color.
import Forms
import Linear
import Chart

namespace Words.Cover

section
variable {ι : Type} [Enum ι] {n m : Nat} {f g : Mat ι → Rat}

-- Deg n g: g is a sum of forms, one of each degree below n.
def Deg : Nat → (Mat ι → Rat) → Prop
  | 0, g => ∀ x, g x = 0
  | n+1, g => ∃ f e, Deg n f ∧ Form n e ∧ ∀ x, g x = f x + e x

theorem Deg.congr (h : Deg n f) (e : ∀ x, g x = f x) : Deg n g :=
  funext e ▸ h

theorem Deg.up (h : Deg n g) (le : n ≤ m) : Deg m g := by
  induction le with
  | refl => exact h
  | step _ ih =>
    exact ⟨g, fun _ => 0, ih,
      ⟨fun _ => 0, fun _ => (sum_none fun _ _ => Rat.zero_mul _).symm⟩,
      fun _ => (Rat.add_zero _).symm⟩

theorem Deg.zero (n : Nat) : Deg n (fun _ : Mat ι => 0) :=
  Deg.up (n := 0) (fun _ => rfl) (Nat.zero_le n)

theorem Deg.form (h : Form n g) : Deg (n+1) g :=
  ⟨_, g, Deg.zero n, h, fun _ => (Rat.zero_add _).symm⟩

theorem Deg.add (h : Deg n f) (k : Deg n g) : Deg n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x => by simp only [h x, k x, Rat.add_zero]
  | succ n ih =>
    obtain ⟨f', a, hf, ha, hx⟩ := h
    obtain ⟨g', b, kg, kb, kx⟩ := k
    exact ⟨_, _, ih hf kg, ha.add kb, fun x => by simp only [hx, kx]; grind⟩

theorem Deg.smul (a : Rat) (h : Deg n g) : Deg n (fun x => a * g x) := by
  induction n generalizing g with
  | zero => exact fun x => by simp only [h x, Rat.mul_zero]
  | succ n ih =>
    obtain ⟨f, e, hf, he, hx⟩ := h
    exact ⟨_, _, ih hf, he.smul a, fun x => by simp only [hx, Rat.mul_add]⟩

-- One factor is homogeneous, so the pieces only shift by one degree.
theorem Deg.mul (h : Deg n f) (k : Form 1 g) :
    Deg (n+1) (fun x => f x * g x) := by
  induction n generalizing f with
  | zero => exact (Deg.zero 1).congr fun x => by simp only [h x, Rat.zero_mul]
  | succ n ih =>
    obtain ⟨f', e, hf, he, hx⟩ := h
    exact ⟨_, _, ih hf, he.mul k, fun x => by simp only [hx, Rat.add_mul]⟩

theorem tuples_short {k : List (ι × ι)}
    (h : k ∈ (List.range n).flatMap (tuples pairs)) : k.length < n := by
  obtain ⟨m, hm, km⟩ := List.mem_flatMap.mp h
  exact tuples_length km ▸ List.mem_range.mp hm

-- A sum of forms of the degrees below n combines the monomials of fewer
-- than n entries: the coefficient of a monomial is read at its length.
theorem Deg.span (h : Deg n g) : ∃ c : List (ι × ι) → Rat, ∀ x,
    g x = sum ((List.range n).flatMap (tuples pairs)) (fun k => c k * mono k x) := by
  induction n generalizing g with
  | zero => exact ⟨fun _ => 0, h⟩
  | succ n ih =>
    obtain ⟨f, e, hf, ⟨b, he⟩, hx⟩ := h
    obtain ⟨a, ha⟩ := ih hf
    refine ⟨fun k => if k.length < n then a k else b k, fun x => ?_⟩
    rw [hx, ha, he, List.range_succ, List.flatMap_append, sum_append,
      List.flatMap_singleton]
    congr 1 <;> apply sum_congr <;> intro k hk <;> dsimp only
    · rw [ite_eq_left (tuples_short hk)]
    · rw [ite_eq_right (fun lt => absurd (tuples_length hk) (Nat.ne_of_lt lt))]

theorem Deg.sum {μ : Type} (l : List μ) (F : μ → Mat ι → Rat)
    (h : ∀ k ∈ l, Deg n (F k)) : Deg n (fun x => sum l (fun k => F k x)) := by
  induction l with
  | nil => exact Deg.zero n
  | cons k ks ih =>
    exact (h k List.mem_cons_self).add
      (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

variable [DecidableEq ι]

theorem pow_deg (c p : Mat ι) (n : Nat) (i j : ι) :
    Deg (n+1) (fun x => ((c * x * c - p) ^ n : Mat ι) i j) := by
  induction n generalizing j with
  | zero => exact Deg.form (Form.const ((1 : Mat ι) i j))
  | succ n ih =>
    refine Deg.sum Enum.all (fun k x =>
      ((c * x * c - p) ^ n : Mat ι) i k * ((c * x * c) k j - p k j)) (fun k _ => ?_)
    have a := (ih k).mul (Form.left c (Form.right c (Form.entry k j)))
    have b := ((ih k).smul (- p k j)).up (Nat.le_succ _)
    exact (a.add b).congr fun x => by grind

theorem ser_deg (co : Nat → Rat) (c p : Mat ι) (n : Nat) (i j : ι) :
    Deg n (fun x => ser co (c * x * c - p) n i j) := by
  induction n with
  | zero => exact fun _ => zero_apply i j
  | succ n ih =>
    exact (ih.up (Nat.le_succ n)).add ((pow_deg c p n i j).smul (co n))

end

-- Vectors named by witnesses give matrices named by the same witnesses,
-- with every pair of functionals that agree on the witnesses.
theorem carry {α β γ : Type} (f : α → β) (g : α → γ) (r t : α → Prop)
    (l : List (Rat × β)) (h : ∀ q ∈ l, ∃ v, r v ∧ t v ∧ q.2 = f v) :
    ∃ m : List (Rat × γ), (∀ q ∈ m, ∃ v, r v ∧ t v ∧ q.2 = g v) ∧
      ∀ (a : β → Rat) (b : γ → Rat), (∀ v, b (g v) = a (f v)) →
        sum m (fun q => q.1 * b q.2) = sum l (fun q => q.1 * a q.2) := by
  induction l with
  | nil => exact ⟨[], fun _ hq => (List.not_mem_nil hq).elim, fun _ _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨v, rv, tv, qv⟩ := h q List.mem_cons_self
    obtain ⟨m, hm, eq⟩ := ih (fun s hs => h s (List.mem_cons_of_mem q hs))
    refine ⟨(q.1, g v) :: m, fun s hs => ?_, fun a b ab => ?_⟩
    · rcases List.mem_cons.mp hs with e | hs
      · exact ⟨v, rv, tv, e ▸ rfl⟩
      · exact hm s hs
    · rw [sum, sum, eq a b ab, ab v, qv]

variable {A ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

def monos (ι : Type) [Enum ι] [Graded ι] : List (List (ι × ι)) :=
  (List.range (Graded.height ι)).flatMap (tuples pairs)

theorem monos_step (b : Mat ι) {k : List (ι × ι)} (mem : k ∈ monos ι) :
    ∃ c : List (ι × ι) → Rat,
      ∀ x, mono k (x * b) = sum (monos ι) (fun j => c j * mono j x) :=
  ((Deg.form (Form.right b (Form.mono k))).up (tuples_short mem)).span

theorem series_span (co : Nat → Rat) (c p : Mat ι) (i j : ι) :
    ∃ a : List (ι × ι) → Rat, ∀ x,
      series co p (c * x * c) i j = sum (monos ι) (fun k => a k * mono k x) :=
  (ser_deg co c p (Graded.height ι) i j).span

theorem spanned (M : Model A ι) (co : Nat → Rat) (c p : Mat ι) (u : List A) :
    Lin (fun l => ∃ v, v.length ≤ (monos ι).length * M.colors ∧
        M.color v = M.color u ∧ l = series co p (c * M.J v * c))
      (series co p (c * M.J u * c)) := by
  obtain ⟨l, hl, eq⟩ := short_span (monos ι) (fun v k => mono k (M.J v)) M.color
    M.colors M.few M.right (fun a k hk => (monos_step (M.J [a]) hk).imp
      fun _ hc v => (congrArg (mono k) (M.mult v [a])).trans (hc (M.J v))) u
  obtain ⟨m, hm, tr⟩ := carry _ (fun v => series co p (c * M.J v * c)) _ _ l hl
  refine ⟨m, hm, fun i j => ?_⟩
  obtain ⟨a, ha⟩ := series_span co c p i j
  rw [ha, tr (fun y => sum (monos ι) (fun k => a k * y k)) (fun x => x i j)
    (fun v => ha (M.J v))]
  have e : ∀ k ∈ monos ι, a k * mono k (M.J u) =
      sum l (fun q => q.1 * (a k * q.2 k)) := fun k hk => by
    rw [show mono k (M.J u) = _ from eq k hk, ← sum_mul]
    exact sum_congr (fun q _ => by grind)
  rw [sum_congr e, sum_swap]
  exact sum_congr (fun q _ => sum_mul _ _ _)

end Words.Cover
