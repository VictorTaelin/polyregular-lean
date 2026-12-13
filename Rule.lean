-- The replacement rule
-- ====================
-- Fix a model and an idempotent color f. Its guard is a power of a short
-- word of color f, and its dictionary has one loop, guard v guard, for
-- every short word v of color f; the dictionary says the words made of
-- its loops, in order, each at least once. A word x m y, where m has
-- color f and x and y are each a product of at least as many factors of
-- color f as the grading is high, has its matrix in the closure of the
-- matrices of the words x z y with z said by the dictionary. So the
-- middle of a long product of one color is replaced by a fixed template.
import Template
import Corner
import Dominance
import Spans

namespace Words.Cover

variable {A ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

def Model.Idem (M : Model A ι) (f : Nat) : Prop :=
  ∃ s, M.color s = f ∧ M.color (s ++ s) = f

noncomputable def Model.rep (M : Model A ι) (f : Nat) : List A :=
  Classical.epsilon (fun r => r.length ≤ M.colors ∧ M.color r = f)

noncomputable def Model.guard (M : Model A ι) (f : Nat) : List A :=
  power (M.rep f) (Graded.height ι)

def Model.limit (M : Model A ι) : Nat := ((monos ι).length + 1) * M.colors

def Model.stock (M : Model A ι) (alphabet : List A) (f : Nat) : List (List A) :=
  ((List.range (M.limit + 1)).flatMap (tuples alphabet)).filter
    (fun v => M.color v = f)

noncomputable def Model.dict (M : Model A ι) (alphabet : List A) (f : Nat) :
    List (List A × List A) :=
  (M.stock alphabet f).map (fun v => (M.guard f ++ v ++ M.guard f, []))

def Model.Says (M : Model A ι) (alphabet : List A) (f : Nat) (z : List A) : Prop :=
  ∃ n : Nat → Nat, z = unroll (M.dict alphabet f) n

inductive Model.Stack (M : Model A ι) (f : Nat) : Nat → List A → Prop
  | one {y : List A} : M.color y = f → Model.Stack M f 1 y
  | more {n : Nat} {x y : List A} :
    Model.Stack M f n x → M.color y = f → Model.Stack M f (n+1) (x ++ y)

variable {M : Model A ι} {f : Nat} {alphabet : List A} {x y : List A}

omit [DecidableEq ι] [Enum ι] [Graded ι] in
theorem Lin.mono {s r : Mat ι → Prop} {x : Mat ι} (sub : ∀ y, s y → r y)
    (h : Lin s x) : Lin r x := by
  obtain ⟨l, mem, eq⟩ := h
  exact ⟨l, fun p hp => sub _ (mem p hp), eq⟩

omit [Graded ι] in
theorem pow_shift (x : Mat ι) (k : Nat) : x * x ^ k = x ^ k * x := by
  induction k with
  | zero => exact (Lean.Grind.Semiring.mul_one x).trans (Lean.Grind.Semiring.one_mul x).symm
  | succ k ih => rw [pow_succ, ← mul_assoc, ih]

theorem Model.powers (M : Model A ι) (y : List A) (k : Nat) :
    M.J (power y k) = M.J y ^ k := by
  induction k with
  | zero => exact M.unit
  | succ k ih => rw [Words.power, M.mult, ih, pow_shift, pow_succ]

-- A color taken by some word is taken by a word shorter than the number
-- of colors: cut out the part between two prefixes of one color.
theorem Model.short (M : Model A ι) (s : List A) :
    ∃ r : List A, r.length ≤ M.colors ∧ M.color r = M.color s := by
  induction h : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases le : s.length ≤ M.colors
    · exact ⟨s, le, rfl⟩
    obtain ⟨i, j, lt, lej, eq⟩ := Words.pigeon M.colors
      (fun k => M.color (s.take k)) (fun _ _ => M.few _)
    have cut := M.right _ _ (s.drop j) eq
    rw [List.take_append_drop] at cut
    have less : (s.take i ++ s.drop j).length < n := by
      rw [List.length_append, List.length_take, List.length_drop]; omega
    obtain ⟨r, short, col⟩ := ih _ less _ rfl
    exact ⟨r, short, col.trans cut⟩

theorem Model.rep_spec (M : Model A ι) (s : List A) :
    (M.rep (M.color s)).length ≤ M.colors ∧ M.color (M.rep (M.color s)) = M.color s := by
  exact Classical.epsilon_spec (M.short s)

theorem Model.Idem.mul (idem : M.Idem f) (cx : M.color x = f) (cy : M.color y = f) :
    M.color (x ++ y) = f := by
  obtain ⟨s, cs, css⟩ := idem
  rw [M.right x s y (cx.trans cs.symm), M.left y s s (cy.trans cs.symm)]
  exact css

theorem Model.Idem.rep (idem : M.Idem f) :
    (M.rep f).length ≤ M.colors ∧ M.color (M.rep f) = f := by
  obtain ⟨s, cs, _⟩ := idem
  have h := M.rep_spec s
  rw [cs] at h
  exact h

theorem Model.Idem.pad (idem : M.Idem f) (cx : M.color x = f) (k : Nat) :
    M.color (power (M.rep f) k ++ x) = f ∧ M.color (x ++ power (M.rep f) k) = f := by
  induction k generalizing x with
  | zero => rw [Words.power, List.nil_append, List.append_nil]; exact ⟨cx, cx⟩
  | succ k ih =>
    rw [Words.power, List.append_assoc, ← List.append_assoc x]
    exact ⟨idem.mul idem.rep.2 (ih cx).1, (ih (idem.mul cx idem.rep.2)).2⟩

theorem Model.Stack.color (idem : M.Idem f) {n : Nat} (h : M.Stack f n x) :
    M.color x = f := by
  induction h with
  | one c => exact c
  | more _ c ih => exact idem.mul ih c

theorem Model.stocked (all : ∀ a, a ∈ alphabet)
    {v : List A} (short : v.length ≤ M.limit) (cv : M.color v = f) :
    v ∈ M.stock alphabet f := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v.length, ?_, tuples_mem all v⟩,
    decide_eq_true cv⟩
  exact List.mem_range.mpr (by omega)

theorem Model.stock_color {v : List A} (h : v ∈ M.stock alphabet f) : M.color v = f :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem unroll_color (idem : M.Idem f) (g : List A) (cg : ∀ v, M.color v = f →
    M.color (g ++ v ++ g) = f) (vs : List (List A)) (ne : vs ≠ [])
    (cv : ∀ v ∈ vs, M.color v = f) (n : Nat → Nat) :
    M.color (unroll (vs.map (fun v => (g ++ v ++ g, []))) n) = f := by
  have pow (v : List A) (c : M.color v = f) (k : Nat) :
      M.color (power (g ++ v ++ g) (k+1)) = f := by
    induction k with
    | zero => rw [Words.power, Words.power, List.append_nil]; exact cg v c
    | succ k ih => rw [Words.power]; exact idem.mul (cg v c) ih
  induction vs generalizing n with
  | nil => exact absurd rfl ne
  | cons v vs ih =>
    have here := pow v (cv v List.mem_cons_self) (n 0)
    rw [List.map_cons, unroll, List.append_nil]
    cases vs with
    | nil => rw [List.map_nil, unroll, List.append_nil]; exact here
    | cons w ws =>
      exact idem.mul here (ih (List.cons_ne_nil _ _)
        (fun u hu => cv u (List.mem_cons_of_mem v hu)) _)

theorem Model.Says.color (idem : M.Idem f) (all : ∀ a, a ∈ alphabet) {z : List A}
    (h : M.Says alphabet f z) : M.color z = f := by
  obtain ⟨n, rfl⟩ := h
  have rep := idem.rep
  have mem := M.stocked all (alphabet := alphabet)
    (Nat.le_trans rep.1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) rep.2
  exact unroll_color idem (M.guard f)
    (fun v c => (idem.pad (idem.pad c _).1 _).2) (M.stock alphabet f)
    (List.ne_nil_of_mem mem) (fun v hv => M.stock_color hv) n

noncomputable def Model.core (M : Model A ι) (f : Nat) : Mat ι := M.J (M.guard f)

noncomputable def Model.wrap (M : Model A ι) (f : Nat) (u : List A) : Mat ι :=
  M.core f * M.J u * M.core f

-- The sandwiched matrices of the words of color f: a semigroup inside the
-- group at the unit of the core.
def Model.Kin (M : Model A ι) (f : Nat) (z : Mat ι) : Prop :=
  ∃ u, M.color u = f ∧ z = M.wrap f u

theorem Model.Idem.core (idem : M.Idem f) : Core (M.core f) := by
  have rep := idem.rep
  have near := M.same (M.rep f ++ M.rep f) (M.rep f)
    ((idem.mul rep.2 rep.2).trans rep.2.symm)
  rw [M.mult] at near
  unfold Model.core Model.guard
  rw [M.powers]
  exact Core.make (M.up _) near

theorem Model.Idem.near (idem : M.Idem f) (pos : 0 < Graded.height ι)
    {u : List A} (cu : M.color u = f) : Near (M.core f) (M.J u) := by
  refine ⟨M.up u, M.same u _ (cu.trans ?_)⟩
  unfold Model.guard
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp pos)
  rw [e, Words.power]
  exact (idem.pad idem.rep.2 k).2.symm

theorem Model.Kin.unip (idem : M.Idem f) (pos : 0 < Graded.height ι) {z : Mat ι}
    (h : M.Kin f z) : Unip (Cover.unit (M.core f)) z := by
  obtain ⟨u, cu, rfl⟩ := h
  exact Unip.wrap idem.core (idem.near pos cu)

theorem Model.Kin.mul (idem : M.Idem f) {z w : Mat ι} (h : M.Kin f z)
    (k : M.Kin f w) : M.Kin f (z * w) := by
  obtain ⟨u, cu, rfl⟩ := h
  obtain ⟨v, cv, rfl⟩ := k
  refine ⟨u ++ (M.guard f ++ (M.guard f ++ v)),
    idem.mul cu (idem.pad (idem.pad cv _).1 _).1, ?_⟩
  unfold Model.wrap Model.core
  rw [M.mult, M.mult, M.mult]
  grind

theorem Model.Kin.pow (idem : M.Idem f) {z : Mat ι} (h : M.Kin f z) (n : Nat) :
    M.Kin f (z ^ (n + 1)) := by
  induction n with
  | zero => rw [pow_succ, pow_zero, Lean.Grind.Semiring.one_mul]; exact h
  | succ n ih => rw [pow_succ]; exact ih.mul idem h

-- The matrix of a word said by the loops is the product of the powers of
-- their sandwiched matrices.
theorem Model.Idem.loops (idem : M.Idem f) (pos : 0 < Graded.height ι)
    (vs : List (List A)) (ne : vs ≠ []) (cv : ∀ v ∈ vs, M.color v = f)
    (n : Nat → Nat) :
    M.J (unroll (vs.map (fun v => (M.guard f ++ v ++ M.guard f, []))) n) =
      chain (Cover.unit (M.core f)) (vs.map (M.wrap f)) (fun i => (n i : Rat) + 1) ∧
    M.Kin f (M.J (unroll (vs.map (fun v => (M.guard f ++ v ++ M.guard f, []))) n)) := by
  have one (v : List A) (c : M.color v = f) (k : Nat) :
      M.J (power (M.guard f ++ v ++ M.guard f) (k + 1)) =
        pw (Cover.unit (M.core f)) (M.wrap f v) ((k : Rat) + 1) ∧
      M.Kin f (M.J (power (M.guard f ++ v ++ M.guard f) (k + 1))) := by
    have kin : M.Kin f (M.wrap f v) := ⟨v, c, rfl⟩
    have e : M.J (power (M.guard f ++ v ++ M.guard f) (k + 1)) = M.wrap f v ^ (k + 1) := by
      rw [M.powers, M.mult, M.mult]; rfl
    rw [e]
    refine ⟨?_, kin.pow idem k⟩
    rw [← pw_nat idem.core.idem (kin.unip idem pos) k, Rat.natCast_add]
    rfl
  induction vs generalizing n with
  | nil => exact absurd rfl ne
  | cons v vs ih =>
    obtain ⟨here, kin⟩ := one v (cv v List.mem_cons_self) (n 0)
    rw [List.map_cons, List.map_cons, unroll, List.append_nil, chain]
    cases vs with
    | nil =>
      rw [List.map_nil, List.map_nil, unroll, List.append_nil, chain, here]
      rw [here] at kin
      exact ⟨(kin.unip idem pos).2.1.symm, kin⟩
    | cons w ws =>
      obtain ⟨rest, more⟩ := ih (List.cons_ne_nil _ _)
        (fun u hu => cv u (List.mem_cons_of_mem v hu)) (fun i => n (i + 1))
      rw [M.mult, ← rest, ← here]
      exact ⟨rfl, kin.mul idem more⟩

theorem Model.Kin.span (all : ∀ a, a ∈ alphabet) {z : Mat ι} (h : M.Kin f z) :
    Lin (fun l => ∃ k ∈ (M.stock alphabet f).map (M.wrap f),
        l = log (Cover.unit (M.core f)) k) (log (Cover.unit (M.core f)) z) := by
  obtain ⟨u, cu, rfl⟩ := h
  refine (spanned M (rate 0) (M.core f) (Cover.unit (M.core f)) u).mono ?_
  rintro l ⟨v, short, cv, rfl⟩
  refine ⟨M.wrap f v, List.mem_map.mpr ⟨v, M.stocked all ?_ (cv.trans cu), rfl⟩, rfl⟩
  exact Nat.le_trans short (Nat.mul_le_mul_right _ (Nat.le_succ _))

-- Every sandwiched matrix is in the closure of the words of the loops.
theorem Model.Kin.cover (idem : M.Idem f) (pos : 0 < Graded.height ι)
    (all : ∀ a, a ∈ alphabet) {z : Mat ι} (h : M.Kin f z) :
    Cl (fun y => ∃ n : Nat → Nat, y = M.J (unroll (M.dict alphabet f) n)) z := by
  have rep := idem.rep
  have mem := M.stocked all (alphabet := alphabet)
    (Nat.le_trans rep.1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) rep.2
  have loops := idem.loops pos (M.stock alphabet f) (List.ne_nil_of_mem mem)
    (fun v hv => M.stock_color hv)
  have unip : ∀ k ∈ (M.stock alphabet f).map (M.wrap f), Unip (Cover.unit (M.core f)) k := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    exact Model.Kin.unip idem pos ⟨v, M.stock_color hv, rfl⟩
  refine (dominate _ idem.core.idem _ unip ?_ z (h.unip idem pos) (h.span all)).mono ?_
  · intro m
    rw [← (loops m).1]
    exact (loops m).2.span all
  · rintro y ⟨m, rfl⟩
    exact ⟨m, (loops m).1.symm⟩

-- The inverse of a sandwiched matrix is in the closure of the semigroup:
-- it is the value at -1 of the curve of the powers.
theorem Model.Kin.inverse (idem : M.Idem f) (pos : 0 < Graded.height ι) {z : Mat ι}
    (h : M.Kin f z) : Cl (M.Kin f) (inv (M.core f) z) := by
  have core := idem.core
  have unip := h.unip idem pos
  have on (n : Nat) (lt : 0 < n) : Cl (M.Kin f) (pw (Cover.unit (M.core f)) z n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp lt)
    rw [pw_nat core.idem unip k]
    exact Cl.base (h.pow idem k)
  have at_neg := Cl.curve (pw_curve (Cover.unit (M.core f)) z) on (-1)
  have step := pw_succ core.idem unip (-1)
  rw [Rat.neg_add_cancel, pw_zero core.idem unip] at step
  have eq : pw (Cover.unit (M.core f)) z (-1) = inv (M.core f) z :=
    calc pw (Cover.unit (M.core f)) z (-1)
        = pw (Cover.unit (M.core f)) z (-1) * Cover.unit (M.core f) :=
          (pw_unip core.idem unip (-1)).2.1.symm
      _ = pw (Cover.unit (M.core f)) z (-1) * (z * inv (M.core f) z) := by
          rw [mul_inv core unip]
      _ = pw (Cover.unit (M.core f)) z (-1) * z * inv (M.core f) z :=
          (mul_assoc _ _ _).symm
      _ = Cover.unit (M.core f) * inv (M.core f) z := by rw [← step]
      _ = inv (M.core f) z := (inv_unip core unip).1
  rw [← eq]
  exact at_neg

theorem Model.Stack.pile (idem : M.Idem f) (pos : 0 < Graded.height ι) {n : Nat}
    (h : M.Stack f n x) : Pile (M.core f) n (M.J x) := by
  induction h with
  | one c => exact .one (idem.near pos c)
  | more _ c ih => rw [M.mult]; exact .more ih (idem.near pos c)

-- The rule: the middle of x m y is replaced by the words the dictionary says.
theorem Model.Idem.rule (idem : M.Idem f) (all : ∀ a, a ∈ alphabet) {n : Nat}
    (big : Graded.height ι ≤ n) {m : List A} (sx : M.Stack f n x)
    (cm : M.color m = f) (sy : M.Stack f n y) :
    Cl (fun z => ∃ w, M.Says alphabet f w ∧ z = M.J (x ++ w ++ y))
      (M.J (x ++ m ++ y)) := by
  by_cases pos : 0 < Graded.height ι
  · have core := idem.core
    have kx : M.Kin f (M.wrap f x) := ⟨x, sx.color idem, rfl⟩
    have ky : M.Kin f (M.wrap f y) := ⟨y, sy.color idem, rfl⟩
    have km : M.Kin f (M.wrap f (x ++ m ++ y)) :=
      ⟨_, idem.mul (idem.mul (sx.color idem) cm) (sy.color idem), rfl⟩
    have mid : Cl (M.Kin f) (inv (M.core f) (M.wrap f x) * M.wrap f (x ++ m ++ y) *
        inv (M.core f) (M.wrap f y)) := by
      refine (((kx.inverse idem pos).mul (Cl.base km)).mul (ky.inverse idem pos)).mono ?_
      rintro z ⟨a, b, ⟨c, d, kc, kd, rfl⟩, kb, rfl⟩
      exact (kc.mul idem kd).mul idem kb
    have wrapped : Cl (M.Kin f) (M.core f * (inv (M.core f) (M.wrap f x) *
        M.wrap f (x ++ m ++ y) * inv (M.core f) (M.wrap f y)) * M.core f) := by
      refine (Cl.map (G := fun z => M.core f * z * M.core f)
        (((Map.const _).mul Map.id).mul (Map.const _)) mid).mono ?_
      rintro z ⟨_, ⟨u, cu, rfl⟩, rfl⟩
      refine ⟨M.guard f ++ (u ++ M.guard f), (idem.pad (idem.pad cu _).2 _).1, ?_⟩
      unfold Model.wrap Model.core
      rw [M.mult, M.mult]
      grind
    have said := Cl.map (G := fun z => M.J x * z * M.J y)
      (((Map.const _).mul Map.id).mul (Map.const _))
      (wrapped.trans (fun z kz => kz.cover idem pos all))
    have eq := sandwich (w := M.J m) core big (sx.pile idem pos) (sy.pile idem pos)
    rw [M.mult, M.mult, eq]
    refine Cl.mono ?_ (cast (by unfold Model.wrap; rw [M.mult, M.mult]; congr 2; grind) said)
    rintro z ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    rw [M.mult, M.mult]
  · have none (a b : Mat ι) : a = b := by
      funext i; exact absurd (Graded.low i) (fun lt => pos (Nat.zero_lt_of_lt lt))
    exact Cl.base ⟨_, ⟨fun _ => 0, rfl⟩, none _ _⟩

end Words.Cover
