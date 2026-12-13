-- Blocks of a template member
-- ===========================
-- The member of a template at n is read in blocks: each literal piece and
-- each copy of a loop is one block. A kind names a block whatever n is:
-- lit 0 is the head, lit (2g+1) the first copy of loop g, lit (2g+2) the
-- piece after that loop, and rep g x the further copy x of loop g, with
-- 0 ≤ x < n g. A plan lists the blocks of a member, each with its kind; no
-- kind occurs twice. A map ψ of copy numbers, from a loop with N further
-- copies to one with N', is fair on a set X when it keeps, on X, the order,
-- adjacency, being below the number of copies, being the first copy and
-- being the last, and N = 0 exactly when N' = 0.
import Template

namespace Words.Unfold

variable {A : Type}

inductive Kind where
  | lit (b : Nat)
  | rep (g x : Nat)
  deriving DecidableEq

structure Fair (N N' : Nat) (ψ : Nat → Nat) (X : Nat → Prop) : Prop where
  zero : N = 0 ↔ N' = 0
  edge : ∀ x, X x →
    (x = 0 ↔ ψ x = 0) ∧ (x < N ↔ ψ x < N') ∧ (x+1 = N ↔ ψ x + 1 = N')
  pair : ∀ x z, X x → X z → (x < z ↔ ψ x < ψ z) ∧ (x+1 = z ↔ ψ x + 1 = ψ z)

def Kind.move (φ : Nat → Nat → Nat) : Kind → Kind
  | .lit b => .lit b
  | .rep g x => .rep g (φ g x)

def lift (φ : Nat → Nat → Nat) (c : Kind × Nat) : Kind × Nat := (c.1.move φ, c.2)

def move (φ : Nat → Nat → Nat) (c : Nat × Nat) : Nat × Nat := (c.1, φ c.1 c.2)

def copies (y : List A) (g : Nat) : Nat → Nat → List (Kind × List A)
  | _, 0 => []
  | x, c+1 => (.rep g x, y) :: copies y g (x+1) c

def lay : List (List A × List A) → Nat → (Nat → Nat) → List (Kind × List A)
  | [], _, _ => []
  | (y,x)::ps, g, n =>
    (.lit (2*g+1), y) :: (copies y g 0 (n g) ++ (.lit (2*g+2), x) :: lay ps (g+1) n)

def plan (τ : Template A) (n : Nat → Nat) : List (Kind × List A) :=
  (.lit 0, τ.head) :: lay τ.tail 0 n

theorem Fair.mono {N N' : Nat} {ψ : Nat → Nat} {X Y : Nat → Prop}
    (fair : Fair N N' ψ X) (sub : ∀ x, Y x → X x) : Fair N N' ψ Y :=
  ⟨fair.zero, fun x hx => fair.edge x (sub x hx),
    fun x z hx hz => fair.pair x z (sub x hx) (sub z hz)⟩

theorem copies_append (y : List A) (g x c e : Nat) :
    copies y g x (c+e) = copies y g x c ++ copies y g (x+c) e := by
  induction c generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ c ih =>
    rw [show c+1+e = (c+e)+1 by omega, copies, copies, ih,
      show x+1+c = x+(c+1) by omega]
    rfl

theorem mem_copies {y : List A} {g a c : Nat} {p : Kind × List A} :
    p ∈ copies y g a c ↔ ∃ x, a ≤ x ∧ x < a+c ∧ p = (.rep g x, y) := by
  induction c generalizing a with
  | zero => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨x, le, lt, _⟩ => by omega⟩
  | succ c ih =>
    rw [copies, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, le, lt, rfl⟩)
      · exact ⟨a, Nat.le_refl a, by omega, rfl⟩
      · exact ⟨x, by omega, by omega, rfl⟩
    · rintro ⟨x, le, lt, rfl⟩
      by_cases e : x = a
      · left; rw [e]
      · right; exact ⟨x, by omega, by omega, rfl⟩

theorem copies_flatten (y : List A) (g x c : Nat) :
    ((copies y g x c).map Prod.snd).flatten = power y c := by
  induction c generalizing x with
  | zero => rfl
  | succ c ih => rw [copies, List.map_cons, List.flatten_cons, ih, power]

theorem copies_apart (y : List A) (g a c : Nat) :
    (copies y g a c).Pairwise (fun p r => p.1 ≠ r.1) := by
  induction c generalizing a with
  | zero => exact List.Pairwise.nil
  | succ c ih =>
    rw [copies, List.pairwise_cons]
    refine ⟨fun r mem e => ?_, ih (a+1)⟩
    obtain ⟨x, le, _, rfl⟩ := mem_copies.mp mem
    cases e
    omega

theorem mem_lay {y x : List A} {ps : List (List A × List A)} {g : Nat}
    {n : Nat → Nat} {p : Kind × List A} :
    p ∈ lay ((y,x)::ps) g n ↔ p = (.lit (2*g+1), y) ∨
      (∃ c, c < n g ∧ p = (.rep g c, y)) ∨ p = (.lit (2*g+2), x) ∨
      p ∈ lay ps (g+1) n := by
  rw [lay, List.mem_cons, List.mem_append, List.mem_cons, mem_copies]
  simp only [Nat.zero_le, true_and, Nat.zero_add]

theorem lay_lit {ps : List (List A × List A)} {g : Nat} {n : Nat → Nat}
    {b : Nat} {u : List A} (mem : (.lit b, u) ∈ lay ps g n) : 2*g < b := by
  induction ps generalizing g with
  | nil => nomatch mem
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    rcases mem_lay.mp mem with e | ⟨c, _, e⟩ | e | rest
    · cases e; omega
    · cases e
    · cases e; omega
    · have := ih rest; omega

theorem lay_rep {ps : List (List A × List A)} {g : Nat} {n : Nat → Nat}
    {e x : Nat} {u : List A} (mem : (.rep e x, u) ∈ lay ps g n) :
    g ≤ e ∧ e < g + ps.length ∧ x < n e := by
  induction ps generalizing g with
  | nil => nomatch mem
  | cons p ps ih =>
    obtain ⟨y,z⟩ := p
    rw [List.length_cons]
    rcases mem_lay.mp mem with eq | ⟨c, lt, eq⟩ | eq | rest
    · cases eq
    · cases eq; exact ⟨Nat.le_refl _, by omega, lt⟩
    · cases eq
    · have := ih rest; omega

theorem lay_apart (ps : List (List A × List A)) (g : Nat) (n : Nat → Nat) :
    (lay ps g n).Pairwise (fun p r => p.1 ≠ r.1) := by
  induction ps generalizing g with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    have far (b : Nat) (le : b ≤ 2*g+2) (r : Kind × List A)
        (mem : r ∈ lay ps (g+1) n) : Kind.lit b ≠ r.1 := by
      obtain ⟨κ,u⟩ := r
      intro e
      cases e
      have := lay_lit mem
      omega
    rw [lay, List.pairwise_cons, List.pairwise_append, List.pairwise_cons]
    refine ⟨fun r mem => ?_, copies_apart y g 0 (n g),
      ⟨far _ (Nat.le_refl _), ih (g+1)⟩, fun p mem r hr => ?_⟩
    · rcases List.mem_append.mp mem with c | c
      · obtain ⟨_, _, _, rfl⟩ := mem_copies.mp c
        exact Kind.noConfusion
      · rcases List.mem_cons.mp c with rfl | c
        · intro e; have := Kind.lit.inj e; omega
        · exact far _ (by omega) r c
    · obtain ⟨c, _, _, rfl⟩ := mem_copies.mp mem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Kind.noConfusion
      · obtain ⟨κ,u⟩ := r
        intro e
        cases e
        have := lay_rep hr
        omega

theorem lay_move {ps : List (List A × List A)} {g : Nat} {n m : Nat → Nat}
    (φ : Nat → Nat → Nat) {κ : Kind} {u : List A} (mem : (κ, u) ∈ lay ps g n)
    (fit : ∀ e x, κ = .rep e x → φ e x < m e) : (κ.move φ, u) ∈ lay ps g m := by
  induction ps generalizing g with
  | nil => nomatch mem
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    rcases mem_lay.mp mem with e | ⟨c, _, e⟩ | e | rest
    · cases e; exact mem_lay.mpr (.inl rfl)
    · cases e; exact mem_lay.mpr (.inr (.inl ⟨φ g c, fit g c rfl, rfl⟩))
    · cases e; exact mem_lay.mpr (.inr (.inr (.inl rfl)))
    · exact mem_lay.mpr (.inr (.inr (.inr (ih rest))))

theorem lay_flatten (ps : List (List A × List A)) (g : Nat) (n : Nat → Nat) :
    ((lay ps g n).map Prod.snd).flatten = unroll ps (fun i => n (i+g)) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    have shift : (fun i => n (i+1+g)) = fun i => n (i+(g+1)) :=
      funext fun i => congrArg n (by omega)
    simp only [lay, unroll, List.map_cons, List.map_append, List.flatten_cons,
      List.flatten_append, copies_flatten, ih, power, Nat.zero_add, shift,
      List.append_assoc]

theorem plan_flatten (τ : Template A) (n : Nat → Nat) :
    ((plan τ n).map Prod.snd).flatten = τ.word n := by
  rw [plan, List.map_cons, List.flatten_cons, lay_flatten]
  rfl

theorem plan_nodup (τ : Template A) (n : Nat → Nat) :
    ((plan τ n).map Prod.fst).Nodup := by
  refine List.pairwise_map.mpr (List.pairwise_cons.mpr ⟨?_, lay_apart _ 0 n⟩)
  rintro ⟨κ,u⟩ mem e
  cases e
  have := lay_lit mem
  omega

theorem plan_rep {τ : Template A} {n : Nat → Nat} {e x : Nat} {u : List A}
    (mem : (.rep e x, u) ∈ plan τ n) : e < τ.tail.length ∧ x < n e := by
  rcases List.mem_cons.mp mem with eq | rest
  · cases eq
  · have := lay_rep rest; omega

theorem plan_move {τ : Template A} {n m : Nat → Nat} (φ : Nat → Nat → Nat)
    {κ : Kind} {u : List A} (mem : (κ, u) ∈ plan τ n)
    (fit : ∀ e x, κ = .rep e x → φ e x < m e) : (κ.move φ, u) ∈ plan τ m := by
  rcases List.mem_cons.mp mem with eq | rest
  · cases eq; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (lay_move φ rest fit)

end Words.Unfold
