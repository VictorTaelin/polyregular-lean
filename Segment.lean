-- Two tours of one template
-- =========================
-- Two members of a template are toured with marks that differ only by a map
-- φ of copy numbers. If φ is fair on the marked copies of every loop, both
-- tours end in the same state. In the further copies of a loop both tours
-- go from one marked copy to the next: the stretch of unmarked copies
-- between them is empty in both or nonempty in both, it acts by the identity
-- when empty and by the one idempotent of the loop otherwise, and the two
-- marked copies carry the same marks.
import Tour

namespace Words.Unfold

variable {A B : Type}

-- Where both tours stand: at the first further copy, or just after a
-- marked copy x and its image.
def Start (X : Nat → Prop) (ψ : Nat → Nat) (a a' : Nat) : Prop :=
  (a = 0 ∧ a' = 0) ∨ ∃ x, X x ∧ a = x+1 ∧ a' = ψ x + 1

theorem least (P : Nat → Prop) (a : Nat) (h : P a) :
    ∃ u, P u ∧ ∀ z, P z → u ≤ z := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    by_cases low : ∃ z, z < a ∧ P z
    · obtain ⟨z, lt, pz⟩ := low
      exact ih z lt pz
    · exact ⟨a, h, fun z pz => Nat.le_of_not_lt (fun lt => low ⟨z, lt, pz⟩)⟩

theorem Start.ahead {N N' a a' u : Nat} {ψ : Nat → Nat} {X : Nat → Prop}
    (start : Start X ψ a a') (fair : Fair N N' ψ X) (xu : X u) (le : a ≤ u) :
    a' ≤ ψ u ∧ (u - a = 0 ↔ ψ u - a' = 0) := by
  rcases start with ⟨rfl, rfl⟩ | ⟨x, xx, rfl, rfl⟩
  · have := (fair.edge u xu).1; omega
  · have := fair.pair x u xx xu; omega

theorem Start.back {N N' a a' z : Nat} {ψ : Nat → Nat} {X : Nat → Prop}
    (start : Start X ψ a a') (fair : Fair N N' ψ X) (xz : X z)
    (le : a' ≤ ψ z) : a ≤ z := by
  rcases start with ⟨rfl, rfl⟩ | ⟨x, xx, rfl, rfl⟩
  · exact Nat.zero_le z
  · have := fair.pair x z xx xz; omega

theorem Start.done {N N' a a' : Nat} {ψ : Nat → Nat} {X : Nat → Prop}
    (start : Start X ψ a a') (fair : Fair N N' ψ X)
    (legal : ∀ x, X x → x < N) : N - a = 0 ↔ N' - a' = 0 := by
  rcases start with ⟨rfl, rfl⟩ | ⟨x, xx, rfl, rfl⟩
  · have := fair.zero; omega
  · have := fair.edge x xx; have := legal x xx; omega

theorem mem_lift {φ : Nat → Nat → Nat} {ks : List (Kind × Nat)} {g z : Nat}
    (mem : Kind.rep g z ∈ (ks.map (lift φ)).map Prod.fst) :
    ∃ x, Kind.rep g x ∈ ks.map Prod.fst ∧ z = φ g x := by
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
  obtain ⟨⟨κ,o⟩, hb, rfl⟩ := List.mem_map.mp hc
  cases κ with
  | lit b => cases eq
  | rep e x =>
    cases eq
    exact ⟨x, List.mem_map.mpr ⟨_, hb, rfl⟩, rfl⟩

theorem pass_lit (R : DFA A B) (φ : Nat → Nat → Nat) (ks : List (Kind × Nat))
    (b : Nat) (u : List A) (q : Nat) :
    pass R ks (.lit b) u 0 q = pass R (ks.map (lift φ)) (.lit b) u 0 q := by
  apply pass_congr
  intro o
  refine (spots_map (lift φ) (.lit b, o) (.lit b, o) ks 0 (fun c _ => ?_)).symm
  obtain ⟨κ,j⟩ := c
  cases κ with
  | lit e => exact Iff.rfl
  | rep e x => exact ⟨fun eq => (by cases eq), fun eq => (by cases eq)⟩

theorem tour_blank (R : DFA A B) (y : List A) (loop : R.Loop y) (g : Nat)
    (ks : List (Kind × Nat)) (a c q : Nat)
    (out : ∀ x, a ≤ x → x < a+c → Kind.rep g x ∉ ks.map Prod.fst)
    (hq : q < R.count) :
    tour R ks (copies y g a c) q = if c = 0 then q else R.silent y q := by
  induction c generalizing a q with
  | zero => rfl
  | succ c ih =>
    rw [copies, tour, pass_blank R ks _ y 0 q (out a (Nat.le_refl a) (by omega)),
      ih (a+1) (R.silent y q) (fun x le lt => out x (by omega) (by omega))
        (R.silent_legal y q hq), ite_eq_right (Nat.succ_ne_zero c)]
    by_cases e : c = 0
    · rw [ite_eq_left e]
    · rw [ite_eq_right e, ← R.silent_append, loop q hq]

theorem tour_from (R : DFA A B) (y : List A) (loop : R.Loop y) (g N N' : Nat)
    (φ : Nat → Nat → Nat) (ks : List (Kind × Nat))
    (fair : Fair N N' (φ g) (fun x => Kind.rep g x ∈ ks.map Prod.fst))
    (legal : ∀ x, Kind.rep g x ∈ ks.map Prod.fst → x < N)
    (fuel a a' q : Nat) (lt : N - a < fuel) (hq : q < R.count)
    (start : Start (fun x => Kind.rep g x ∈ ks.map Prod.fst) (φ g) a a') :
    tour R ks (copies y g a (N - a)) q =
      tour R (ks.map (lift φ)) (copies y g a' (N' - a')) q := by
  induction fuel generalizing a a' q with
  | zero => omega
  | succ fuel ih =>
    have out (z : Nat) (le : a' ≤ z)
        (mem : Kind.rep g z ∈ (ks.map (lift φ)).map Prod.fst) :
        ∃ x, Kind.rep g x ∈ ks.map Prod.fst ∧ z = φ g x ∧ a ≤ x := by
      obtain ⟨x, xx, rfl⟩ := mem_lift mem
      exact ⟨x, xx, rfl, start.back fair xx le⟩
    by_cases h : ∃ u, Kind.rep g u ∈ ks.map Prod.fst ∧ a ≤ u
    · obtain ⟨v, hv⟩ := h
      obtain ⟨u, ⟨xu, au⟩, min⟩ :=
        least (fun u => Kind.rep g u ∈ ks.map Prod.fst ∧ a ≤ u) v hv
      have un := legal u xu
      have un' := (fair.edge u xu).2.1.mp un
      obtain ⟨au', same⟩ := start.ahead fair xu au
      have gap : ∃ p, p < R.count ∧ tour R ks (copies y g a (u - a)) q = p ∧
          tour R (ks.map (lift φ)) (copies y g a' (φ g u - a')) q = p := by
        rw [tour_blank R y loop g ks a (u - a) q
            (fun x le lt xx => by have := min x ⟨xx, le⟩; omega) hq,
          tour_blank R y loop g (ks.map (lift φ)) a' (φ g u - a') q
            (fun z le lt mem => by
              obtain ⟨x, xx, rfl, ax⟩ := out z le mem
              have := min x ⟨xx, ax⟩
              have := fair.pair x u xx xu
              omega) hq]
        by_cases e : u - a = 0
        · exact ⟨q, hq, ite_eq_left e, ite_eq_left (same.mp e)⟩
        · exact ⟨R.silent y q, R.silent_legal y q hq, ite_eq_right e,
            ite_eq_right (fun x => e (same.mpr x))⟩
      obtain ⟨p, hp, e1, e2⟩ := gap
      have mark : pass R ks (.rep g u) y 0 p =
          pass R (ks.map (lift φ)) (.rep g (φ g u)) y 0 p := by
        apply pass_congr
        intro o
        refine (spots_map (lift φ) (.rep g u, o) (.rep g (φ g u), o) ks 0
          (fun c mem => ?_)).symm
        obtain ⟨κ,j⟩ := c
        cases κ with
        | lit b => exact ⟨fun eq => (by cases eq), fun eq => (by cases eq)⟩
        | rep e x =>
          refine ⟨fun eq => ?_, fun eq => by cases eq; rfl⟩
          have fst : Kind.rep e (φ e x) = Kind.rep g (φ g u) := congrArg Prod.fst eq
          have snd : j = o := congrArg Prod.snd eq
          injection fst with eg ex
          subst eg snd
          have xx : Kind.rep e x ∈ ks.map Prod.fst := List.mem_map.mpr ⟨_, mem, rfl⟩
          have := fair.pair x u xx xu
          have := fair.pair u x xu xx
          rw [show x = u by omega]
      rw [show N - a = (u - a) + ((N - (u+1)) + 1) by omega,
        show N' - a' = (φ g u - a') + ((N' - (φ g u + 1)) + 1) by omega,
        copies_append y g a (u - a), copies_append y g a' (φ g u - a'),
        tour_append, tour_append, e1, e2,
        show a + (u - a) = u by omega, show a' + (φ g u - a') = φ g u by omega,
        copies, copies, tour, tour, ← mark]
      exact ih (u+1) (φ g u + 1) _ (by omega) (pass_legal R ks _ y 0 p hp)
        (.inr ⟨u, xu, rfl, rfl⟩)
    · have early (u : Nat) (xu : Kind.rep g u ∈ ks.map Prod.fst) : u < a :=
        Nat.lt_of_not_le (fun le => h ⟨u, xu, le⟩)
      have done := start.done fair legal
      rw [tour_blank R y loop g ks a (N - a) q
          (fun x le _ xx => by have := early x xx; omega) hq,
        tour_blank R y loop g (ks.map (lift φ)) a' (N' - a') q
          (fun z le _ mem => by
            obtain ⟨x, xx, rfl, ax⟩ := out z le mem
            have := early x xx
            omega) hq]
      by_cases e : N - a = 0
      · rw [ite_eq_left e, ite_eq_left (done.mp e)]
      · rw [ite_eq_right e, ite_eq_right (fun x => e (done.mpr x))]

theorem tour_copies (R : DFA A B) (y : List A) (loop : R.Loop y) (g N N' : Nat)
    (φ : Nat → Nat → Nat) (ks : List (Kind × Nat))
    (fair : Fair N N' (φ g) (fun x => Kind.rep g x ∈ ks.map Prod.fst))
    (legal : ∀ x, Kind.rep g x ∈ ks.map Prod.fst → x < N)
    (q : Nat) (hq : q < R.count) :
    tour R ks (copies y g 0 N) q =
      tour R (ks.map (lift φ)) (copies y g 0 N') q :=
  tour_from R y loop g N N' φ ks fair legal (N+1) 0 0 q (by omega) hq
    (.inl ⟨rfl, rfl⟩)

theorem tour_lay (R : DFA A B) (ps : List (List A × List A))
    (loops : ∀ p ∈ ps, R.Loop p.1) (g : Nat) (n m : Nat → Nat)
    (φ : Nat → Nat → Nat) (ks : List (Kind × Nat))
    (fair : ∀ e, g ≤ e → e < g + ps.length →
      Fair (n e) (m e) (φ e) (fun x => Kind.rep e x ∈ ks.map Prod.fst))
    (legal : ∀ e x, Kind.rep e x ∈ ks.map Prod.fst → x < n e)
    (q : Nat) (hq : q < R.count) :
    tour R ks (lay ps g n) q = tour R (ks.map (lift φ)) (lay ps g m) q := by
  induction ps generalizing g q with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y,x⟩ := p
    rw [List.length_cons] at fair
    have hq1 := pass_legal R ks (.lit (2*g+1)) y 0 q hq
    have hq2 := tour_legal R ks (copies y g 0 (n g)) _ hq1
    have hq3 := pass_legal R ks (.lit (2*g+2)) x 0 _ hq2
    rw [lay, lay, tour, tour, tour_append, tour_append, tour, tour,
      ← pass_lit R φ ks (2*g+1) y q,
      ← tour_copies R y (loops (y,x) List.mem_cons_self) g (n g) (m g) φ ks
        (fair g (Nat.le_refl g) (by omega)) (legal g) _ hq1,
      ← pass_lit R φ ks (2*g+2) x _]
    exact ih (fun p mem => loops p (List.mem_cons_of_mem _ mem)) (g+1)
      (fun e le lt => fair e (by omega) (by omega)) _ hq3

theorem tour_plan (R : DFA A B) (τ : Template A) (loops : τ.Loops R)
    (n m : Nat → Nat) (φ : Nat → Nat → Nat) (ks : List (Kind × Nat))
    (fair : ∀ e, e < τ.tail.length →
      Fair (n e) (m e) (φ e) (fun x => Kind.rep e x ∈ ks.map Prod.fst))
    (legal : ∀ e x, Kind.rep e x ∈ ks.map Prod.fst → x < n e)
    (q : Nat) (hq : q < R.count) :
    tour R ks (plan τ n) q = tour R (ks.map (lift φ)) (plan τ m) q := by
  rw [plan, plan, tour, tour, ← pass_lit R φ ks 0 τ.head q]
  exact tour_lay R τ.tail loops 0 n m φ ks (fun e _ lt => fair e (by omega))
    legal _ (pass_legal R ks _ _ 0 q hq)

end Words.Unfold
