-- Reading a plan by kinds
-- =======================
-- The reader scans a list of blocks with marks at coordinates (block index,
-- offset). On a plan the kind of a block stands for its index: a tour reads
-- the plan with marks at (kind, offset), so it does not depend on where a
-- block lies in the list. A scan of the blocks of a plan is the tour of the
-- plan with every coordinate renamed by the kind of its block.
import Plan

namespace Words.Unfold

variable {A B : Type}

def kind (P : List (Kind × List A)) (c : Nat × Nat) : Kind × Nat :=
  ((P[c.1]?.getD (.lit 0, [])).1, c.2)

def spots (c : Kind × Nat) : List (Kind × Nat) → Nat → List Nat
  | [], _ => []
  | a::ks, h => if a = c then h :: spots c ks (h+1) else spots c ks (h+1)

def pass (R : DFA A B) (ks : List (Kind × Nat)) (κ : Kind) :
    List A → Nat → Nat → Nat
  | [], _, q => q
  | a::u, j, q => pass R ks κ u (j+1) (R.step q a (spots (κ, j) ks 0))

def tour (R : DFA A B) (ks : List (Kind × Nat)) :
    List (Kind × List A) → Nat → Nat
  | [], q => q
  | (κ,u)::p, q => tour R ks p (pass R ks κ u 0 q)

theorem spots_map (f : Kind × Nat → Kind × Nat) (c e : Kind × Nat)
    (ks : List (Kind × Nat)) (h : Nat) (same : ∀ a ∈ ks, f a = e ↔ a = c) :
    spots e (ks.map f) h = spots c ks h := by
  induction ks generalizing h with
  | nil => rfl
  | cons a ks ih =>
    have head := same a List.mem_cons_self
    rw [List.map_cons, spots, spots,
      ih (h+1) (fun b mem => same b (List.mem_cons_of_mem a mem))]
    by_cases eq : a = c
    · rw [ite_eq_left eq, ite_eq_left (head.mpr eq)]
    · rw [ite_eq_right eq, ite_eq_right (fun x => eq (head.mp x))]

theorem spots_none (c : Kind × Nat) (ks : List (Kind × Nat)) (h : Nat)
    (out : c ∉ ks) : spots c ks h = [] := by
  induction ks generalizing h with
  | nil => rfl
  | cons a ks ih =>
    rw [spots, ite_eq_right (fun e : a = c => out (e ▸ List.mem_cons_self)),
      ih _ (fun mem => out (List.mem_cons_of_mem a mem))]

theorem marks_spots (f : Nat × Nat → Kind × Nat) (i j : Nat) (c : Kind × Nat)
    (cs : List (Nat × Nat)) (h : Nat)
    (same : ∀ a ∈ cs, (a.1 = i ∧ a.2 = j) ↔ f a = c) :
    marks i j cs h = spots c (cs.map f) h := by
  induction cs generalizing h with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨b,k⟩ := a
    have head := same (b,k) List.mem_cons_self
    rw [marks, List.map_cons, spots,
      ih (h+1) (fun a mem => same a (List.mem_cons_of_mem _ mem))]
    by_cases eq : b = i ∧ k = j
    · rw [ite_eq_left eq, ite_eq_left (head.mp eq)]
    · rw [ite_eq_right eq, ite_eq_right (fun x => eq (head.mpr x))]

theorem pass_congr (R : DFA A B) (ks ks' : List (Kind × Nat)) (κ κ' : Kind)
    (u : List A) (j q : Nat)
    (same : ∀ o, spots (κ, o) ks 0 = spots (κ', o) ks' 0) :
    pass R ks κ u j q = pass R ks' κ' u j q := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih => rw [pass, pass, same j, ih]

theorem pass_blank (R : DFA A B) (ks : List (Kind × Nat)) (κ : Kind)
    (u : List A) (j q : Nat) (out : κ ∉ ks.map Prod.fst) :
    pass R ks κ u j q = R.silent u q := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih =>
    rw [pass, DFA.silent, ih, spots_none (κ, j) ks 0
      (fun mem => out (List.mem_map.mpr ⟨_, mem, rfl⟩))]

theorem pass_legal (R : DFA A B) (ks : List (Kind × Nat)) (κ : Kind)
    (u : List A) (j q : Nat) (hq : q < R.count) :
    pass R ks κ u j q < R.count := by
  induction u generalizing j q with
  | nil => exact hq
  | cons a u ih => exact ih _ _ (R.legal _ _ _ hq)

theorem chunk_pass (R : DFA A B) (cs : List (Nat × Nat)) (i : Nat)
    (ks : List (Kind × Nat)) (κ : Kind) (u : List A) (j q : Nat)
    (same : ∀ o, marks i o cs 0 = spots (κ, o) ks 0) :
    R.chunk cs i u j q = pass R ks κ u j q := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih => rw [DFA.chunk, pass, same j, ih]

theorem tour_append (R : DFA A B) (ks : List (Kind × Nat))
    (p r : List (Kind × List A)) (q : Nat) :
    tour R ks (p ++ r) q = tour R ks r (tour R ks p q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => exact ih _

theorem tour_legal (R : DFA A B) (ks : List (Kind × Nat))
    (p : List (Kind × List A)) (q : Nat) (hq : q < R.count) :
    tour R ks p q < R.count := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih => exact ih _ (pass_legal R ks a.1 a.2 0 q hq)

theorem scan_from (R : DFA A B) (P : List (Kind × List A))
    (nodup : (P.map Prod.fst).Nodup) (cs : List (Nat × Nat))
    (inside : ∀ c ∈ cs, c.1 < P.length) (pre suf : List (Kind × List A))
    (eq : P = pre ++ suf) (q : Nat) :
    R.scan cs (suf.map Prod.snd) pre.length q =
      tour R (cs.map (kind P)) suf q := by
  induction suf generalizing pre q with
  | nil => rfl
  | cons a suf ih =>
    obtain ⟨κ,u⟩ := a
    have lt : pre.length < P.length := by
      rw [eq, List.length_append, List.length_cons]; omega
    have here : P[pre.length] = (κ, u) := by
      simp only [eq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    have row (o : Nat) :
        marks pre.length o cs 0 = spots (κ, o) (cs.map (kind P)) 0 := by
      apply marks_spots
      intro c mem
      have inner := inside c mem
      have fst : (kind P c).1 = (P[c.1]).1 := by
        rw [kind, List.getElem?_eq_getElem inner]; rfl
      constructor
      · intro ⟨e1, e2⟩
        refine Prod.ext ?_ e2
        rw [fst]; simp only [e1, here]
      · intro e
        refine ⟨?_, congrArg Prod.snd e⟩
        have same : (P.map Prod.fst)[c.1]'(by rw [List.length_map]; exact inner)
            = (P.map Prod.fst)[pre.length]'(by rw [List.length_map]; exact lt) := by
          rw [List.getElem_map, List.getElem_map, ← fst, e, here]
        exact nodup.getElem_inj.mp same
    have rest := ih (pre ++ [(κ,u)]) (by rw [eq, List.append_assoc]; rfl)
      (pass R (cs.map (kind P)) κ u 0 q)
    rw [List.length_append] at rest
    rw [List.map_cons, DFA.scan, tour,
      chunk_pass R cs pre.length _ κ u 0 q row]
    exact rest

theorem scan_tour (R : DFA A B) (P : List (Kind × List A))
    (nodup : (P.map Prod.fst).Nodup) (cs : List (Nat × Nat))
    (inside : ∀ c ∈ cs, c.1 < P.length) (q : Nat) :
    R.scan cs (P.map Prod.snd) 0 q = tour R (cs.map (kind P)) P q :=
  scan_from R P nodup cs inside [] P rfl q

end Words.Unfold
