-- Counting slots by nested sums
-- =============================
-- The census of a property is the number of slots that have it, among the
-- slots with a tag below T and at most k coordinates (g, y) with g < r and
-- y < n g. It is a sum over tags, over arities, and over one coordinate at
-- a time. On a list without repeats that holds every slot with the
-- property, the census is the count along the list.
import Akin
import Gauge

namespace Words.Drop
noncomputable section
open scoped Classical

variable {k : Nat} {r T : Nat} {n : Nat → Nat}

def mk (tag : Nat) (cs : List (Nat × Nat)) : Slot k :=
  if h : cs.length ≤ k then ⟨tag, cs, h⟩ else ⟨tag, [], Nat.zero_le k⟩

def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N+1 => nsum f N + f N

def tot (p : Slot k → Prop) (r : Nat) (n : Nat → Nat) (tag : Nat) :
    Nat → List (Nat × Nat) → Nat
  | 0, cs => if p (mk tag cs) then 1 else 0
  | j+1, cs => nsum (fun g => nsum (fun y => tot p r n tag j (cs ++ [(g, y)])) (n g)) r

def census (r T k : Nat) (p : Slot k → Prop) (n : Nat → Nat) : Nat :=
  nsum (fun tag => nsum (fun j => tot p r n tag j []) (k+1)) T

def Fits (r : Nat) (n : Nat → Nat) (s : Slot k) : Prop :=
  ∀ c ∈ s.coords, c.1 < r ∧ c.2 < n c.1

-- Slots from lists
-- ----------------

theorem mk_tag (tag : Nat) (cs : List (Nat × Nat)) : (mk tag cs : Slot k).tag = tag := by
  unfold mk; split <;> rfl

theorem mk_coords {tag : Nat} {cs : List (Nat × Nat)} (h : cs.length ≤ k) :
    (mk tag cs : Slot k).coords = cs := by
  unfold mk; rw [dite_eq_left h]

theorem mk_self (s : Slot k) : mk s.tag s.coords = s := by
  unfold mk; rw [dite_eq_left s.arity]

-- Sums
-- ----

theorem nsum_congr {a b : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → a i = b i) →
    nsum a N = nsum b N
  | 0, _ => rfl
  | N+1, h => by
    rw [nsum, nsum, h N (Nat.lt_succ_self N),
      nsum_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem nsum_zero {a : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → a i = 0) → nsum a N = 0
  | 0, _ => rfl
  | N+1, h => by
    rw [nsum, h N (Nat.lt_succ_self N), nsum_zero fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem nsum_single {a : Nat → Nat} (j : Nat) : ∀ {N : Nat}, j < N →
    (∀ i, i < N → i ≠ j → a i = 0) → nsum a N = a j
  | N+1, lt, h => by
    rw [nsum]
    by_cases e : j = N
    · rw [nsum_zero fun i hi => h i (Nat.lt_succ_of_lt hi) (by omega), e, Nat.zero_add]
    · rw [h N (Nat.lt_succ_self N) (fun x => e x.symm), Nat.add_zero]
      exact nsum_single j (by omega) fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem nsum_add (a b : Nat → Nat) : ∀ (N : Nat),
    nsum (fun i => a i + b i) N = nsum a N + nsum b N
  | 0 => rfl
  | N+1 => by rw [nsum, nsum, nsum, nsum_add a b N]; omega

theorem nsum_rel (𝔤 : Gauge) {a b : Nat → Nat} : ∀ {N : Nat},
    (∀ i, i < N → 𝔤.rel (a i) (b i)) → 𝔤.rel (nsum a N) (nsum b N)
  | 0, _ => 𝔤.refl 0
  | N+1, h => 𝔤.add _ _ _ _ (nsum_rel 𝔤 fun i hi => h i (Nat.lt_succ_of_lt hi))
    (h N (Nat.lt_succ_self N))

theorem nsum_isum (f : Nat → Nat) : ∀ (N : Nat),
    nsum f N = isum (fun x => f x.toNat) 0 N
  | 0 => rfl
  | N+1 => by rw [nsum, isum, nsum_isum f N, Int.zero_add, Int.toNat_natCast]

-- The census of one slot, of none, of a union
-- -------------------------------------------

theorem tot_congr {p q : Slot k → Prop} (h : ∀ s, p s ↔ q s) (tag : Nat) :
    ∀ (j : Nat) (cs : List (Nat × Nat)), tot p r n tag j cs = tot q r n tag j cs
  | 0, _ => ite_congr (propext (h _)) (fun _ => rfl) (fun _ => rfl)
  | j+1, _ => nsum_congr fun _ _ => nsum_congr fun _ _ => tot_congr h tag j _

theorem tot_zero {p : Slot k → Prop} (tag : Nat) : ∀ (j : Nat) (cs : List (Nat × Nat)),
    (∀ rest : List (Nat × Nat), rest.length = j → ¬p (mk tag (cs ++ rest))) →
    tot p r n tag j cs = 0
  | 0, cs, h => ite_eq_right (by have := h [] rfl; rwa [List.append_nil] at this)
  | j+1, cs, h => nsum_zero fun g _ => nsum_zero fun y _ =>
    tot_zero tag j _ fun rest len => by
      rw [List.append_assoc]
      exact h ((g, y) :: rest) (by rw [List.length_cons, len])

theorem tot_add {p q : Slot k → Prop} (apart : ∀ s, p s → q s → False) (tag : Nat) :
    ∀ (j : Nat) (cs : List (Nat × Nat)),
    tot (fun s => p s ∨ q s) r n tag j cs = tot p r n tag j cs + tot q r n tag j cs
  | 0, cs => by
    unfold tot
    by_cases a : p (mk tag cs)
    · rw [ite_eq_left (.inl a), ite_eq_left a, ite_eq_right (apart _ a)]
    · by_cases b : q (mk tag cs)
      · rw [ite_eq_left (.inr b), ite_eq_right a, ite_eq_left b]
      · rw [ite_eq_right (fun x => x.elim a b), ite_eq_right a, ite_eq_right b]
  | j+1, cs => by
    unfold tot
    rw [← nsum_add]
    refine nsum_congr fun g _ => ?_
    rw [← nsum_add]
    exact nsum_congr fun y _ => tot_add apart tag j _

theorem mk_inj {tag : Nat} {cs ds : List (Nat × Nat)} (hc : cs.length ≤ k)
    (hd : ds.length ≤ k) (e : (mk tag cs : Slot k) = mk tag ds) : cs = ds := by
  have a := congrArg Slot.coords e
  rwa [mk_coords hc, mk_coords hd] at a

theorem tot_one (tag : Nat) : ∀ (j : Nat) (cs rest : List (Nat × Nat)),
    rest.length = j → cs.length + j ≤ k → (∀ c ∈ rest, c.1 < r ∧ c.2 < n c.1) →
    tot (fun s : Slot k => s = mk tag (cs ++ rest)) r n tag j cs = 1
  | 0, cs, [], _, _, _ => ite_eq_left (by rw [List.append_nil])
  | j+1, cs, c :: rest, len, le, fit => by
    have fc := fit c (List.mem_cons_self ..)
    rw [List.length_cons] at len
    have l1 : (cs ++ c :: rest).length ≤ k := by
      rw [List.length_append, List.length_cons]; omega
    have off (g y : Nat) (rest' : List (Nat × Nat)) (len' : rest'.length = j)
        (eq : (mk tag (cs ++ [(g, y)] ++ rest') : Slot k) = mk tag (cs ++ c :: rest)) :
        (g, y) = c := by
      have l2 : (cs ++ [(g, y)] ++ rest').length ≤ k := by
        rw [List.length_append, List.length_append, List.length_singleton]; omega
      have a := mk_inj l2 l1 eq
      rw [List.append_assoc] at a
      exact (List.cons.inj (List.append_cancel_left a)).1
    unfold tot
    rw [nsum_single c.1 fc.1, nsum_single c.2 fc.2]
    · have e : cs ++ c :: rest = (cs ++ [(c.1, c.2)]) ++ rest := by
        rw [List.append_assoc]; rfl
      rw [e]
      exact tot_one tag j _ rest (Nat.succ.inj len)
        (by rw [List.length_append, List.length_singleton]; omega)
        fun d hd => fit d (List.mem_cons_of_mem _ hd)
    · intro y _ ne
      exact tot_zero tag j _ fun rest' len' eq =>
        ne (congrArg Prod.snd (off c.1 y rest' len' eq))
    · intro g _ ne
      exact nsum_zero fun y _ => tot_zero tag j _ fun rest' len' eq =>
        ne (congrArg Prod.fst (off g y rest' len' eq))

theorem census_congr {p q : Slot k → Prop} (h : ∀ s, p s ↔ q s) :
    census r T k p n = census r T k q n :=
  nsum_congr fun tag _ => nsum_congr fun j _ => tot_congr h tag j []

theorem census_zero {p : Slot k → Prop} (h : ∀ s, ¬p s) : census r T k p n = 0 :=
  nsum_zero fun tag _ => nsum_zero fun j _ => tot_zero tag j [] fun _ _ => h _

theorem census_add {p q : Slot k → Prop} (apart : ∀ s, p s → q s → False) :
    census r T k (fun s => p s ∨ q s) n = census r T k p n + census r T k q n := by
  unfold census
  rw [← nsum_add]
  refine nsum_congr fun tag _ => ?_
  rw [← nsum_add]
  exact nsum_congr fun j _ => tot_add apart tag j []

theorem census_one (s : Slot k) (tag : s.tag < T) (fit : Fits r n s) :
    census r T k (fun t => t = s) n = 1 := by
  unfold census
  rw [nsum_single s.tag tag, nsum_single s.coords.length (Nat.lt_succ_of_le s.arity)]
  · have := tot_one (k := k) (r := r) (n := n) s.tag s.coords.length [] s.coords rfl
      (by rw [List.length_nil, Nat.zero_add]; exact s.arity) fit
    rwa [List.nil_append, mk_self] at this
  · intro j lt ne
    refine tot_zero s.tag j [] fun rest len eq => ne ?_
    rw [← eq, List.nil_append, mk_coords (by omega), len]
  · intro tag' _ ne
    refine nsum_zero fun j _ => tot_zero tag' j [] fun rest _ eq => ne ?_
    rw [← eq, mk_tag]

theorem census_eq (p : Slot k → Prop) : ∀ (b : List (Slot k)), b.Nodup →
    (∀ s ∈ b, s.tag < T ∧ Fits r n s) →
    census r T k (fun s => p s ∧ s ∈ b) n = b.countP (fun s => decide (p s))
  | [], _, _ => census_zero fun s h => nomatch h.2
  | a :: b, nd, fit => by
    have nd' := List.nodup_cons.mp nd
    have ih := census_eq p b nd'.2 fun s hs => fit s (List.mem_cons_of_mem _ hs)
    have split : ∀ s, (p s ∧ s ∈ a :: b) ↔ ((p s ∧ s = a) ∨ (p s ∧ s ∈ b)) := fun s => by
      rw [List.mem_cons, and_or_left]
    have apart : ∀ s, (p s ∧ s = a) → (p s ∧ s ∈ b) → False :=
      fun s x y => nd'.1 (x.2 ▸ y.2)
    rw [census_congr split, census_add apart, ih,
      List.countP_cons, Nat.add_comm]
    congr 1
    by_cases h : p a
    · have fa := fit a (List.mem_cons_self ..)
      rw [ite_eq_left (decide_eq_true h), census_congr (q := fun t => t = a)
        fun s => ⟨fun x => x.2, fun x => ⟨x ▸ h, x⟩⟩]
      exact census_one a fa.1 fa.2
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h)]
      exact census_zero fun s x => h (x.2 ▸ x.1)

end
end Words.Drop
