-- List lemmas
-- ===========
-- Pigeonhole for a relation between two lists, the index of a number in a
-- filtered range, counts along a range cut at a point, all short lists over
-- a list of candidates, and a largest value of a bounded function.
namespace Words.Drop

variable {α β : Type}

theorem pigeon_onto [DecidableEq β] (ρ : α → β → Prop) (xs : List α)
    (zs : List β) (le : zs.length ≤ xs.length) (nd : xs.Nodup)
    (tot : ∀ a ∈ xs, ∃ b ∈ zs, ρ a b)
    (inj : ∀ a ∈ xs, ∀ a' ∈ xs, ∀ b, ρ a b → ρ a' b → a = a') :
    ∀ b ∈ zs, ∃ a ∈ xs, ρ a b := by
  induction xs generalizing zs with
  | nil =>
    intro b hb
    have := List.length_pos_of_mem hb
    simp only [List.length_nil] at le
    omega
  | cons x xs ih =>
    rcases tot x List.mem_cons_self with ⟨b, hb, hxb⟩
    rcases List.nodup_cons.mp nd with ⟨hx, nd'⟩
    have h := ih (zs.erase b)
      (by rw [List.length_erase_of_mem hb]; simp only [List.length_cons] at le; omega) nd'
      (fun a ha => by
        rcases tot a (List.mem_cons_of_mem _ ha) with ⟨b', hb', hab'⟩
        refine ⟨b', (List.mem_erase_of_ne ?_).mpr hb', hab'⟩
        intro e
        subst e
        exact hx (inj x List.mem_cons_self a (List.mem_cons_of_mem _ ha) b' hxb hab' ▸ ha))
      (fun a ha a' ha' => inj a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha'))
    intro b' hb'
    by_cases e : b' = b
    · exact ⟨x, List.mem_cons_self, e ▸ hxb⟩
    · rcases h b' ((List.mem_erase_of_ne e).mpr hb') with ⟨a, ha, hab⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem filter_range_get (c : Nat → Bool) (M p : Nat) (lt : p < M)
    (hp : c p = true) :
    ((List.range M).filter c)[(List.range p).countP c]? = some p := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : p < M
    · have e := ih h
      rcases List.getElem?_eq_some_iff.mp e with ⟨h', _⟩
      rw [List.getElem?_append_left h']
      exact e
    · have e : p = M := by omega
      subst e
      rw [List.countP_eq_length_filter,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.filter_cons_of_pos hp]
      rfl

theorem countP_mono_eq (p q : α → Bool) (l : List α)
    (imp : ∀ a ∈ l, p a = true → q a = true)
    (eq : l.countP p = l.countP q) : ∀ a ∈ l, q a = true → p a = true := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x l ih =>
    have hm : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun a ha => imp a (List.mem_cons_of_mem _ ha))
    have hx := imp x List.mem_cons_self
    rw [List.countP_cons, List.countP_cons] at eq
    intro a ha hq
    rcases List.mem_cons.mp ha with e | ha
    · subst e
      cases hpa : p a with
      | true => rfl
      | false =>
        simp only [hpa, hq, ite_true, Bool.false_eq_true, ite_false] at eq
        omega
    · refine ih (fun a ha => imp a (List.mem_cons_of_mem _ ha)) ?_ a ha hq
      cases hpx : p x with
      | false =>
        cases hqx : q x with
        | false => simp only [hpx, hqx, Bool.false_eq_true, ite_false] at eq; omega
        | true => simp only [hpx, hqx, Bool.false_eq_true, ite_false, ite_true] at eq; omega
      | true =>
        simp only [hpx, hx hpx, ite_true] at eq
        omega

def tuples (cand : List α) : Nat → List (List α)
  | 0 => [[]]
  | j+1 => tuples cand j ++ cand.flatMap (fun c => (tuples cand j).map (c :: ·))

theorem mem_tuples (cand : List α) (j : Nat) (cs : List α)
    (all : ∀ c ∈ cs, c ∈ cand) (le : cs.length ≤ j) : cs ∈ tuples cand j := by
  induction j generalizing cs with
  | zero =>
    cases cs with
    | nil => exact List.mem_singleton.mpr rfl
    | cons c cs => simp only [List.length_cons] at le; omega
  | succ j ih =>
    cases cs with
    | nil => exact List.mem_append_left _ (ih [] (fun _ h => nomatch h) (Nat.zero_le _))
    | cons c cs =>
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, all c List.mem_cons_self,
        List.mem_map.mpr ⟨cs, ih cs (fun a ha => all a (List.mem_cons_of_mem _ ha)) ?_, rfl⟩⟩)
      simp only [List.length_cons] at le
      omega

private theorem prods (cand : List α) (l : List (List α)) :
    (cand.flatMap (fun c => l.map (c :: ·))).length = cand.length * l.length := by
  induction cand with
  | nil => exact (Nat.zero_mul _).symm
  | cons c cand ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem tuples_length (cand : List α) (j : Nat) :
    (tuples cand j).length ≤ (cand.length + 1) ^ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have h := Nat.mul_le_mul_left cand.length ih
    rw [tuples, List.length_append, prods, Nat.pow_succ, Nat.mul_succ,
      Nat.mul_comm _ cand.length]
    omega

theorem decide_and_bool {a c : Prop} {x : Bool} {_ : Decidable a} {_ : Decidable c}
    (h : a ↔ x = true ∧ c) : decide a = (x && decide c) := by
  cases x <;> by_cases hc : c <;> simp [h, hc]

theorem option_ext {x y : Option α} (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | some a => exact ((h a).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some b => exact (h b).mpr rfl

theorem two_of_len : ∀ (l : List α), l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩

theorem countP_below (c d : Nat → Bool) (p : Nat) : ∀ (M : Nat), p ≤ M →
    (∀ i, i < M → d i = (c i && decide (i < p))) →
    (List.range M).countP d = (List.range p).countP c
  | 0, le, _ => by rw [Nat.le_zero.mp le]; rfl
  | M+1, le, h => by
    by_cases e : p = M + 1
    · rw [e]
      refine List.countP_congr fun i hi => ?_
      have lt := List.mem_range.mp hi
      rw [h i lt, decide_eq_true (e ▸ lt), Bool.and_true]
    · have last : d M = false := by
        rw [h M (Nat.lt_succ_self M), decide_eq_false (by omega), Bool.and_false]
      rw [List.range_succ, List.countP_append, List.countP_singleton, last,
        countP_below c d p M (by omega) fun i hi => h i (Nat.lt_succ_of_lt hi)]
      rfl

theorem countP_split (c : Nat → Bool) (a : Nat) : ∀ (M : Nat), a < M →
    (List.range M).countP c = (List.range a).countP c + (if c a = true then 1 else 0) +
      (List.range M).countP (fun i => c i && decide (a < i))
  | M+1, lt => by
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_singleton,
      List.countP_singleton]
    by_cases e : a = M
    · have none : (List.range M).countP (fun i => c i && decide (a < i)) = 0 :=
        List.countP_eq_zero.mpr fun i hi => by
          rw [decide_eq_false (by have := List.mem_range.mp hi; omega), Bool.and_false]
          exact Bool.false_ne_true
      rw [none, decide_eq_false (by omega), Bool.and_false, e]
      rfl
    · rw [countP_split c a M (by omega), decide_eq_true (by omega), Bool.and_true]
      omega

theorem exists_max_nat (Q : α → Prop) (f : α → Nat) : ∀ (b : Nat),
    (∀ a, Q a → f a < b) → (∃ a, Q a) → ∃ a, Q a ∧ ∀ a', Q a' → f a' ≤ f a
  | 0, bound, ⟨a, h⟩ => nomatch bound a h
  | b+1, bound, ne => by
    by_cases top : ∃ a, Q a ∧ f a = b
    · obtain ⟨a, h, e⟩ := top
      exact ⟨a, h, fun a' h' => by have := bound a' h'; omega⟩
    · exact exists_max_nat Q f b (fun a h => by
        have := bound a h
        have : f a ≠ b := fun e => top ⟨a, h, e⟩
        omega) ne

theorem flat_length (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a (List.mem_cons_self ..)
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    omega

end Words.Drop
