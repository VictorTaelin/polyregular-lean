-- Ramsey's theorem for pairs
-- ==========================
-- Color the pairs i < j of natural numbers with m colors. Among the first
-- ramsey m k numbers there are k+1 whose pairs all have one color.
import Init

namespace Words.Cover

def ramsey (m k : Nat) : Nat := (m + 1) ^ (m * k + 1)

-- Pigeonhole: a list longer than m * b whose elements take values below m
-- has more than b elements of one value.
theorem pigeon {α : Type} (f : α → Nat) (b : Nat) : ∀ (m : Nat) (l : List α),
    (∀ x, x ∈ l → f x < m) → m * b < l.length →
    ∃ c, c < m ∧ b < (l.filter (fun x => f x == c)).length
  | 0, [], _, big => absurd big (by rw [Nat.zero_mul]; exact Nat.lt_irrefl 0)
  | 0, x :: _, low, _ => absurd (low x List.mem_cons_self) (Nat.not_lt_zero _)
  | m+1, l, low, big => by
    by_cases h : b < (l.filter (fun x => f x == m)).length
    · exact ⟨m, Nat.lt_succ_self m, h⟩
    · have len := List.length_eq_countP_add_countP (fun x => f x == m) (l := l)
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at len
      rw [Nat.succ_mul] at big
      have ⟨c, hc, hb⟩ := pigeon f b m (l.filter (fun x => ¬(f x == m)))
        (fun x hx => by
          have ⟨hl, ne⟩ := List.mem_filter.mp hx
          have := low x hl
          have : f x ≠ m := fun e => of_decide_eq_true ne (beq_iff_eq.mpr e)
          omega)
        (by omega)
      exact ⟨c, Nat.lt_succ_of_lt hc,
        Nat.lt_of_lt_of_le hb (List.filter_sublist.filter _).length_le⟩

-- Greedy picks: from (m+1)^n increasing candidates take n vertices, each
-- with a color that all its pairs with the later picks have.
theorem greedy (m : Nat) (color : Nat → Nat → Nat) (few : ∀ i j, i < j → color i j < m) :
    ∀ (n : Nat) (l : List Nat), l.Pairwise (· < ·) → (m + 1) ^ n ≤ l.length →
    ∃ q : List (Nat × Nat), q.length = n ∧ (∀ x, x ∈ q → x.1 ∈ l ∧ x.2 < m) ∧
      q.Pairwise (fun x y => x.1 < y.1 ∧ color x.1 y.1 = x.2)
  | 0, _, _, _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | n+1, [], _, big => absurd big (Nat.not_le_of_gt (Nat.pow_pos (Nat.succ_pos m)))
  | n+1, v :: t, inc, big => by
    have ⟨lt, inc'⟩ := List.pairwise_cons.mp inc
    have pos : 0 < (m + 1) ^ n := Nat.pow_pos (Nat.succ_pos m)
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (few 0 1 Nat.zero_lt_one)
    have := Nat.le_mul_of_pos_right m pos
    rw [Nat.pow_succ, List.length_cons, Nat.mul_succ, Nat.mul_comm] at big
    have ⟨c, hc, hb⟩ := pigeon (color v) ((m + 1) ^ n - 1) m t
      (fun x hx => few v x (lt x hx)) (by rw [Nat.mul_sub_one]; omega)
    have ⟨q, len, mem, pw⟩ := greedy m color few n (t.filter (fun x => color v x == c))
      (inc'.filter _) (by omega)
    exact ⟨(v, c) :: q, by rw [List.length_cons, len],
      fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ⟨List.mem_cons_self, hc⟩)
        (fun h => ⟨List.mem_cons_of_mem v (List.mem_filter.mp (mem x h).1).1, (mem x h).2⟩),
      List.pairwise_cons.mpr ⟨fun y hy =>
        have ⟨ht, e⟩ := List.mem_filter.mp (mem y hy).1
        ⟨lt _ ht, beq_iff_eq.mp e⟩, pw⟩⟩

theorem ramsey_spec (m k : Nat) (color : Nat → Nat → Nat)
    (few : ∀ i j, i < j → color i j < m) :
    ∃ (c : Nat) (p : Nat → Nat), (∀ a, a < k → p a < p (a+1)) ∧
      p k ≤ ramsey m k ∧ ∀ a b, a < b → b ≤ k → color (p a) (p b) = c := by
  have ⟨q, len, mem, pw⟩ := greedy m color few (m * k + 1) (List.range (ramsey m k))
    List.pairwise_lt_range (Nat.le_of_eq List.length_range.symm)
  have ⟨c, _, hb⟩ := pigeon (fun x : Nat × Nat => x.2) k m q (fun x hx => (mem x hx).2)
    (by omega)
  have pwr := List.pairwise_iff_getElem.mp (pw.filter (fun x => x.2 == c))
  have memr := fun x =>
    (List.mem_filter (p := fun x : Nat × Nat => x.2 == c) (as := q) (x := x)).mp
  generalize q.filter (fun x => x.2 == c) = r at hb pwr memr
  have get (a : Nat) (h : a ≤ k) : r[a]! = r[a]'(by omega) := getElem!_pos r a (by omega)
  refine ⟨c, fun a => r[a]!.1, fun a h => ?_, ?_, fun a b ab bk => ?_⟩
  · show r[a]!.1 < r[a+1]!.1
    rw [get a (by omega), get (a+1) (by omega)]
    exact (pwr a (a+1) _ _ (Nat.lt_succ_self a)).1
  · show r[k]!.1 ≤ ramsey m k
    rw [get k (Nat.le_refl k)]
    exact Nat.le_of_lt (List.mem_range.mp (mem _ (memr _ (List.getElem_mem _)).1).1)
  · show color r[a]!.1 r[b]!.1 = c
    rw [get a (by omega), get b bk, (pwr a b _ _ ab).2]
    exact beq_iff_eq.mp (memr _ (List.getElem_mem _)).2

end Words.Cover
