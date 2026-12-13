-- At most rank many corrections
-- =============================
-- A scheme values words from states. Reading a word v first, the value
-- splits into that of the quiet state, which keeps the rank, and those of
-- finitely many louder states of smaller rank. The value at the quiet
-- state depends on v through finitely many functions f k v, and on a set
-- H of words those functions at u ++ [a] are combinations of their values
-- on H. Then a combination of values of states of rank at most n that
-- vanishes on the words made of n + 1 words of H with at most one letter
-- between two of them vanishes on every word.
import Matrices

namespace Words.Cover

structure Scheme (A σ : Type) where
  rank : σ → Nat
  quiet : σ → List A → σ
  loud : σ → List A → List σ
  val : σ → List A → Rat
  split : ∀ s v w, val s (v ++ w) =
    val (quiet s v) w + sum (loud s v) (fun s' => val s' w)
  lower : ∀ s v, ∀ s' ∈ loud s v, rank s' < rank s

variable {A σ τ κ : Type}

def Reach (H : List A → Prop) : Nat → List A → Prop
  | 0, z => H z
  | n+1, z => ∃ u z', H u ∧ Reach H n z' ∧ (z = u ++ z' ∨ ∃ a, z = u ++ a :: z')

def Scheme.value (S : Scheme A σ) (X : List (Rat × σ)) (w : List A) : Rat :=
  sum X (fun p => p.1 * S.val p.2 w)

def Scheme.join (S : Scheme A σ) (T : Scheme A τ) : Scheme A (σ ⊕ τ) where
  rank := Sum.elim S.rank T.rank
  quiet s v := s.elim (fun s => .inl (S.quiet s v)) (fun s => .inr (T.quiet s v))
  loud s v := s.elim (fun s => (S.loud s v).map .inl) (fun s => (T.loud s v).map .inr)
  val := Sum.elim S.val T.val
  split s v w := by
    cases s with
    | inl s => exact (S.split s v w).trans (congrArg _
        (sum_map (S.loud s v) Sum.inl (fun s' => Sum.elim S.val T.val s' w)).symm)
    | inr s => exact (T.split s v w).trans (congrArg _
        (sum_map (T.loud s v) Sum.inr (fun s' => Sum.elim S.val T.val s' w)).symm)
  lower s v s' h := by
    cases s with
    | inl s => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact S.lower s v t ht
    | inr s => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact T.lower s v t ht

-- The value of a joint scheme is the sum of the two values.
theorem Scheme.join_value (S : Scheme A σ) (T : Scheme A τ) (X : List (Rat × σ))
    (Y : List (Rat × τ)) (w : List A) :
    (S.join T).value (X.map (fun p => (p.1, .inl p.2)) ++
      Y.map (fun p => (p.1, .inr p.2))) w = S.value X w + T.value Y w := by
  unfold Scheme.value
  rw [sum_append, sum_map, sum_map]
  rfl

-- Reach grows with H, and holds the words of H at every n.
theorem reach_mono {H G : List A → Prop} (le : ∀ z, H z → G z) :
    ∀ n z, Reach H n z → Reach G n z
  | 0, z, h => le z h
  | n+1, _, ⟨u, z', hu, hz, e⟩ => ⟨u, z', le u hu, reach_mono le n z' hz, e⟩

theorem reach_base {H : List A → Prop} (empty : H []) :
    ∀ n z, H z → Reach H n z
  | 0, _, h => h
  | n+1, z, h => ⟨z, [], h, reach_base empty n [] empty, .inl (List.append_nil z).symm⟩

-- The louder states met when a combination X read at v is replaced by the
-- combination l of readings: those of v, minus those of the words of l.
def Scheme.corr (S : Scheme A σ) (l : List (Rat × List A)) (v : List A)
    (X : List (Rat × σ)) : List (Rat × σ) :=
  X.flatMap (fun p => (S.loud p.2 v).map (fun s => (p.1, s)) ++
    l.flatMap (fun q => (S.loud p.2 q.2).map (fun s => (-(q.1 * p.1), s))))

theorem Scheme.corr_rank (S : Scheme A σ) (l : List (Rat × List A)) (v : List A)
    (X : List (Rat × σ)) : ∀ r ∈ S.corr l v X, ∃ p ∈ X, S.rank r.2 < S.rank p.2 := by
  intro r hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
  refine ⟨p, hp, ?_⟩
  cases List.mem_append.mp hr with
  | inl h => obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h; exact S.lower _ _ s hs
  | inr h =>
    obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact S.lower _ _ s hs

section
variable (S : Scheme A σ) (K : List κ) (f : κ → List A → Rat)
  (poly : ∀ s w, ∃ c : κ → Rat,
    ∀ v, S.val (S.quiet s v) w = sum K (fun k => c k * f k v))
  (l : List (Rat × List A)) (v : List A)
  (dens : ∀ k ∈ K, f k v = sum l (fun p => p.1 * f k p.2))
include poly dens

-- Where the functions f k at v are the combination l of their values, so
-- is the value at the quiet state, and the value of X up to louder states.
theorem Scheme.quiet_step (s : σ) (z : List A) :
    S.val (S.quiet s v) z = sum l (fun q => q.1 * S.val (S.quiet s q.2) z) := by
  obtain ⟨c, hc⟩ := poly s z
  rw [hc v, sum_congr (fun k hk => congrArg (c k * ·) (dens k hk))]
  simp only [hc, ← sum_mul]
  rw [sum_swap]
  exact sum_congr (fun q _ => sum_congr (fun k _ => by grind))

theorem Scheme.step (X : List (Rat × σ)) (z : List A) :
    S.value X (v ++ z) =
    sum l (fun q => q.1 * S.value X (q.2 ++ z)) + S.value (S.corr l v X) z := by
  unfold Scheme.value Scheme.corr
  simp only [← sum_mul]
  rw [sum_swap, sum_flat, ← sum_add]
  apply sum_congr
  intro p _
  rw [sum_append, sum_map, sum_flat]
  simp only [sum_map, S.split, sum_mul]
  rw [S.quiet_step K f poly l v dens p.2 z, Rat.mul_add]
  refine (by grind : ∀ a b c d : Rat, a = b + d → a + c = b + (c + d)) _ _ _ _ ?_
  rw [← sum_mul, ← sum_add]
  exact sum_congr (fun q _ => by grind)

end

-- The claim after any word u of H, by induction on n and then on w.
theorem Scheme.vanish (S : Scheme A σ) (H : List A → Prop) (K : List κ)
    (f : κ → List A → Rat) (empty : H [])
    (poly : ∀ s w, ∃ c : κ → Rat,
      ∀ v, S.val (S.quiet s v) w = sum K (fun k => c k * f k v))
    (dens : ∀ u a, H u → ∃ l : List (Rat × List A), (∀ p ∈ l, H p.2) ∧
      ∀ k ∈ K, f k (u ++ [a]) = sum l (fun p => p.1 * f k p.2))
    (n : Nat) : ∀ X : List (Rat × σ), (∀ p ∈ X, S.rank p.2 ≤ n) →
    (∀ z, Reach H n z → S.value X z = 0) → ∀ w u, H u → S.value X (u ++ w) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X small zero w
    induction w with
    | nil => intro u hu; rw [List.append_nil]; exact zero u (reach_base empty n u hu)
    | cons a w iw =>
      intro u hu
      obtain ⟨l, lh, ld⟩ := dens u a hu
      have id := S.step K f poly l (u ++ [a]) ld X
      have e (z : List A) : (u ++ [a]) ++ z = u ++ a :: z := List.append_assoc u [a] z
      have none (z : List A) (h : ∀ q ∈ l, S.value X (q.2 ++ z) = 0) :
          sum l (fun q => q.1 * S.value X (q.2 ++ z)) = 0 :=
        sum_none (fun q hq => by rw [h q hq, Rat.mul_zero])
      rw [← e, id w, none w (fun q hq => iw q.2 (lh q hq)), Rat.zero_add]
      have low := S.corr_rank l (u ++ [a]) X
      cases n with
      | zero =>
        exact sum_none (fun r hr => by
          obtain ⟨p, hp, lt⟩ := low r hr; have := small p hp; omega)
      | succ m =>
        refine ih m (Nat.lt_succ_self m) _ ?_ ?_ w [] empty
        · intro r hr
          obtain ⟨p, hp, lt⟩ := low r hr
          have := small p hp
          omega
        · intro z hz
          have i := id z
          rw [zero _ ⟨u, z, hu, hz, .inr ⟨a, e z⟩⟩,
            none z (fun q hq => zero _ ⟨q.2, z, lh q hq, hz, .inl rfl⟩), Rat.zero_add] at i
          exact i.symm


theorem Scheme.correct (S : Scheme A σ) (H : List A → Prop) (K : List κ)
    (f : κ → List A → Rat) (empty : H [])
    (poly : ∀ s w, ∃ c : κ → Rat,
      ∀ v, S.val (S.quiet s v) w = sum K (fun k => c k * f k v))
    (dens : ∀ u a, H u → ∃ l : List (Rat × List A), (∀ p ∈ l, H p.2) ∧
      ∀ k ∈ K, f k (u ++ [a]) = sum l (fun p => p.1 * f k p.2))
    (n : Nat) (X : List (Rat × σ)) (small : ∀ p ∈ X, S.rank p.2 ≤ n)
    (zero : ∀ z, Reach H n z → S.value X z = 0) (w : List A) :
    S.value X w = 0 :=
  S.vanish H K f empty poly dens n X small zero w [] empty

end Words.Cover
