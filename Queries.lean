-- Degree of intrinsic queries
-- ===========================
-- Charge a tuple only when it is introduced. A join between two existing
-- tuples costs nothing, no matter how large its unmarked automaton is.
import Survey

namespace Words
noncomputable section
open scoped Classical

structure Family (B : Type) (d : Nat) where
  atCut : Cut → View B d
  pool : List (Slot d)
  nodup : pool.Nodup
  cover : ∀ x, Covers pool (atCut x)
  step : ∀ i x, Same i (atCut (cut i x)) (atCut x)

variable {A B : Type} {d : Nat}

theorem Degree.more_base {a b : List Nat} {f : Score}
    (h : Degree a d f) : Degree (a ++ b) d f := by
  induction h with
  | atom extra cost away =>
    refine .atom extra cost ?_
    intro i hi
    exact away i (fun hin => hi (List.mem_append.mpr (.inl hin)))
  | add _ _ l r => exact .add l r

namespace Family
variable (F : Family B d)

theorem live (s : Slot d) :
    Degree s.touch 0 (fun x => bit ((F.atCut x).live s)) := by
  refine .atom [] (Nat.le_refl 0) ?_
  intro i hi _ x
  exact congrArg bit (propext ((F.step i x).live s hi))

theorem label (s : Slot d) (b : Option B) :
    Degree s.touch 0 (fun x => bit ((F.atCut x).label s = b)) := by
  refine .atom [] (Nat.le_refl 0) ?_
  intro i hi _ x
  simp only [(F.step i x).label s hi]

theorem prev (s t : Slot d) :
    Degree (t.touch ++ s.touch) 0 (fun x => bit ((F.atCut x).prev s t)) := by
  refine .atom [] (Nat.le_refl 0) ?_
  intro i hi _ x
  simp only [List.mem_append, not_or] at hi
  exact congrArg bit (propext ((F.step i x).prev s t hi.2 hi.1))

theorem rank (s : Slot d) :
    Degree s.touch d (fun x => ((F.atCut x).pos s : Rat)) := by
  have eq : (fun x => ((F.atCut x).pos s : Rat)) =
      (fun x => sum F.pool (fun t => bit ((F.atCut x).less s t))) :=
    funext fun x => (rank_sum F.nodup (F.cover x) s).symm
  rw [eq]
  refine Degree.sum_list F.pool (fun t x => bit ((F.atCut x).less s t)) ?_
  intro t
  refine .atom t.touch t.cost ?_
  intro i hs ht x
  exact congrArg bit (propext ((F.step i x).less s t hs ht))

theorem hit (L : Nat) (s : Slot d) (P : Nat → Option B) :
    Degree s.touch (d*L)
      (fun x => bit (Hit P (L+1) (F.atCut x).word ((F.atCut x).pos s))) := by
  induction L generalizing s P with
  | zero =>
    have eq (x : Cut) : Hit P 1 (F.atCut x).word ((F.atCut x).pos s) ↔
        (F.atCut x).label s = P 0 := by
      rw [hit_step]; exact and_iff_left (fun j h => False.elim (Nat.not_lt_zero j h))
    simp only [eq, Nat.mul_zero]
    exact F.label s (P 0)
  | succ L ih =>
    let R := fun j => P (j+1)
    let g := fun x k => bit (Hit R (L+1) (F.atCut x).word k)
    let f := fun t x => bit ((F.atCut x).prev s t) * g x ((F.atCut x).pos t)
    have eq (x : Cut) :
        bit (Hit P (L+1+1) (F.atCut x).word ((F.atCut x).pos s)) =
          bit ((F.atCut x).label s = P 0) * sum F.pool (fun t => f t x) := by
      have h := (F.atCut x).pos_le s
      have k := one_rank F.nodup (F.cover x) ((F.atCut x).pos s - 1)
        (by omega) (g x)
      rw [hit_step, bit_and]
      exact congrArg (fun a => bit ((F.atCut x).label s = P 0) * a) k.symm
    rw [funext eq, Nat.mul_succ, Nat.add_comm (d*L) d]
    have r : Degree s.touch (d + d*L) (fun x => sum F.pool (fun t => f t x)) := by
      apply Degree.sum_list F.pool f
      intro t
      have prev := F.prev s t
      have rest := ih t R
      have weakened : Degree (t.touch ++ s.touch) (d*L)
          (fun x => g x ((F.atCut x).pos t)) := by
        exact rest.more_base
      have product := prev.mul weakened
      rw [Nat.zero_add] at product
      exact product.abstract t.cost
    have h := (F.label s (P 0)).mul r
    rw [Nat.zero_add] at h
    exact h

theorem length :
    Degree [] d (fun x => (((F.atCut x).word.length+1 : Nat) : Rat)) := by
  have eq := funext fun x => (length_sum F.nodup (F.cover x)).symm
  rw [eq]
  refine Degree.sum_list F.pool (fun t x => bit ((F.atCut x).live t)) ?_
  intro t
  refine .atom t.touch t.cost ?_
  intro i _ hi x
  exact congrArg bit (propext ((F.step i x).live t hi))

theorem query (P : Nat → Option B) (L k : Nat) (W : Rat → Rat) (poly : Poly k W) :
    Degree [] (d * (1 + L + k)) (fun x => measure P (L+1) W (F.atCut x).word) := by
  let f (s : Slot d) (x : Cut) := bit ((F.atCut x).live s) *
    entry P (L+1) W (F.atCut x).word ((F.atCut x).pos s)
  have eq (x : Cut) : measure P (L+1) W (F.atCut x).word =
      sum F.pool (fun s => f s x) :=
    (all_slots F.nodup (F.cover x) (entry P (L+1) W (F.atCut x).word)).symm
  rw [funext eq, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  refine Degree.sum_list F.pool f ?_
  intro s
  have h := (F.live s).mul ((F.hit L s P).mul (poly _ _ _ (F.rank s)))
  rw [Nat.zero_add] at h
  have ext : Degree (s.touch ++ []) (d*L + d*k) (f s) := by
    rw [List.append_nil]; exact h
  exact ext.abstract s.cost

end Family

theorem family_of_machine {M : Profile A} (T : Machine A B d M)
    (bs : List (Block M)) (r : List A) :
    ∃ F : Family B d, ∀ x, (F.atCut x).word = T.run (play bs r x).flatten := by
  obtain ⟨p,nd,cov⟩ := cover_all T bs r
  exact ⟨⟨fun x => T.view (play bs r x), p, nd, cov, T.locality bs r⟩,
    fun x => T.word _⟩

end
end Words
