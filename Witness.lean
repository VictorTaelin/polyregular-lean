-- Finite witness theorem
-- ======================
-- Different machines may have different tuple dimensions and profiles.
-- Comparison uses only their output words. No origins need correspond.
import Budget
import Queries

namespace Words

variable {A B : Type} {d e : Nat} {M N : Profile A}

def Profile.pair (M N : Profile A) (w : List A) : Nat :=
  M.run w * N.size + N.run w

theorem Profile.lt_pair (M N : Profile A) (u v : List A)
    (h : M.run u < M.run v) : M.pair N u < M.pair N v := by
  have a := Nat.mul_le_mul_right N.size h
  rw [Nat.succ_mul] at a
  have b := N.bound u
  unfold pair
  omega

theorem Profile.pair_eq (M N : Profile A) (u v : List A)
    (eq : M.pair N u = M.pair N v) : M.run u = M.run v ∧ N.run u = N.run v := by
  have left : M.run u = M.run v := by
    have h : ¬M.run u < M.run v := fun lt => (Nat.ne_of_lt (M.lt_pair N u v lt)) eq
    have k : ¬M.run v < M.run u := fun lt => (Nat.ne_of_lt (M.lt_pair N v u lt)) eq.symm
    omega
  unfold pair at eq
  rw [left] at eq
  exact ⟨left, by omega⟩

def Profile.product (M N : Profile A) : Profile A where
  size := M.size * N.size
  run := M.pair N
  bound w := by
    have le := Nat.mul_le_mul_right N.size (M.bound w)
    rw [Nat.succ_mul] at le
    unfold pair
    have := N.bound w
    omega
  right u v z h := by
    obtain ⟨a,b⟩ := M.pair_eq N u v h
    unfold pair
    rw [M.right u v z a, N.right u v z b]

def Machine.refine (T : Machine A B d M) (N : Profile A)
    (fine : ∀ u v, N.run u = N.run v → M.run u = M.run v) : Machine A B d N where
  run := T.run
  view := T.view
  word := T.word
  blank p u v z h := T.blank p u v z (fine u v h)

def Quadratic (T : Machine A B d M) (a : Nat) : Prop :=
  ∀ w : List A, 0 < w.length → (T.run w).length ≤ a * w.length * w.length

def bound (M N : Profile A) (d e a : Nat) : Nat :=
  limit (M.size*N.size+2) (max 1 (max d e)) a

theorem compare_cube {s j D C : Nat} (f : Family B d) (g : Family B e)
    (fd : d ≤ D) (gd : e ≤ D) (cp : 0 < C) (fit : cost D C j < s)
    (off : ∀ i, i < s → ∀ x, (f.atCut (cut i x)).word = (g.atCut (cut i x)).word)
    (top : Cut)
    (growth : ((f.atCut top).word.length : Rat) ≤ ((j : Rat)+1)^2 * (C : Rat)^2) :
    (f.atCut top).word = (g.atCut top).word := by
  have room := Nat.lt_of_le_of_lt (cost_gt C j) fit
  have sizes := (f.length.weaken fd).unique (g.length.weaken gd) room
    (fun i h x => by simp only [off i h x])
  have eq := congrFun sizes top
  have same : (f.atCut top).word.length = (g.atCut top).word.length := by
    have ab := Rat.natCast_inj.mp eq
    omega
  apply distinguished j C cp same growth
  intro P W poly
  have left : Degree [] (cost D C j)
      (fun x => measure P (window C+1) W (f.atCut x).word) :=
    (f.query P (window C) _ W poly).weaken (Nat.mul_le_mul_right _ fd)
  have right : Degree [] (cost D C j)
      (fun x => measure P (window C+1) W (g.atCut x).word) :=
    (g.query P (window C) _ W poly).weaken (Nat.mul_le_mul_right _ gd)
  exact congrFun (left.unique right fit (fun i h x => by simp only [off i h x])) top

theorem shorten {D a : Nat} (T : Machine A B d M) (U : Machine A B e M)
    (fd : d ≤ D) (gd : e ≤ D) (dp : 0 < D) (ap : 0 < a) (quad : Quadratic T a)
    (w : List A) (long : limit (M.size+2) D a < w.length)
    (short : ∀ v : List A, v.length < w.length → T.run v = U.run v) :
    T.run w = U.run w := by
  let b := M.size+2
  have bp : 0 < b := by unfold b; omega
  obtain ⟨bs,r,sz,all⟩ := split_blocks M w (w.length/b) (Nat.div_mul_le_self _ _)
  obtain ⟨f, feq⟩ := family_of_machine T bs r
  obtain ⟨g, geq⟩ := family_of_machine U bs r
  let top : Cut := fun _ => true
  have keep : (play bs r top).flatten = w := (play_full bs r).trans all
  have ft : (f.atCut top).word = T.run w := by rw [feq, keep]
  have gt : (g.atCut top).word = U.run w := by rw [geq, keep]
  have off (i : Nat) (lt : i < w.length/b) (x : Cut) :
      (f.atCut (cut i x)).word = (g.atCut (cut i x)).word := by
    rw [feq, geq]
    apply short
    have h := play_lt bs r x i (sz.symm ▸ lt)
    rw [all] at h
    exact h
  have h := output_bound bp dp ap (quad w (by omega))
  rw [← ft] at h
  rw [← ft, ← gt]
  exact compare_cube f g fd gd (scale_pos bp dp ap) (budget bp long) off top h

theorem finite_witness {a : Nat} (T : Machine A B d M) (U : Machine A B e N)
    (ap : 0 < a) (quad : Quadratic T a) :
    (∀ w, T.run w = U.run w) ↔
    (∀ w : List A, w.length ≤ bound M N d e a → T.run w = U.run w) := by
  constructor
  · exact fun h w _ => h w
  intro agree w
  let X := T.refine (M.product N) (fun u v h => (M.pair_eq N u v h).1)
  let Y := U.refine (M.product N) (fun u v h => (M.pair_eq N u v h).2)
  let D := max 1 (max d e)
  change X.run w = Y.run w
  induction w using (InvImage.wf List.length Nat.lt_wfRel.wf).induction with
  | h w ih =>
    by_cases le : w.length ≤ bound M N d e a
    · exact agree w le
    · exact shorten (D := D) X Y (by unfold D; omega) (by unfold D; omega)
        (by unfold D; omega) ap quad w (Nat.lt_of_not_ge le) (fun v h => ih v h)

end Words
