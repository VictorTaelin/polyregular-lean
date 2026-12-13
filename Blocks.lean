-- Finite unmarked profiles and independent cuts
-- ============================================
-- A profile may record all transition tables of the primitive marked tests
-- run without marks. Only right-congruence and the size bound are used.
import Cube

namespace Words

structure Profile (A : Type) where
  size : Nat
  run : List A → Nat
  bound : ∀ w, run w < size
  right : ∀ u v z, run u = run v → run (u ++ z) = run (v ++ z)

structure Block {A : Type} (M : Profile A) where
  keep : List A
  trim : List A
  same : M.run trim = M.run keep
  less : trim.length < keep.length

variable {A : Type} {M : Profile A}

def full : List (Block M) → List A → List A
  | [], w => w
  | b::bs, w => b.keep ++ full bs w

def play : List (Block M) → List A → Cut → List (List A)
  | [], w, _ => [w]
  | b::bs, w, x =>
    (if x 0 then b.keep else b.trim) :: play bs w (fun j => x (j+1))

def choices : List (Block M) → List A → List (List (List A))
  | [], w => [[w]]
  | b::bs, w =>
    let ys := choices bs w
    ys.map (b.keep :: ·) ++ ys.map (b.trim :: ·)

theorem pigeon (m : Nat) (f : Nat → Nat) (bound : ∀ i, i ≤ m → f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have := bound 0 (Nat.le_refl 0); omega
  | succ m ih =>
    by_cases h : ∃ i, i ≤ m ∧ f i = f (m+1)
    · obtain ⟨i,hi,e⟩ := h; exact ⟨i, m+1, by omega, Nat.le_refl _, e⟩
    have apart (i : Nat) (hi : i ≤ m) : f i ≠ f (m+1) := fun e => h ⟨i, hi, e⟩
    let g i := if f i = m then f (m+1) else f i
    have low (i : Nat) (hi : i ≤ m) : g i < m := by
      have := bound i (by omega)
      have := bound (m+1) (Nat.le_refl _)
      have ne := apart i hi
      unfold g; split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih g low
    have a := apart i (by omega)
    have b := apart j le
    refine ⟨i,j,lt, by omega, ?_⟩
    unfold g at eq
    split at eq <;> split at eq <;> omega

theorem shrink (M : Profile A) (w : List A) (len : w.length = M.size + 2) :
    ∃ b : Block M, b.keep = w := by
  obtain ⟨i,j,lt,le,eq⟩ := pigeon M.size (fun k => M.run (w.take (k+1)))
    (fun _ _ => M.bound _)
  let z := w.drop (j+1)
  have hw : w.take (j+1) ++ z = w := List.take_append_drop _ _
  have same := M.right _ _ z eq
  rw [hw] at same
  refine ⟨⟨w, w.take (i+1) ++ z, same, ?_⟩, rfl⟩
  dsimp [z]
  rw [List.length_append, List.length_take, List.length_drop]
  omega

theorem split_blocks (M : Profile A) (w : List A) (s : Nat)
    (fit : s * (M.size + 2) ≤ w.length) :
    ∃ (bs : List (Block M)) (r : List A), bs.length = s ∧ full bs r = w := by
  induction s generalizing w with
  | zero => exact ⟨[], w, rfl, rfl⟩
  | succ s ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨b,hb⟩ := shrink M (w.take (M.size+2)) (by rw [List.length_take]; omega)
    obtain ⟨bs,r,eq,e⟩ := ih (w.drop (M.size+2)) (by rw [List.length_drop]; omega)
    refine ⟨b::bs, r, by simp [eq], ?_⟩
    rw [full, hb, e, List.take_append_drop]

theorem play_mem (bs : List (Block M)) (r : List A) (x : Cut) :
    play bs r x ∈ choices bs r := by
  induction bs generalizing x with
  | nil => simp [play, choices]
  | cons b bs ih =>
    simp only [play, choices, List.mem_append]
    split
    · left; exact List.mem_map.mpr ⟨_, ih _, rfl⟩
    · right; exact List.mem_map.mpr ⟨_, ih _, rfl⟩

theorem play_full (bs : List (Block M)) (r : List A) :
    (play bs r (fun _ => true)).flatten = full bs r := by
  induction bs with
  | nil => simp [play, full]
  | cons b bs ih => simp [play, full, ih]

theorem play_le (bs : List (Block M)) (r : List A) (x : Cut) :
    (play bs r x).flatten.length ≤ (full bs r).length := by
  induction bs generalizing x with
  | nil => simp [play, full]
  | cons b bs ih =>
    rw [play, List.flatten_cons, full, List.length_append, List.length_append]
    exact Nat.add_le_add (by split; exact Nat.le_refl _; exact Nat.le_of_lt b.less)
      (ih _)

theorem cut_zero (x : Cut) : (fun j => cut 0 x (j+1)) = fun j => x (j+1) := by
  funext j; simp [cut]

theorem cut_shift (i : Nat) (x : Cut) :
    (fun j => cut (i+1) x (j+1)) = cut i (fun j => x (j+1)) := by
  funext j; simp [cut]

theorem play_lt (bs : List (Block M)) (r : List A) (x : Cut)
    (i : Nat) (lt : i < bs.length) :
    (play bs r (cut i x)).flatten.length < (full bs r).length := by
  induction bs generalizing i x with
  | nil => simp at lt
  | cons b bs ih =>
    rw [play, List.flatten_cons, full, List.length_append, List.length_append]
    cases i with
    | zero =>
      rw [cut_zero, if_neg (by simp [cut])]
      exact Nat.add_lt_add_of_lt_of_le b.less (play_le _ _ _)
    | succ i =>
      rw [cut_shift]
      have le : (if cut (i+1) x 0 then b.keep else b.trim).length ≤ b.keep.length := by
        split; exact Nat.le_refl _; exact Nat.le_of_lt b.less
      exact Nat.add_lt_add_of_le_of_lt le (ih _ i (by simpa using lt))

theorem play_one (bs : List (Block M)) (r : List A) (x : Cut) (i : Nat) :
    play bs r (cut i x) = play bs r x ∨
    ∃ (p : List (List A)) (u v : List A) (s : List (List A)), p.length = i ∧ M.run u = M.run v ∧
      play bs r (cut i x) = p ++ u::s ∧ play bs r x = p ++ v::s := by
  induction bs generalizing x i with
  | nil => exact .inl rfl
  | cons b bs ih =>
    cases i with
    | zero =>
      right
      refine ⟨[], b.trim, if x 0 then b.keep else b.trim, play bs r
        (fun j => x (j+1)), rfl, ?_, ?_, rfl⟩
      · split; exact b.same; rfl
      · rw [play, cut_zero, if_neg (by simp [cut])]; rfl
    | succ i =>
      have eq : cut (i+1) x 0 = x 0 := by simp [cut]
      simp only [play, eq, cut_shift]
      rcases ih (fun j => x (j+1)) i with h|⟨p,u,v,s,e,m,h,g⟩
      · left; rw [h]
      · right
        exact ⟨(if x 0 then b.keep else b.trim)::p, u, v, s, by simp [e], m,
          by rw [h]; rfl, by rw [g]; rfl⟩

end Words
