-- Counting with a common pool of tuple names
-- ==========================================
-- A predecessor query costs one fresh tuple. Ranks count arbitrary
-- predecessors; their powers therefore allow repetitions automatically.
import Presentation

namespace Words
noncomputable section
open scoped Classical

def sum {S : Type} : List S → (S → Rat) → Rat
  | [], _ => 0
  | s::ss, f => f s + sum ss f

variable {S B : Type} {d n : Nat}

theorem sum_congr (p : List S) {f g : S → Rat} (h : ∀ s, f s = g s) :
    sum p f = sum p g := by rw [funext h]

theorem sum_add (p : List S) (f g : S → Rat) :
    sum p (fun s => f s + g s) = sum p f + sum p g := by
  induction p with
  | nil => exact (Rat.zero_add _).symm
  | cons s ss ih => simp only [sum, ih]; grind

theorem sum_zero (p : List S) (f : S → Rat) (zero : ∀ s ∈ p, f s = 0) :
    sum p f = 0 := by
  induction p with
  | nil => rfl
  | cons s ss ih =>
    rw [sum, zero s (by simp), Rat.zero_add]
    exact ih fun t ht => zero t (by simp [ht])

theorem sum_unique {p : List S} (nd : p.Nodup) {s : S} (hs : s ∈ p)
    (f : S → Rat) (away : ∀ t, t ≠ s → f t = 0) :
    sum p f = f s := by
  induction p with
  | nil => simp at hs
  | cons t ts ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [sum]
    rcases List.mem_cons.mp hs with eq|mem
    · subst t
      rw [sum_zero ts f (fun a ha => away a (fun e => out (e ▸ ha))), Rat.add_zero]
    · have ne : t ≠ s := fun e => out (e.symm ▸ mem)
      rw [away t ne, Rat.zero_add, ih tail mem]

variable {p : List (Slot d)} {v : View B d}

theorem one_rank (nd : p.Nodup) (cover : Covers p v) (k : Nat)
    (le : k ≤ v.word.length) (g : Nat → Rat) :
    sum p (fun t => bit (v.rank t = some k) * g (v.pos t)) = g k := by
  obtain ⟨s,hs,only⟩ := v.exact_pos k le
  have live : v.live s := by simp [View.live, hs]
  rw [sum_unique nd (cover s live) _ ?_]
  · rw [bit_true hs, Rat.one_mul]; simp only [View.pos, hs, Option.getD_some]
  · intro t ne
    have no : v.rank t ≠ some k := fun e => ne (only t e)
    simp only [bit_false no, Rat.zero_mul]

theorem bit_step (v : View B d) (s : Slot d) (k : Nat) (g : Nat → Rat) :
    bit (v.live s ∧ v.pos s < k+1) * g (v.pos s) =
      bit (v.live s ∧ v.pos s < k) * g (v.pos s) +
      bit (v.rank s = some k) * g (v.pos s) := by
  cases e : v.rank s with
  | none =>
    have h : ¬v.live s := fun a => a e
    simp [bit, h, Rat.zero_mul, Rat.zero_add]
  | some i =>
    have h : v.live s := by simp [View.live, e]
    have eq : v.pos s = i := by simp [View.pos, e]
    rw [eq]
    by_cases lt : i < k
    · simp [bit, h, lt, show i < k+1 by omega, show i ≠ k by omega,
        Rat.zero_mul, Rat.add_zero]
    · by_cases same : i = k
      · rw [same]
        simp [bit, h, Rat.zero_mul, Rat.zero_add]
      · simp [bit, h, lt, same, show ¬i < k+1 by omega, Rat.zero_mul, Rat.zero_add]

theorem survey (nd : p.Nodup) (cover : Covers p v) (n : Nat)
    (le : n ≤ v.word.length+1) (g : Nat → Rat) :
    sum p (fun s => bit (v.live s ∧ v.pos s < n) * g (v.pos s)) = total n g := by
  induction n with
  | zero =>
    apply sum_zero
    intro s _
    simp [bit, Rat.zero_mul]
  | succ n ih =>
    rw [sum_congr p (fun s => bit_step v s n g), sum_add, ih (by omega),
      one_rank nd cover n (by omega), total]

theorem all_slots (nd : p.Nodup) (cover : Covers p v) (g : Nat → Rat) :
    sum p (fun s => bit (v.live s) * g (v.pos s)) = total (v.word.length+1) g := by
  rw [← survey nd cover _ (Nat.le_refl _) g]
  apply sum_congr
  intro s
  have lt := Nat.lt_succ_of_le (v.pos_le s)
  rw [and_iff_left lt]

theorem total_ones (n : Nat) : total n (fun _ => 1) = (n : Rat) := by
  induction n with
  | zero => exact cast_zero.symm
  | succ n ih => rw [total, ih, Rat.natCast_add, cast_one]

theorem rank_sum (nd : p.Nodup) (cover : Covers p v) (s : Slot d) :
    sum p (fun t => bit (v.less s t)) = (v.pos s : Rat) := by
  have eq := survey nd cover (v.pos s) (Nat.le_succ_of_le (v.pos_le s)) (fun _ => 1)
  simpa only [Rat.mul_one, total_ones, View.less] using eq

theorem length_sum (nd : p.Nodup) (cover : Covers p v) :
    sum p (fun t => bit (v.live t)) = ((v.word.length+1 : Nat) : Rat) := by
  simpa only [Rat.mul_one, total_ones] using all_slots nd cover (fun _ => 1)

theorem Degree.sum_list {a : List Nat} (p : List S) (f : S → Score)
    (h : ∀ s, Degree a n (f s)) :
    Degree a n (fun x => sum p (fun s => f s x)) := by
  induction p with
  | nil => exact .const 0
  | cons s ss ih => exact .add (h s) ih

end
end Words
