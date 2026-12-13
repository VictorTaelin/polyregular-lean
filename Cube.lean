-- Deletion cubes
-- ==============
-- Coordinates in 'base' are already paid for by the surrounding query.
-- An atom can depend on any d more. Addition takes a maximum; multiplication
-- adds the two budgets. No polynomial interpolation theorem is needed.
import Init

namespace Words

abbrev Cut := Nat → Bool
abbrev Score := Cut → Rat

def cut (i : Nat) (x : Cut) : Cut :=
  fun k => if k = i then false else x k

def Free (i : Nat) (f : Score) : Prop :=
  ∀ x, f (cut i x) = f x

def delta : Nat → Score → Score
  | 0, f => f
  | n+1, f => fun x => delta n f x - delta n f (cut n x)

inductive Degree (base : List Nat) (d : Nat) : Score → Prop
  | atom {f : Score} (extra : List Nat) (cost : extra.length ≤ d)
      (away : ∀ i, i ∉ base → i ∉ extra → Free i f) : Degree base d f
  | add {f g : Score} (a : Degree base d f) (b : Degree base d g) :
      Degree base d (fun x => f x + g x)

variable {a b : List Nat} {d e : Nat} {f g : Score}

theorem Degree.const (v : Rat) : Degree a d (fun _ => v) :=
  .atom [] (Nat.zero_le _) fun _ _ _ _ => rfl

theorem Degree.weaken (h : Degree a d f) (le : d ≤ e) : Degree a e f := by
  induction h with
  | atom t cost away => exact .atom t (Nat.le_trans cost le) away
  | add _ _ ih jh => exact .add ih jh

theorem Degree.abstract (h : Degree (b ++ a) d f) (cost : b.length ≤ e) :
    Degree a (e + d) f := by
  induction h with
  | atom t bound away =>
    refine .atom (b ++ t) ?_ ?_
    · rw [List.length_append]; exact Nat.add_le_add cost bound
    · intro i ha hbt
      simp only [List.mem_append, not_or] at hbt
      exact away i (by simp [hbt.1, ha]) hbt.2
  | add _ _ ih jh => exact .add ih jh

theorem Degree.mul (h : Degree a d f) (l : Degree a e g) :
    Degree a (d + e) (fun x => f x * g x) := by
  induction h with
  | add _ _ ih jh =>
    simpa only [Rat.add_mul] using Degree.add ih jh
  | @atom f s cost away =>
    induction l with
    | add _ _ ih jh =>
      simpa only [Rat.mul_add] using Degree.add ih jh
    | @atom g t bound skip =>
      refine .atom (s ++ t) ?_ ?_
      · rw [List.length_append]; exact Nat.add_le_add cost bound
      · intro i ha hst x
        simp only [List.mem_append, not_or] at hst
        simp only [away i ha hst.1 x, skip i ha hst.2 x]

theorem delta_add (n : Nat) (x : Cut) :
    delta n (fun y => f y + g y) x = delta n f x + delta n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [delta, ih]; grind

theorem Free.delta (n i : Nat) (h : Free i f) : Free i (Words.delta n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    have comm : cut n (cut i x) = cut i (cut n x) := by
      funext k
      simp only [cut]; split <;> split <;> rfl
    simp only [Words.delta, ih x, comm, ih (cut n x)]

theorem delta_free (n i : Nat) (lt : i < n) (h : Free i f) (x : Cut) :
    delta n f x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [delta]
    by_cases eq : i = n
    · subst i; rw [h.delta n n x, Rat.sub_self]
    · simp only [ih (by omega), Rat.sub_self]

theorem missed (s : List Nat) (n : Nat) (lt : s.length < n) :
    ∃ i, i < n ∧ i ∉ s := by
  apply Classical.byContradiction
  intro h
  have sub : List.range n ⊆ s := by
    intro i hi
    exact Classical.byContradiction fun no => h ⟨i, List.mem_range.mp hi, no⟩
  have le := List.Nodup.length_le_of_subset List.nodup_range sub
  rw [List.length_range] at le
  omega

theorem Degree.cancel (h : Degree [] d f) {n : Nat} (lt : d < n) (x : Cut) :
    delta n f x = 0 := by
  induction h with
  | atom s cost away =>
    obtain ⟨i, hi, hs⟩ := missed s n (Nat.lt_of_le_of_lt cost lt)
    exact delta_free n i hi (away i (by simp) hs) x
  | add _ _ ih jh => rw [delta_add, ih, jh, Rat.zero_add]

theorem Degree.unique (h : Degree [] d f) (l : Degree [] d g)
    {n : Nat} (lt : d < n)
    (off : ∀ i, i < n → ∀ x, f (cut i x) = g (cut i x)) :
    f = g := by
  have diff (m : Nat) (le : m ≤ n) (x : Cut) :
      delta m f x - delta m g x = f x - g x := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      simp only [delta]
      have u := ih (by omega) x
      have v := ih (by omega) (cut m x)
      rw [off m le x, Rat.sub_self] at v
      grind
  funext x
  have eq := diff n (Nat.le_refl n) x
  rw [h.cancel lt, l.cancel lt] at eq
  grind

end Words
