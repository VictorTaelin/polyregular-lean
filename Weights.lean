-- Weighted substring queries
-- ==========================
-- Position zero is a sentinel; its predecessor is itself. This makes
-- first-position tests ordinary pattern letters, including on short words.
import Bounds

namespace Words
noncomputable section
open scoped Classical

variable {B : Type} {u v : List B} {i L : Nat}

def total (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n+1 => total n f + f n

def bit (p : Prop) : Rat := if p then 1 else 0

def look (w : List B) : Nat → Option B
  | 0 => none
  | k+1 => w[k]?

def back (w : List B) (k j : Nat) : Option B := look w (k-j)

def Hit (P : Nat → Option B) (L : Nat) (w : List B) (k : Nat) : Prop :=
  ∀ j, j < L → back w k j = P j

def entry (P : Nat → Option B) (L : Nat) (W : Rat → Rat)
    (w : List B) (k : Nat) : Rat :=
  bit (Hit P L w k) * W k

def measure (P : Nat → Option B) (L : Nat) (W : Rat → Rat) (w : List B) : Rat :=
  total (w.length+1) (entry P L W w)

def Sparse (H : Nat) (w : List B) (i : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ H → ¬Hit (back w i) (2*(H+1)+1) w (i+d)

theorem bit_true {p : Prop} (h : p) : bit p = 1 := ite_eq_left h

theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := ite_eq_right h

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p
  · rw [bit_true h, Rat.one_mul, and_iff_right h]
  · rw [bit_false h, Rat.zero_mul, bit_false (fun a => h a.1)]

theorem total_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h n (by omega), ih (fun i hi => h i (by omega))]

theorem hit_step (P : Nat → Option B) (k : Nat) :
    Hit P (L+1) u k ↔
    look u k = P 0 ∧ Hit (fun j => P (j+1)) L u (k-1) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), ?_⟩
    intro j hj
    unfold back
    rw [Nat.sub_sub, Nat.add_comm 1 j]
    exact h (j+1) (by omega)
  · rintro ⟨h,t⟩ (_|j) hj
    · exact h
    · unfold back
      rw [show k-(j+1) = k-1-j by omega]
      exact t j (by omega)

theorem hit_before (h : ∀ j, j < i → look u j = look v j)
    {k : Nat} (hk : k < i) (P : Nat → Option B) :
    Hit P L u k ↔ Hit P L v k := by
  have eq : back u k = back v k := by
    funext j; exact h _ (by omega)
  unfold Hit; rw [eq]

theorem first_diff (len : u.length = v.length) (ne : u ≠ v) :
    ∃ i, i ≤ u.length ∧ look u i ≠ look v i ∧
      ∀ j, j < i → look u j = look v j := by
  have step (n : Nat) : (∀ j, j ≤ n → look u j = look v j) ∨
      ∃ i, i ≤ n ∧ look u i ≠ look v i ∧ ∀ j, j < i → look u j = look v j := by
    induction n with
    | zero =>
      left; intro j hj
      have : j = 0 := by omega
      rw [this]; rfl
    | succ n ih =>
      rcases ih with all | ⟨i,le,h,p⟩
      · by_cases hi : look u (n+1) = look v (n+1)
        · left
          intro j hj
          by_cases h : j = n+1
          · rw [h]; exact hi
          · exact all j (by omega)
        · exact .inr ⟨n+1, Nat.le_refl _, hi, fun j lt => all j (by omega)⟩
      · exact .inr ⟨i, by omega, h, p⟩
  rcases step u.length with he | bad
  · exfalso; apply ne
    apply List.ext_getElem?; intro k
    by_cases lt : k < u.length
    · exact he (k+1) lt
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · exact bad

theorem sparse_or (H : Nat) (ne : look u i ≠ look v i)
    (before : ∀ j, j < i → look u j = look v j) :
    Sparse H u i ∨ Sparse H v i := by
  have pos : 0 < i := by cases i with
    | zero => exact False.elim (ne rfl)
    | succ => omega
  by_cases h : Sparse H u i
  · exact .inl h
  right
  intro q hq uq y
  apply h
  intro p hp up x
  have a := x p (by omega)
  have b := x (p+q) (by omega)
  have c := y q (by omega)
  have d := y (p+q) (by omega)
  unfold back at a b c d
  rw [show i+p-p = i by omega] at a
  rw [show i+q-q = i by omega] at c
  rw [show i+p-(p+q) = i-q by omega] at b
  rw [show i+q-(p+q) = i-p by omega] at d
  apply ne
  exact a.trans ((before (i-p) (by omega)).trans (d.trans
    ((before (i-(p+q)) (by omega)).symm.trans
      (b.symm.trans ((before (i-q) (by omega)).trans c.symm)))))

end
end Words
