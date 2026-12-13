-- Marked-word automata
-- =====================
-- Encode each unmarked transition table as a base-(q+1) numeral. A letter's
-- extra track is the list of marks at this position; coincidences keep all
-- the mark numbers. No mark is supplied for a quantified variable.
import Presentation

namespace Words

inductive Test (d : Nat)
  | one (s : Slot d)
  | two (s t : Slot d)

abbrev Answer (B : Type) := Prop × Option B × Prop

structure DFA (A B : Type) where
  count : Nat
  start : List Nat → Nat
  ready : ∀ tags, start tags < count
  step : Nat → A → List Nat → Nat
  legal : ∀ q a marks, q < count → step q a marks < count
  finish : Nat → Answer B

variable {A B : Type} {d : Nat}

def Test.tags : Test d → List Nat
  | .one s => [s.tag, s.coords.length]
  | .two s t => [s.tag, s.coords.length, t.tag, t.coords.length]

def Test.coords : Test d → List (Nat × Nat)
  | .one s => s.coords
  | .two s t => s.coords ++ t.coords

def Test.observe (v : View B d) : Test d → Answer B
  | .one s => (v.live s, v.label s, False)
  | .two s t => (v.prev s t, none, v.less s t)

def marks (i j : Nat) : List (Nat × Nat) → Nat → List Nat
  | [], _ => []
  | (b,k)::cs, h =>
    let rest := marks i j cs (h+1)
    if b = i ∧ k = j then h::rest else rest

def code (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => code base f n * base + f n

namespace DFA
variable (R : DFA A B)

def silent : List A → Nat → Nat
  | [], q => q
  | a::w, q => silent w (R.step q a [])

def chunk (cs : List (Nat × Nat)) (i : Nat) : List A → Nat → Nat → Nat
  | [], _, q => q
  | a::w, j, q => chunk cs i w (j+1) (R.step q a (marks i j cs 0))

def scan (cs : List (Nat × Nat)) : List (List A) → Nat → Nat → Nat
  | [], _, q => q
  | a::w, i, q => scan cs w (i+1) (R.chunk cs i a 0 q)

def read (w : List (List A)) (t : Test d) : Answer B :=
  R.finish (R.scan t.coords w 0 (R.start t.tags))

theorem silent_legal (w : List A) (q : Nat) (hq : q < R.count) :
    R.silent w q < R.count := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih _ (R.legal _ _ _ hq)

theorem silent_append (u v : List A) (q : Nat) :
    R.silent (u ++ v) q = R.silent v (R.silent u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (R.step q a [])

theorem code_lt (u : List A) (n : Nat) (h : n ≤ R.count) :
    code (R.count+1) (R.silent u) n < (R.count+1)^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have a := Nat.mul_le_mul_right (R.count+1) (ih (by omega))
    have b := R.silent_legal u n h
    rw [Nat.succ_mul] at a
    rw [code, Nat.pow_succ]
    omega

theorem code_inj (u v : List A) (n : Nat) (h : n ≤ R.count)
    (eq : code (R.count+1) (R.silent u) n = code (R.count+1) (R.silent v) n) :
    ∀ j, j < n → R.silent u j = R.silent v j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [code, code] at eq
    let x := code (R.count+1) (R.silent u) n
    let y := code (R.count+1) (R.silent v) n
    change x*(R.count+1)+R.silent u n = y*(R.count+1)+R.silent v n at eq
    have a := R.silent_legal u n h
    have b := R.silent_legal v n h
    have same : x = y := by
      rcases Nat.lt_trichotomy x y with l|e|g
      · have t := Nat.mul_le_mul_right (R.count+1) l
        rw [Nat.succ_mul] at t; omega
      · exact e
      · have t := Nat.mul_le_mul_right (R.count+1) g
        rw [Nat.succ_mul] at t; omega
    intro j hj
    by_cases je : j = n
    · rw [same] at eq; subst j; omega
    · exact ih (by omega) same j (by omega)

theorem code_congr (f g : Nat → Nat) (base n : Nat)
    (h : ∀ j, j < n → f j = g j) : code base f n = code base g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [code, code, ih (fun j hj => h j (by omega)), h n (by omega)]

def profile : Profile A where
  size := (R.count+1)^R.count
  run w := code (R.count+1) (R.silent w) R.count
  bound w := R.code_lt w R.count (Nat.le_refl _)
  right u v z eq := by
    apply code_congr
    intro j hj
    rw [R.silent_append, R.silent_append,
      R.code_inj u v R.count (Nat.le_refl _) eq j hj]

theorem no_marks (i j h : Nat) (cs : List (Nat × Nat))
    (out : i ∉ cs.map Prod.fst) : marks i j cs h = [] := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b,k⟩ := c
    simp only [List.map_cons, List.mem_cons, not_or] at out
    rw [marks, ite_eq_right (fun e => out.1 e.1.symm)]
    exact ih _ out.2

theorem blank_chunk (i j q : Nat) (cs : List (Nat × Nat)) (u : List A)
    (out : i ∉ cs.map Prod.fst) : R.chunk cs i u j q = R.silent u q := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih => rw [chunk, no_marks i j 0 cs out, ih, silent]

theorem chunk_legal (i j q : Nat) (cs : List (Nat × Nat)) (w : List A)
    (h : q < R.count) : R.chunk cs i w j q < R.count := by
  induction w generalizing j q with
  | nil => exact h
  | cons a w ih => exact ih _ _ (R.legal _ _ _ h)

theorem gap (p : List (List A)) (u v : List A) (z : List (List A))
    (cs : List (Nat × Nat)) (i q : Nat) (h : q < R.count)
    (out : i+p.length ∉ cs.map Prod.fst) (eq : R.profile.run u = R.profile.run v) :
    R.scan cs (p ++ u::z) i q = R.scan cs (p ++ v::z) i q := by
  induction p generalizing i q with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at out
    simp only [List.nil_append, scan, R.blank_chunk i 0 q cs _ out,
      R.code_inj u v R.count (Nat.le_refl _) eq q h]
  | cons a p ih =>
    simp only [List.cons_append, scan]
    apply ih _ _ (R.chunk_legal _ _ _ _ _ h)
    rw [List.length_cons] at out
    rw [show i+1+p.length = i+(p.length+1) by omega]
    exact out

theorem read_gap (p : List (List A)) (u v : List A) (z : List (List A))
    (t : Test d) (out : p.length ∉ t.coords.map Prod.fst)
    (eq : R.profile.run u = R.profile.run v) :
    R.read (p ++ u::z) t = R.read (p ++ v::z) t := by
  unfold read
  rw [R.gap p u v z t.coords 0 _ (R.ready _) (by simpa using out) eq]

end DFA

structure Interpretation (A B : Type) (d : Nat) where
  run : List A → List B
  view : List (List A) → View B d
  word : ∀ w, (view w).word = run w.flatten
  reader : DFA A B
  marked : ∀ w (t : Test d), reader.read w t = t.observe (view w)

def Interpretation.machine (T : Interpretation A B d) : Machine A B d T.reader.profile where
  run := T.run
  view := T.view
  word := T.word
  blank p u v z eq := by
    have one (s : Slot d) (h : p.length ∉ s.touch) :=
      T.reader.read_gap p u v z (.one s) h eq
    have two (s t : Slot d) (h : p.length ∉ s.touch) (k : p.length ∉ t.touch) :=
      T.reader.read_gap p u v z (.two s t)
        (by simp only [Test.coords, List.map_append, List.mem_append, not_or]; exact ⟨h,k⟩) eq
    constructor
    · intro s h
      have a := one s h
      rw [T.marked, T.marked] at a
      exact Iff.of_eq (congrArg Prod.fst a)
    · intro s h
      have a := one s h
      rw [T.marked, T.marked] at a
      exact congrArg (fun r => r.2.1) a
    · intro s t h k
      have a := two s t h k
      rw [T.marked, T.marked] at a
      exact Iff.of_eq (congrArg Prod.fst a)
    · intro s t h k
      have a := two s t h k
      rw [T.marked, T.marked] at a
      exact Iff.of_eq (congrArg (fun r => r.2.2) a)

end Words
