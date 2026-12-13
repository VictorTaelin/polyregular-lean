-- Squaring as a marked-tuple interpretation
-- ==========================================
-- A non-vacuity check for the main theorem. Squaring, w ↦ w^|w| (the input
-- repeated once per letter), over Bool, is an `Interpretation` of dimension 2
-- with two tags, so `short_witness` and `polyregular_all` apply to it.
-- Output position x*n+y+1 is the slot (copy x, letter y). The reader keeps 21
-- bits: which marks it has seen, which sit at the first or last position, and
-- adjacency, equality and order between them, plus the letter under mark 1.
import General

namespace Squaring
open Words

section

variable {A : Type}

/-- Absolute position of a (block, offset) coordinate, if it exists. -/
def coordAbs : List (List A) → Nat × Nat → Option Nat
  | [], _ => none
  | blk :: _, (0, o) => if o < blk.length then some o else none
  | blk :: rest, (b+1, o) => (coordAbs rest (b, o)).map (· + blk.length)

/-- The coordinate of an absolute position. -/
def coordOf : List (List A) → Nat → Nat × Nat
  | [], x => (0, x)
  | blk :: rest, x =>
    if x < blk.length then (0, x)
    else ((coordOf rest (x - blk.length)).1 + 1, (coordOf rest (x - blk.length)).2)

theorem coordAbs_lt : ∀ (p : List (List A)) (c : Nat × Nat) (x : Nat),
    coordAbs p c = some x → x < p.flatten.length
  | [], _, _, h => by simp [coordAbs] at h
  | blk :: rest, (0, o), x, h => by
    simp only [coordAbs] at h
    split at h
    · cases h; rw [List.flatten_cons, List.length_append]; omega
    · cases h
  | blk :: rest, (b+1, o), x, h => by
    simp only [coordAbs, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    have := coordAbs_lt rest (b, o) y hy
    rw [List.flatten_cons, List.length_append]; omega

theorem coordAbs_coordOf : ∀ (p : List (List A)) (x : Nat),
    x < p.flatten.length → coordAbs p (coordOf p x) = some x
  | [], x, h => by simp at h
  | blk :: rest, x, h => by
    simp only [coordOf]
    split
    · simp [coordAbs, *]
    · rename_i hx
      simp only [List.flatten_cons, List.length_append] at h
      have ih := coordAbs_coordOf rest (x - blk.length) (by omega)
      simp only [coordAbs, ih, Option.map_some]
      congr 1; omega

theorem coordOf_coordAbs : ∀ (p : List (List A)) (c : Nat × Nat) (x : Nat),
    coordAbs p c = some x → coordOf p x = c
  | [], _, _, h => by simp [coordAbs] at h
  | blk :: rest, (0, o), x, h => by
    simp only [coordAbs] at h
    split at h
    · cases h; simp [coordOf, *]
    · cases h
  | blk :: rest, (b+1, o), x, h => by
    simp only [coordAbs, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    have ih := coordOf_coordAbs rest (b, o) y hy
    simp only [coordOf]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.add_sub_cancel, ih]

theorem coordAbs_inj (p : List (List A)) (c c' : Nat × Nat) (x : Nat)
    (h : coordAbs p c = some x) (h' : coordAbs p c' = some x) : c = c' := by
  rw [← coordOf_coordAbs p c x h, ← coordOf_coordAbs p c' x h']

end

section

variable {A : Type}

/-- Squaring: the input repeated once per letter. -/
def sqr (w : List A) : List A := (List.replicate w.length w).flatten

theorem rep_length (w : List A) : ∀ m, ((List.replicate m w).flatten).length = m * w.length
  | 0 => by simp
  | m+1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, rep_length w m, Nat.succ_mul]
    omega

theorem sqr_length (w : List A) : (sqr w).length = w.length * w.length := rep_length w _

theorem rep_get (w : List A) : ∀ (m a b : Nat), a < m → b < w.length →
    ((List.replicate m w).flatten)[a * w.length + b]? = w[b]?
  | 0, _, _, h, _ => by omega
  | m+1, 0, b, _, hb => by
    rw [List.replicate_succ, List.flatten_cons, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left hb]
  | m+1, a+1, b, ha, hb => by
    rw [List.replicate_succ, List.flatten_cons]
    have e : (a+1) * w.length + b = w.length + (a * w.length + b) := by
      rw [Nat.succ_mul]; omega
    rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact rep_get w m a b (by omega) hb

theorem pair_div (n a b : Nat) (hb : b < n) : (a * n + b) / n = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem pair_mod (n a b : Nat) (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem pair_eq {n a b c d : Nat} (hb : b < n) (hd : d < n) :
    a * n + b = c * n + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by rw [← pair_div n a b hb, ← pair_div n c d hd, h],
           by rw [← pair_mod n a b hb, ← pair_mod n c d hd, h]⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pair_lt {n a b c d : Nat} (hb : b < n) (hd : d < n) :
    a * n + b < c * n + d ↔ a < c ∨ (a = c ∧ b < d) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a c with l|e|g
    · exact .inl l
    · subst e; exact .inr ⟨rfl, by omega⟩
    · have : (c+1) * n ≤ a * n := Nat.mul_le_mul_right _ g
      rw [Nat.succ_mul] at this; omega
  · rintro (l|⟨rfl, l⟩)
    · have : (a+1) * n ≤ c * n := Nat.mul_le_mul_right _ l
      rw [Nat.succ_mul] at this; omega
    · omega

theorem pair_bound {n a b : Nat} (ha : a < n) (hb : b < n) : a * n + b + 1 ≤ n * n := by
  have : (a+1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this; omega

/-- a*n+b+1 = c*n+d with all coordinates below n. -/
theorem pair_succ {n a b c d : Nat} (hb : b < n) (hd : d < n) :
    a * n + b + 1 = c * n + d ↔ (a = c ∧ b + 1 = d) ∨ (a + 1 = c ∧ b + 1 = n ∧ d = 0) := by
  by_cases e : b + 1 < n
  · rw [Nat.add_assoc, pair_eq e hd]; constructor
    · intro h; exact .inl h
    · rintro (h|⟨_, h, _⟩)
      · exact h
      · omega
  · have bn : b + 1 = n := by omega
    have : a * n + b + 1 = (a+1) * n + 0 := by rw [Nat.succ_mul]; omega
    rw [this, pair_eq (by omega) hd]; constructor
    · rintro ⟨h1, h2⟩; exact .inr ⟨h1, bn, h2.symm⟩
    · rintro (⟨_, h⟩|⟨h1, _, h2⟩)
      · omega
      · exact ⟨h1, h2.symm⟩

end

section

variable {A : Type}

def len (p : List (List A)) : Nat := p.flatten.length

/-- Output rank of a pair of coordinates (copy x, letter y). -/
def pairRank (p : List (List A)) : List (Nat × Nat) → Option Nat
  | [c1, c2] =>
    match coordAbs p c1, coordAbs p c2 with
    | some x, some y => some (x * len p + y + 1)
    | _, _ => none
  | _ => none

def rank (p : List (List A)) (s : Slot 2) : Option Nat :=
  if s.tag = 0 ∧ s.coords = [] then some 0
  else if s.tag = 1 then pairRank p s.coords
  else none

theorem pairRank_spec (p : List (List A)) (cs : List (Nat × Nat)) (k : Nat) :
    pairRank p cs = some k ↔ ∃ c1 c2 x y, cs = [c1, c2] ∧ coordAbs p c1 = some x ∧
      coordAbs p c2 = some y ∧ k = x * len p + y + 1 := by
  constructor
  · intro h
    match cs, h with
    | [c1, c2], h =>
      simp only [pairRank] at h
      split at h
      · rename_i x y e1 e2; cases h; exact ⟨c1, c2, x, y, rfl, e1, e2, rfl⟩
      · cases h
  · rintro ⟨c1, c2, x, y, rfl, e1, e2, rfl⟩
    simp [pairRank, e1, e2]

theorem rank_spec (p : List (List A)) (s : Slot 2) (k : Nat) :
    rank p s = some k ↔ (k = 0 ∧ s.tag = 0 ∧ s.coords = []) ∨
      (s.tag = 1 ∧ ∃ c1 c2 x y, s.coords = [c1, c2] ∧ coordAbs p c1 = some x ∧
        coordAbs p c2 = some y ∧ k = x * len p + y + 1) := by
  unfold rank
  by_cases h0 : s.tag = 0 ∧ s.coords = []
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; constructor
    · intro e; cases e; exact .inl ⟨rfl, h0⟩
    · rintro (⟨rfl, _⟩|⟨h1, _⟩)
      · rfl
      · omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    by_cases h1 : s.tag = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), pairRank_spec]; constructor
      · intro e; exact .inr ⟨h1, e⟩
      · rintro (⟨_, h, _⟩|⟨_, e⟩)
        · omega
        · exact e
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; constructor
      · intro e; cases e
      · rintro (⟨_, h, h'⟩|⟨h, _⟩)
        · exact absurd ⟨h, h'⟩ h0
        · exact absurd h h1

theorem slot_ext (s t : Slot 2) (h1 : s.tag = t.tag) (h2 : s.coords = t.coords) : s = t := by
  cases s; cases t; simp only at h1 h2; subst h1; subst h2; rfl

def view (p : List (List A)) : View A 2 where
  word := sqr p.flatten
  rank := rank p
  valid s k h := by
    rw [sqr_length]
    rcases (rank_spec p s k).mp h with ⟨rfl, _⟩|⟨_, c1, c2, x, y, _, e1, e2, rfl⟩
    · exact Nat.zero_le _
    · exact pair_bound (coordAbs_lt p c1 x e1) (coordAbs_lt p c2 y e2)
  exact_pos k hk := by
    rw [sqr_length] at hk
    by_cases k0 : k = 0
    · subst k0
      refine ⟨⟨0, [], by simp⟩, (rank_spec p _ 0).mpr (.inl ⟨rfl, rfl, rfl⟩), ?_⟩
      intro t ht
      rcases (rank_spec p t 0).mp ht with ⟨_, h1, h2⟩|⟨_, _, _, _, _, _, _, _, e⟩
      · exact slot_ext _ _ h1 h2
      · omega
    · have npos : 0 < len p := by
        unfold len; rcases Nat.eq_zero_or_pos p.flatten.length with h|h
        · rw [h] at hk; omega
        · exact h
      have klt : k - 1 < len p * len p := by unfold len; omega
      have a_lt : (k-1) / len p < len p := Nat.div_lt_of_lt_mul klt
      have b_lt : (k-1) % len p < len p := Nat.mod_lt _ npos
      have ek : k = (k-1) / len p * len p + (k-1) % len p + 1 := by
        have := Nat.div_add_mod (k-1) (len p)
        rw [Nat.mul_comm] at this; omega
      refine ⟨⟨1, [coordOf p ((k-1) / len p), coordOf p ((k-1) % len p)], by simp⟩, ?_, ?_⟩
      · exact (rank_spec p _ k).mpr (.inr ⟨rfl, _, _, _, _, rfl,
          coordAbs_coordOf p _ a_lt, coordAbs_coordOf p _ b_lt, ek⟩)
      · intro t ht
        rcases (rank_spec p t k).mp ht with ⟨h, _⟩|⟨h1, c1, c2, x, y, hc, e1, e2, e⟩
        · exact absurd h k0
        · have hx := coordAbs_lt p c1 x e1
          have hy := coordAbs_lt p c2 y e2
          rw [ek, Nat.add_right_cancel_iff] at e
          obtain ⟨ax, by'⟩ := (pair_eq (n := len p) b_lt hy).mp e
          apply slot_ext _ _ h1
          rw [hc, ax, by', coordOf_coordAbs p c1 x e1, coordOf_coordAbs p c2 y e2]

end

section

/-- Binary encoding of bit lists. -/
def bits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bits bs

def unbits : Nat → Nat → List Bool
  | 0, _ => []
  | L+1, n => (n % 2 == 1) :: unbits L (n / 2)

theorem unbits_bits : ∀ bs : List Bool, unbits bs.length (bits bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, unbits, bits]
    have m : ((if b then 1 else 0) + 2 * bits bs) % 2 = if b then 1 else 0 := by
      cases b <;> simp <;> omega
    have d : ((if b then 1 else 0) + 2 * bits bs) / 2 = bits bs := by
      cases b <;> simp <;> omega
    rw [m, d, unbits_bits bs]
    cases b <;> rfl

theorem bits_lt : ∀ bs : List Bool, bits bs < 2 ^ bs.length
  | [] => by simp [bits]
  | b :: bs => by
    have := bits_lt bs
    simp only [bits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- The reader's state. Fixed at the start: two, sOut, sOrig, tOut, tOrig.
Updated while reading: everything else. Marks 0,1 are the slot s (copy, letter);
marks 2,3 the slot t. -/
structure St where
  two : Bool
  sOut : Bool
  sOrig : Bool
  tOut : Bool
  tOrig : Bool
  began : Bool
  s0 : Bool
  s1 : Bool
  s2 : Bool
  s3 : Bool
  st0 : Bool
  st1 : Bool
  pv2 : Bool
  pv3 : Bool
  adj20 : Bool
  adj31 : Bool
  eq20 : Bool
  lt20 : Bool
  lt31 : Bool
  lh : Bool
  lv : Bool

def St.toList (s : St) : List Bool :=
  [s.two, s.sOut, s.sOrig, s.tOut, s.tOrig, s.began, s.s0, s.s1, s.s2, s.s3, s.st0, s.st1,
   s.pv2, s.pv3, s.adj20, s.adj31, s.eq20, s.lt20, s.lt31, s.lh, s.lv]

def St.ofList (l : List Bool) : St :=
  ⟨l.getD 0 false, l.getD 1 false, l.getD 2 false, l.getD 3 false, l.getD 4 false,
   l.getD 5 false, l.getD 6 false, l.getD 7 false, l.getD 8 false, l.getD 9 false,
   l.getD 10 false, l.getD 11 false, l.getD 12 false, l.getD 13 false, l.getD 14 false,
   l.getD 15 false, l.getD 16 false, l.getD 17 false, l.getD 18 false, l.getD 19 false,
   l.getD 20 false⟩

theorem St.toList_length (s : St) : s.toList.length = 21 := rfl

theorem St.ofList_toList (s : St) : St.ofList s.toList = s := by cases s; rfl

def enc (s : St) : Nat := bits s.toList
def dec (q : Nat) : St := St.ofList (unbits 21 q)

theorem dec_enc (s : St) : dec (enc s) = s := by
  unfold dec enc
  rw [← St.toList_length s, unbits_bits, St.ofList_toList]

theorem enc_lt (s : St) : enc s < 2 ^ 21 := by
  have := bits_lt s.toList
  rw [St.toList_length] at this
  exact this

def init (tags : List Nat) : St :=
  match tags with
  | [a, b] => ⟨false, a == 1 && b == 2, a == 0 && b == 0, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false,
      false, false, false, false⟩
  | [a, b, c, d] => ⟨true, a == 1 && b == 2, a == 0 && b == 0, c == 1 && d == 2, c == 0 && d == 0,
      false, false, false, false, false, false, false, false, false, false, false, false,
      false, false, false, false⟩
  | _ => ⟨false, false, false, false, false,
      false, false, false, false, false, false, false, false, false, false, false, false,
      false, false, false, false⟩

def stepS (s : St) (a : Bool) (m : List Nat) : St :=
  let m0 := decide (0 ∈ m)
  let m1 := decide (1 ∈ m)
  let m2 := decide (2 ∈ m)
  let m3 := decide (3 ∈ m)
  ⟨s.two, s.sOut, s.sOrig, s.tOut, s.tOrig,
   true,
   s.s0 || m0, s.s1 || m1, s.s2 || m2, s.s3 || m3,
   s.st0 || (m0 && !s.began), s.st1 || (m1 && !s.began),
   m2, m3,
   s.adj20 || (m0 && s.pv2), s.adj31 || (m1 && s.pv3),
   s.eq20 || (m0 && m2),
   s.lt20 || (m0 && s.s2), s.lt31 || (m1 && s.s3),
   s.lh || m1, if m1 then a else s.lv⟩

def out (s : St) : Answer Bool :=
  if s.two then
    let sLive := s.sOut && s.s0 && s.s1
    let tLive := s.tOut && s.s2 && s.s3
    if sLive then
      ((s.tOrig && s.st0 && s.st1) || (tLive && ((s.eq20 && s.adj31) || (s.adj20 && s.st1 && s.pv3))) = true,
       none,
       (s.tOrig || (tLive && (s.lt20 || (s.eq20 && s.lt31)))) = true)
    else (s.tOrig = true, none, False)
  else
    let sLive := s.sOut && s.s0 && s.s1
    ((s.sOrig || sLive) = true, if sLive && s.lh then some s.lv else none, False)

def reader : DFA Bool Bool where
  count := 2 ^ 21
  start tags := enc (init tags)
  ready _ := enc_lt _
  step q a m := enc (stepS (dec q) a m)
  legal _ _ _ _ := enc_lt _
  finish q := out (dec q)

end

section

def chunkS (cs : List (Nat × Nat)) (i : Nat) : List Bool → Nat → St → St
  | [], _, s => s
  | a::w, j, s => chunkS cs i w (j+1) (stepS s a (marks i j cs 0))

def scanS (cs : List (Nat × Nat)) : List (List Bool) → Nat → St → St
  | [], _, s => s
  | a::w, i, s => scanS cs w (i+1) (chunkS cs i a 0 s)

theorem chunk_enc (cs : List (Nat × Nat)) (i : Nat) :
    ∀ (u : List Bool) (j : Nat) (s : St), reader.chunk cs i u j (enc s) = enc (chunkS cs i u j s)
  | [], _, _ => rfl
  | a::w, j, s => by
    simp only [DFA.chunk, chunkS]
    rw [← chunk_enc cs i w (j+1)]
    simp [reader, dec_enc]

theorem scan_enc (cs : List (Nat × Nat)) :
    ∀ (w : List (List Bool)) (i : Nat) (s : St), reader.scan cs w i (enc s) = enc (scanS cs w i s)
  | [], _, _ => rfl
  | a::w, i, s => by
    simp only [DFA.scan, scanS]
    rw [chunk_enc, scan_enc cs w (i+1)]

theorem mem_marks (i j : Nat) : ∀ (cs : List (Nat × Nat)) (h0 h : Nat),
    h ∈ marks i j cs h0 ↔ h0 ≤ h ∧ cs[h - h0]? = some (i, j)
  | [], h0, h => by simp [marks]
  | (b,k)::cs, h0, h => by
    simp only [marks]
    have ih := mem_marks i j cs (h0+1) h
    by_cases e : b = i ∧ k = j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e), List.mem_cons, ih]
      obtain ⟨rfl, rfl⟩ := e
      constructor
      · rintro (rfl|⟨le, g⟩)
        · simp
        · refine ⟨by omega, ?_⟩
          rw [show h - h0 = (h - (h0+1)) + 1 by omega, List.getElem?_cons_succ]; exact g
      · rintro ⟨le, g⟩
        by_cases hh : h = h0
        · exact .inl hh
        · right; refine ⟨by omega, ?_⟩
          rw [show h - h0 = (h - (h0+1)) + 1 by omega, List.getElem?_cons_succ] at g; exact g
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), ih]
      constructor
      · rintro ⟨le, g⟩
        refine ⟨by omega, ?_⟩
        rw [show h - h0 = (h - (h0+1)) + 1 by omega, List.getElem?_cons_succ]; exact g
      · rintro ⟨le, g⟩
        by_cases hh : h = h0
        · subst hh; simp at g; exact absurd ⟨g.1, g.2⟩ e
        · refine ⟨by omega, ?_⟩
          rw [show h - h0 = (h - (h0+1)) + 1 by omega, List.getElem?_cons_succ] at g; exact g

theorem mem_marks0 (i j : Nat) (cs : List (Nat × Nat)) (h : Nat) :
    h ∈ marks i j cs 0 ↔ cs[h]? = some (i, j) := by
  rw [mem_marks]; simp

theorem coordAbs_mid {A : Type} : ∀ (pre : List (List A)) (blk : List A) (rest : List (List A)) (j : Nat),
    j < blk.length →
    coordAbs (pre ++ blk :: rest) (pre.length, j) = some (pre.flatten.length + j)
  | [], blk, rest, j, h => by simp [coordAbs, h]
  | b :: pre, blk, rest, j, h => by
    simp only [List.cons_append, List.length_cons, coordAbs, coordAbs_mid pre blk rest j h,
      Option.map_some, List.flatten_cons, List.length_append]
    congr 1; omega

/-- The facts recorded after reading k positions, given each mark's position. -/
def before (o : Option Nat) (k : Nat) : Bool :=
  match o with | some x => decide (x < k) | none => false

def atZero (o : Option Nat) (k : Nat) : Bool :=
  match o with | some x => decide (x = 0 ∧ 0 < k) | none => false

def justBefore (o : Option Nat) (k : Nat) : Bool :=
  match o with | some x => decide (x + 1 = k) | none => false

def adjB (o1 o2 : Option Nat) (k : Nat) : Bool :=
  match o1, o2 with | some y, some x => decide (y + 1 = x ∧ x < k) | _, _ => false

def sameB (o1 o2 : Option Nat) (k : Nat) : Bool :=
  match o1, o2 with | some x, some y => decide (x = y ∧ x < k) | _, _ => false

def ltB (o1 o2 : Option Nat) (k : Nat) : Bool :=
  match o1, o2 with | some y, some x => decide (y < x ∧ x < k) | _, _ => false

def letterB (flat : List Bool) (o : Option Nat) (k : Nat) : Bool :=
  match o with | some x => if x < k then flat[x]?.getD false else false | none => false

def spec (base : St) (P : Nat → Option Nat) (flat : List Bool) (k : Nat) : St :=
  ⟨base.two, base.sOut, base.sOrig, base.tOut, base.tOrig,
   decide (0 < k),
   before (P 0) k, before (P 1) k, before (P 2) k, before (P 3) k,
   atZero (P 0) k, atZero (P 1) k,
   justBefore (P 2) k, justBefore (P 3) k,
   adjB (P 2) (P 0) k, adjB (P 3) (P 1) k,
   sameB (P 0) (P 2) k,
   ltB (P 2) (P 0) k, ltB (P 3) (P 1) k,
   before (P 1) k, letterB flat (P 1) k⟩

theorem spec_zero (tags : List Nat) (P : Nat → Option Nat) (flat : List Bool) :
    spec (init tags) P flat 0 = init tags := by
  have b : ∀ o, before o 0 = false := by intro o; cases o <;> simp [before]
  have z : ∀ o, atZero o 0 = false := by intro o; cases o <;> simp [atZero]
  have j : ∀ o, justBefore o 0 = false := by intro o; cases o <;> simp [justBefore]
  have a : ∀ o o', adjB o o' 0 = false := by intro o o'; cases o <;> cases o' <;> simp [adjB]
  have s : ∀ o o', sameB o o' 0 = false := by intro o o'; cases o <;> cases o' <;> simp [sameB]
  have l : ∀ o o', ltB o o' 0 = false := by intro o o'; cases o <;> cases o' <;> simp [ltB]
  have t : ∀ o, letterB flat o 0 = false := by intro o; cases o <;> simp [letterB]
  simp only [spec, b, z, j, a, s, l, t, Nat.lt_irrefl, decide_false]
  unfold init
  split <;> rfl

theorem before_succ (o : Option Nat) (k : Nat) :
    before o (k+1) = (before o k || decide (o = some k)) := by
  cases o <;> apply Bool.eq_iff_iff.mpr <;> simp [before] <;> omega

theorem atZero_succ (o : Option Nat) (k : Nat) :
    atZero o (k+1) = (atZero o k || (decide (o = some k) && !decide (0 < k))) := by
  cases o <;> apply Bool.eq_iff_iff.mpr <;> simp [atZero] <;> omega

theorem justBefore_succ (o : Option Nat) (k : Nat) :
    justBefore o (k+1) = decide (o = some k) := by
  cases o <;> simp [justBefore]

theorem adjB_succ (o1 o2 : Option Nat) (k : Nat) :
    adjB o1 o2 (k+1) = (adjB o1 o2 k || (decide (o2 = some k) && justBefore o1 k)) := by
  cases o1 <;> cases o2 <;> apply Bool.eq_iff_iff.mpr <;> simp [adjB, justBefore] <;> omega

theorem sameB_succ (o1 o2 : Option Nat) (k : Nat) :
    sameB o1 o2 (k+1) = (sameB o1 o2 k || (decide (o1 = some k) && decide (o2 = some k))) := by
  cases o1 <;> cases o2 <;> apply Bool.eq_iff_iff.mpr <;> simp [sameB] <;> omega

theorem ltB_succ (o1 o2 : Option Nat) (k : Nat) :
    ltB o1 o2 (k+1) = (ltB o1 o2 k || (decide (o2 = some k) && before o1 k)) := by
  cases o1 <;> cases o2 <;> apply Bool.eq_iff_iff.mpr <;> simp [ltB, before] <;> omega

theorem letterB_succ (flat : List Bool) (o : Option Nat) (k : Nat) (a : Bool)
    (ha : flat[k]? = some a) :
    letterB flat o (k+1) = (if decide (o = some k) then a else letterB flat o k) := by
  cases o with
  | none => simp [letterB]
  | some x =>
    simp only [letterB]
    by_cases e : x = k
    · subst e; simp [ha]
    · have : (x < k+1) = (x < k) := by apply propext; omega
      simp [e, this]

theorem step_spec (base : St) (P : Nat → Option Nat) (flat : List Bool) (k : Nat)
    (a : Bool) (m : List Nat) (ha : flat[k]? = some a)
    (hm : ∀ h, h ∈ m ↔ P h = some k) :
    stepS (spec base P flat k) a m = spec base P flat (k+1) := by
  have d : ∀ h, decide (h ∈ m) = decide (P h = some k) := by
    intro h; exact decide_eq_decide.mpr (hm h)
  simp only [stepS, spec, d, before_succ, atZero_succ, justBefore_succ, adjB_succ, sameB_succ,
    ltB_succ, letterB_succ flat _ k a ha]
  have : decide (0 < k+1) = true := by simp
  rw [this]

end

section

def posOf (p : List (List Bool)) (cs : List (Nat × Nat)) (h : Nat) : Option Nat :=
  (cs[h]?).bind (coordAbs p)

theorem chunk_inv (base : St) (p : List (List Bool)) (cs : List (Nat × Nat))
    (pre : List (List Bool)) (blk : List Bool) (rest : List (List Bool))
    (hp : p = pre ++ blk :: rest) :
    ∀ (u bpre : List Bool), blk = bpre ++ u →
    chunkS cs pre.length u bpre.length
        (spec base (posOf p cs) p.flatten (pre.flatten.length + bpre.length)) =
      spec base (posOf p cs) p.flatten (pre.flatten.length + blk.length)
  | [], bpre, hb => by simp [chunkS, hb]
  | a :: u, bpre, hb => by
    simp only [chunkS]
    have hlen : bpre.length < blk.length := by rw [hb]; simp
    have ha : p.flatten[pre.flatten.length + bpre.length]? = some a := by
      rw [hp, List.flatten_append, List.flatten_cons, hb,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self]
      simp
    have hm : ∀ h, h ∈ marks pre.length bpre.length cs 0 ↔
        posOf p cs h = some (pre.flatten.length + bpre.length) := by
      intro h
      have mid : coordAbs p (pre.length, bpre.length) = some (pre.flatten.length + bpre.length) := by
        rw [hp]; exact coordAbs_mid pre blk rest _ hlen
      rw [mem_marks0, posOf]
      constructor
      · intro e; rw [e]; simpa using mid
      · intro e
        cases g : cs[h]? with
        | none => rw [g] at e; cases e
        | some c =>
          rw [g] at e
          simp only [Option.bind_some] at e
          rw [coordAbs_inj p c _ _ e mid]
    rw [step_spec base _ _ _ a _ ha hm]
    have := chunk_inv base p cs pre blk rest hp u (bpre ++ [a]) (by rw [hb]; simp)
    simpa [Nat.add_assoc] using this

theorem scan_inv (base : St) (p : List (List Bool)) (cs : List (Nat × Nat)) :
    ∀ (r pre : List (List Bool)), p = pre ++ r →
    scanS cs r pre.length (spec base (posOf p cs) p.flatten pre.flatten.length) =
      spec base (posOf p cs) p.flatten p.flatten.length
  | [], pre, hp => by simp [scanS, hp]
  | blk :: rest, pre, hp => by
    simp only [scanS]
    have c := chunk_inv base p cs pre blk rest hp blk [] (by simp)
    simp only [List.length_nil, Nat.add_zero] at c
    rw [c]
    have := scan_inv base p cs rest (pre ++ [blk]) (by rw [hp]; simp)
    simpa [Nat.add_comm] using this

theorem read_spec (p : List (List Bool)) (t : Test 2) :
    reader.read p t = out (spec (init t.tags) (posOf p t.coords) p.flatten p.flatten.length) := by
  unfold DFA.read
  have s0 := scan_inv (init t.tags) p t.coords p [] (by simp)
  simp only [List.length_nil, List.flatten_nil] at s0
  rw [spec_zero] at s0
  show out (dec (reader.scan t.coords p 0 (enc (init t.tags)))) = _
  rw [scan_enc, dec_enc, s0]

end

section

theorem posOf_lt (p : List (List Bool)) (cs : List (Nat × Nat)) (h x : Nat)
    (e : posOf p cs h = some x) : x < len p := by
  unfold posOf at e
  cases g : cs[h]? with
  | none => rw [g] at e; cases e
  | some c => rw [g] at e; exact coordAbs_lt p c x e

theorem posOf_append (p : List (List Bool)) (a b : List (Nat × Nat)) (h : Nat) :
    posOf p (a ++ b) (a.length + h) = posOf p b h := by
  unfold posOf; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem slot_cases (p : List (List Bool)) (s : Slot 2) (rest : List (Nat × Nat)) :
    (s.tag = 0 ∧ s.coords = [] ∧ rank p s = some 0) ∨
    (∃ x y, s.tag = 1 ∧ s.coords.length = 2 ∧ posOf p (s.coords ++ rest) 0 = some x ∧
      posOf p (s.coords ++ rest) 1 = some y ∧ rank p s = some (x * len p + y + 1)) ∨
    (rank p s = none ∧ ¬(s.tag = 0 ∧ s.coords.length = 0) ∧
      ¬(s.tag = 1 ∧ s.coords.length = 2 ∧ (posOf p (s.coords ++ rest) 0).isSome ∧
        (posOf p (s.coords ++ rest) 1).isSome)) := by
  rcases s with ⟨tag, cs, ar⟩
  match cs, ar with
  | [], _ =>
    by_cases t0 : tag = 0
    · subst t0; exact .inl ⟨rfl, rfl, by simp [rank]⟩
    · refine .inr (.inr ⟨?_, by simp [t0], by simp⟩)
      by_cases t1 : tag = 1
      · subst t1; simp [rank, pairRank]
      · simp [rank, t0, t1]
  | [c], _ =>
    refine .inr (.inr ⟨?_, by simp, by simp⟩)
    by_cases t1 : tag = 1
    · subst t1; simp [rank, pairRank]
    · simp [rank, t1]
  | [c1, c2], _ =>
    by_cases t1 : tag = 1
    · subst t1
      cases g1 : coordAbs p c1 with
      | none =>
        refine .inr (.inr ⟨by simp [rank, pairRank, g1], by simp, ?_⟩)
        simp [posOf, g1]
      | some x =>
        cases g2 : coordAbs p c2 with
        | none =>
          refine .inr (.inr ⟨by simp [rank, pairRank, g1, g2], by simp, ?_⟩)
          simp [posOf, g2]
        | some y =>
          exact .inr (.inl ⟨x, y, rfl, rfl, by simp [posOf, g1], by simp [posOf, g2],
            by simp [rank, pairRank, g1, g2]⟩)
    · refine .inr (.inr ⟨?_, by simp, by simp [t1]⟩)
      simp [rank, t1]
  | _ :: _ :: _ :: _, ar => simp at ar

theorem before_n (p : List (List Bool)) (cs : List (Nat × Nat)) (h : Nat) :
    before (posOf p cs h) (len p) = (posOf p cs h).isSome := by
  cases e : posOf p cs h with
  | none => rfl
  | some x => have := posOf_lt p cs h x e; simp [before, this]

end

section

theorem view_rank (p : List (List Bool)) : (view p).rank = rank p := rfl
theorem view_word (p : List (List Bool)) : (view p).word = sqr p.flatten := rfl

theorem pos_of (p : List (List Bool)) (s : Slot 2) (k : Nat) (h : rank p s = some k) :
    (view p).pos s = k := by simp [View.pos, view_rank, h]

theorem pos_none (p : List (List Bool)) (s : Slot 2) (h : rank p s = none) :
    (view p).pos s = 0 := by simp [View.pos, view_rank, h]

theorem live_iff (p : List (List Bool)) (s : Slot 2) : (view p).live s ↔ rank p s ≠ none := Iff.rfl

-- Evaluations of the recorded facts.
theorem ev_before (x k : Nat) (h : x < k) : before (some x) k = true := by simp [before, h]
theorem ev_atZero (x k : Nat) : atZero (some x) k = decide (x = 0 ∧ 0 < k) := rfl
theorem ev_just (x k : Nat) : justBefore (some x) k = decide (x + 1 = k) := rfl
theorem ev_adj (a b k : Nat) : adjB (some a) (some b) k = decide (a + 1 = b ∧ b < k) := rfl
theorem ev_same (a b k : Nat) : sameB (some a) (some b) k = decide (a = b ∧ a < k) := rfl
theorem ev_lt (a b k : Nat) : ltB (some a) (some b) k = decide (a < b ∧ b < k) := rfl

theorem look_sqr (p : List (List Bool)) (x y : Nat) (hx : x < len p) (hy : y < len p) :
    look (sqr p.flatten) (x * len p + y + 1) = some (p.flatten[y]?.getD false) := by
  show (sqr p.flatten)[x * len p + y]? = _
  have g := rep_get p.flatten p.flatten.length x y hx hy
  have hy' : y < p.flatten.length := hy
  unfold sqr len
  rw [g, List.getElem?_eq_getElem hy']
  rfl

theorem marked_one (p : List (List Bool)) (s : Slot 2) :
    reader.read p (.one s) = Test.observe (view p) (.one s) := by
  rw [read_spec]
  show out (spec (init [s.tag, s.coords.length]) (posOf p s.coords) p.flatten (len p)) =
    ((view p).live s, (view p).label s, False)
  have c := slot_cases p s []
  simp only [List.append_nil] at c
  unfold View.label
  rw [view_word]
  rcases c with ⟨h0, hc, hr⟩ | ⟨x, y, h1, hl, e0, e1, hr⟩ | ⟨hr, nO, nL⟩
  · rw [pos_of p s 0 hr]
    have : (s.tag == 1 && s.coords.length == 2) = false := by simp [h0]
    simp only [out, spec, init, h0, hc, List.length_nil]
    refine Prod.ext (propext ?_) rfl
    dsimp only; rw [live_iff, hr]; simp
  · have hx := posOf_lt p _ 0 x e0
    have hy := posOf_lt p _ 1 y e1
    rw [pos_of p s _ hr, look_sqr p x y hx hy]
    simp only [out, spec, init, h1, hl, e0, e1, ev_before x _ hx, ev_before y _ hy, letterB, hy]
    refine Prod.ext (propext ?_) rfl
    dsimp only; rw [live_iff, hr]; simp
  · rw [pos_none p s hr]
    have b0 := before_n p s.coords 0
    have b1 := before_n p s.coords 1
    have o : (s.tag == 0 && s.coords.length == 0) = false := by
      cases h : (s.tag == 0 && s.coords.length == 0)
      · rfl
      · simp at h; exact absurd ⟨h.1, by rw [h.2]; rfl⟩ nO
    have l : (s.tag == 1 && s.coords.length == 2 && before (posOf p s.coords 0) (len p) &&
        before (posOf p s.coords 1) (len p)) = false := by
      rw [b0, b1]
      cases h : (s.tag == 1 && s.coords.length == 2 && (posOf p s.coords 0).isSome &&
          (posOf p s.coords 1).isSome)
      · rfl
      · simp at h; exact absurd ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩ nL
    simp only [out, spec, init, o, l]
    refine Prod.ext (propext ?_) rfl
    dsimp only; rw [live_iff, hr]; simp

theorem tdead_flags (p : List (List Bool)) (t : Slot 2)
    (mO : ¬(t.tag = 0 ∧ t.coords.length = 0))
    (mL : ¬(t.tag = 1 ∧ t.coords.length = 2 ∧ (posOf p t.coords 0).isSome = true ∧
      (posOf p t.coords 1).isSome = true)) :
    (t.tag == 0 && t.coords.length == 0) = false ∧
    (t.tag == 1 && t.coords.length == 2 && before (posOf p t.coords 0) (len p) &&
        before (posOf p t.coords 1) (len p)) = false := by
  constructor
  · cases h : (t.tag == 0 && t.coords.length == 0)
    · rfl
    · simp at h; exact absurd ⟨h.1, by rw [h.2]; rfl⟩ mO
  · rw [before_n, before_n]
    cases h : (t.tag == 1 && t.coords.length == 2 && (posOf p t.coords 0).isSome &&
        (posOf p t.coords 1).isSome)
    · rfl
    · simp at h; exact absurd ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩ mL

theorem marked_two (p : List (List Bool)) (s t : Slot 2) :
    reader.read p (.two s t) = Test.observe (view p) (.two s t) := by
  rw [read_spec]
  show out (spec (init [s.tag, s.coords.length, t.tag, t.coords.length])
      (posOf p (s.coords ++ t.coords)) p.flatten (len p)) =
    ((view p).prev s t, none, (view p).less s t)
  have ct := slot_cases p t []
  simp only [List.append_nil] at ct
  unfold View.prev View.less
  rcases slot_cases p s t.coords with ⟨h0, hc, hr⟩ | ⟨x, y, h1, hl, e0, e1, hr⟩ | ⟨hr, nO, nL⟩
  · -- s is the origin: position 0, so t must be the origin for prev; less is false
    rw [pos_of p s 0 hr]
    have sl : (s.tag == 1 && s.coords.length == 2) = false := by simp [h0]
    simp only [out, spec, init, sl, Bool.false_and, Bool.false_eq_true]
    refine Prod.ext (propext ?_) (Prod.ext rfl (propext ?_))
    · rcases ct with ⟨g0, gc, gr⟩ | ⟨u, v, g1, gl, f0, f1, gr⟩ | ⟨gr, mO, mL⟩
      · dsimp only; simp [g0, gc, view_rank, gr]
      · dsimp only; simp [g1, view_rank, gr]
      · dsimp only; simp [(tdead_flags p t mO mL).1, view_rank, gr]
    · dsimp only; simp
  · -- s is a live output position (x, y)
    have hx := posOf_lt p _ 0 x e0
    have hy := posOf_lt p _ 1 y e1
    have e2 : posOf p (s.coords ++ t.coords) 2 = posOf p t.coords 0 := by
      have := posOf_append p s.coords t.coords 0; rwa [hl] at this
    have e3 : posOf p (s.coords ++ t.coords) 3 = posOf p t.coords 1 := by
      have := posOf_append p s.coords t.coords 1; rwa [hl] at this
    have npos : 0 < len p := by omega
    rw [pos_of p s _ hr, Nat.add_sub_cancel]
    simp only [out, spec, init, e0, e1, e2, e3, h1, hl, ev_before x _ hx, ev_before y _ hy,
      beq_self_eq_true, Bool.and_self]
    rcases ct with ⟨g0, gc, gr⟩ | ⟨u, v, g1, gl, f0, f1, gr⟩ | ⟨gr, mO, mL⟩
    · have n2 : posOf p t.coords 0 = none := by simp [posOf, gc]
      have n3 : posOf p t.coords 1 = none := by simp [posOf, gc]
      have z : x * len p + y = 0 ↔ x = 0 ∧ y = 0 := by
        have := pair_eq (n := len p) (a := x) (b := y) (c := 0) (d := 0) hy npos
        simpa using this
      have gl0 : t.coords.length = 0 := by rw [gc]; rfl
      rw [pos_of p t 0 gr]
      simp only [g0, gl0, n2, n3, ev_atZero, before]
      refine Prod.ext (propext ?_) (Prod.ext rfl (propext ?_))
      · dsimp only; rw [view_rank, gr]; simp only [Option.some.injEq]
        rw [show (0 = x * len p + y) ↔ (x = 0 ∧ y = 0) from by rw [eq_comm]; exact z]
        simp [npos]
      · dsimp only; rw [live_iff, gr]; simp
    · have hu := posOf_lt p _ 0 u f0
      have hv := posOf_lt p _ 1 v f1
      have sc := pair_succ (n := len p) (a := u) (b := v) (c := x) (d := y) hv hy
      have lt := pair_lt (n := len p) (a := u) (b := v) (c := x) (d := y) hv hy
      rw [pos_of p t _ gr]
      simp only [g1, gl, f0, f1, ev_before u _ hu, ev_before v _ hv, ev_atZero, ev_just, ev_adj,
        ev_same, ev_lt]
      refine Prod.ext (propext ?_) (Prod.ext rfl (propext ?_))
      · dsimp only; rw [view_rank, gr]; simp only [Option.some.injEq]; rw [sc]; simp; omega
      · dsimp only; rw [live_iff, gr, Nat.add_lt_add_iff_right, lt]; simp; omega
    · obtain ⟨tO, tL⟩ := tdead_flags p t mO mL
      simp only [tO, tL]
      refine Prod.ext (propext ?_) (Prod.ext rfl (propext ?_))
      · dsimp only; rw [view_rank, gr]; simp
      · dsimp only; rw [live_iff, gr]; simp
  · -- s is dead: position 0
    rw [pos_none p s hr]
    have b0 := before_n p (s.coords ++ t.coords) 0
    have b1 := before_n p (s.coords ++ t.coords) 1
    have sl : (s.tag == 1 && s.coords.length == 2 && before (posOf p (s.coords ++ t.coords) 0) (len p) &&
        before (posOf p (s.coords ++ t.coords) 1) (len p)) = false := by
      rw [b0, b1]
      cases h : (s.tag == 1 && s.coords.length == 2 && (posOf p (s.coords ++ t.coords) 0).isSome &&
          (posOf p (s.coords ++ t.coords) 1).isSome)
      · rfl
      · simp at h; exact absurd ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩ nL
    simp only [out, spec, init, sl, Bool.false_eq_true]
    refine Prod.ext (propext ?_) (Prod.ext rfl (propext ?_))
    · rcases ct with ⟨g0, gc, gr⟩ | ⟨u, v, g1, gl, f0, f1, gr⟩ | ⟨gr, mO, mL⟩
      · dsimp only; simp [g0, gc, view_rank, gr]
      · dsimp only; simp [g1, view_rank, gr]
      · dsimp only; simp [(tdead_flags p t mO mL).1, view_rank, gr]
    · dsimp only; simp

theorem marked (p : List (List Bool)) (t : Test 2) :
    reader.read p t = t.observe (view p) := by
  cases t with
  | one s => exact marked_one p s
  | two s t => exact marked_two p s t

end

section

def squaring : Interpretation Bool Bool 2 where
  run := sqr
  view := view
  word _ := rfl
  reader := reader
  marked := marked

theorem squaring_run (w : List Bool) : squaring.run w = (List.replicate w.length w).flatten := rfl

example : squaring.run [true, false] = [true, false, true, false] := rfl
example : squaring.run [true, false, false] =
    [true, false, false, true, false, false, true, false, false] := rfl

theorem squaring_tagged : squaring.Tagged 2 := by
  intro w s hs
  cases h : rank w s with
  | none => exact absurd h hs
  | some k =>
    rcases (rank_spec w s k).mp h with ⟨_, h0, _⟩ | ⟨h1, _⟩
    · rw [h0]; decide
    · rw [h1]; decide

theorem alphabet_all : ∀ a : Bool, a ∈ [false, true] := by decide

/-- The repository's main theorem, applied to squaring against itself. -/
theorem squaring_short_witness :
    (∀ w, squaring.run w = squaring.run w) ↔
    (∀ w : List Bool,
      w.length ≤ horizon squaring.reader.count squaring.reader.count 2 2 2 2 →
      squaring.run w = squaring.run w) :=
  short_witness [false, true] alphabet_all squaring squaring 2 squaring_tagged squaring_tagged

/-- The decision procedure, instantiated for squaring. -/
def squaring_decide : Decidable (∀ w, squaring.run w = squaring.run w) :=
  polyregular_all [false, true] alphabet_all squaring squaring 2 squaring_tagged squaring_tagged

#print axioms squaring
#print axioms squaring_tagged
#print axioms squaring_short_witness
#print axioms squaring_decide

end

end Squaring
