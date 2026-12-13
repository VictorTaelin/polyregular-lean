-- Live slots sit on real sites
-- ============================
-- The reader asks for marks only at the sites of its input, so a coordinate
-- outside the input can move to any other outside site and the slot stays
-- live. That would give more live slots than positions of the output word,
-- each with its own rank: so every coordinate of a live slot is a real site.
import Automata

namespace Words.Unfold

variable {A B : Type} {d : Nat}

theorem marks_swap (i j : Nat) (pre post : List (Nat × Nat)) (c e : Nat × Nat)
    (h : Nat) (hc : c ≠ (i,j)) (he : e ≠ (i,j)) :
    marks i j (pre ++ c :: post) h = marks i j (pre ++ e :: post) h := by
  induction pre generalizing h with
  | nil =>
    obtain ⟨cb,ck⟩ := c
    obtain ⟨eb,ek⟩ := e
    simp only [List.nil_append, marks]
    rw [ite_eq_right (fun x => hc (by rw [x.1, x.2])),
      ite_eq_right (fun x => he (by rw [x.1, x.2]))]
  | cons a pre ih => simp only [List.cons_append, marks, ih]

theorem chunk_same (R : DFA A B) (cs ds : List (Nat × Nat)) (i : Nat)
    (u : List A) (j q : Nat)
    (same : ∀ k, k < u.length → marks i (j+k) cs 0 = marks i (j+k) ds 0) :
    R.chunk cs i u j q = R.chunk ds i u j q := by
  induction u generalizing j q with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.chunk, DFA.chunk,
      show marks i j cs 0 = marks i j ds 0 from same 0 (Nat.succ_pos _)]
    exact ih _ _ (fun k hk => by
      rw [Nat.add_right_comm]; exact same (k+1) (Nat.succ_lt_succ hk))

theorem scan_same (R : DFA A B) (cs ds : List (Nat × Nat))
    (w : List (List A)) (i q : Nat)
    (same : ∀ p u k, w[p]? = some u → k < u.length →
      marks (i+p) k cs 0 = marks (i+p) k ds 0) :
    R.scan cs w i q = R.scan ds w i q := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.scan, DFA.scan, chunk_same R cs ds i a 0 q (fun k hk => by
      rw [Nat.zero_add]; exact same 0 a k rfl hk)]
    exact ih _ _ (fun p u k e hk => by
      rw [Nat.add_right_comm]; exact same (p+1) u k e hk)

theorem rank_pos (v : View B d) (s : Slot d) (live : v.live s) :
    v.rank s = some (v.pos s) := by
  unfold View.pos
  cases h : v.rank s with
  | none => exact absurd h live
  | some k => rfl

theorem real (T : Interpretation A B d) (w : List (List A)) (s : Slot d)
    (live : (T.view w).live s) (c : Nat × Nat) (mem : c ∈ s.coords) :
    ∃ u, w[c.1]? = some u ∧ c.2 < u.length := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  have size (e : Nat × Nat) : (pre ++ e :: post).length = s.coords.length := by
    rw [eq, List.length_append, List.length_append, List.length_cons,
      List.length_cons]
  let alt (i : Nat) : Slot d :=
    ⟨s.tag, pre ++ (w.length+i, 0) :: post, by rw [size]; exact s.arity⟩
  let v := T.view w
  have lives (i : Nat) : v.live (alt i) := by
    have a : T.reader.read w (.one (alt i)) = T.reader.read w (.one s) := by
      unfold DFA.read
      rw [show (Test.one (alt i)).tags = (Test.one s).tags from
        congrArg (fun n => [s.tag, n]) (size _)]
      apply congrArg
      show T.reader.scan (pre ++ (w.length+i, 0) :: post) w 0 _ =
        T.reader.scan s.coords w 0 _
      rw [eq]
      apply scan_same
      intro p u k e hk
      rw [Nat.zero_add]
      apply marks_swap
      · have lt := (List.getElem?_eq_some_iff.mp e).1
        intro x
        have := (Prod.mk.inj x).1
        omega
      · intro x
        exact bad ⟨u, by rw [x]; exact e, by rw [x]; exact hk⟩
    rw [T.marked, T.marked] at a
    exact (Iff.of_eq (congrArg Prod.fst a)).mpr live
  obtain ⟨i,j,lt,_,e⟩ := pigeon (v.word.length+1) (fun i => v.pos (alt i))
    (fun i _ => Nat.lt_succ_of_le (v.pos_le _))
  have e : v.pos (alt i) = v.pos (alt j) := e
  obtain ⟨t,_,only⟩ := v.exact_pos _ (v.pos_le (alt i))
  have a := only (alt i) (rank_pos v _ (lives i))
  have b := only (alt j) (by rw [e]; exact rank_pos v _ (lives j))
  have c := congrArg Slot.coords (a.trans b.symm)
  have := (Prod.mk.inj (List.cons.inj (List.append_cancel_left c)).1).1
  omega

end Words.Unfold
