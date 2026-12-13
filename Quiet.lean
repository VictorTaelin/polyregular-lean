-- Quiet values are forms
-- ======================
-- After a word v read without placing a track, the value of a spot of a
-- reader depends on v only through the flow of v: the state is picked by
-- one entry of it, and the heard count is linear in it. The root of the
-- count is a product of linear factors, made homogeneous by a row of the
-- flow that sums to one. So the quiet value is a form in the matrix of v
-- of any model that carries the flow of the reader.
import Anchors
import Forms

namespace Words.Cover

variable {A B ι : Type} [Enum ι]

def hroot : List Rat → Rat → Rat → Rat
  | [], _, _ => 1
  | r::rs, x, y => (x - r * y) * hroot rs x y

theorem hroot_one (rs : List Rat) (x : Rat) : hroot rs x 1 = root rs x := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [hroot, root, ih, Rat.mul_one]

-- A function of a word that is a form of degree n in its matrix.
def Seen (J : List A → Mat ι) (n : Nat) (F : List A → Rat) : Prop :=
  ∃ g, Form n g ∧ ∀ v, F v = g (J v)

variable {J : List A → Mat ι} {n m : Nat} {F G : List A → Rat}

theorem Seen.congr (e : ∀ v, F v = G v) (h : Seen J n F) : Seen J n G := by
  obtain ⟨g, form, eq⟩ := h
  exact ⟨g, form, fun v => (e v).symm.trans (eq v)⟩

theorem Seen.zero (J : List A → Mat ι) (n : Nat) : Seen J n (fun _ => 0) :=
  ⟨fun _ => 0, ⟨fun _ => 0, fun _ => (sum_none (fun _ _ => Rat.zero_mul _)).symm⟩,
    fun _ => rfl⟩

theorem Seen.smul (a : Rat) (h : Seen J n F) : Seen J n (fun v => a * F v) := by
  obtain ⟨g, form, eq⟩ := h
  exact ⟨_, form.smul a, fun v => congrArg (fun y => a * y) (eq v)⟩

theorem Seen.add (h : Seen J n F) (k : Seen J n G) : Seen J n (fun v => F v + G v) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, hf.add hg, fun v => by rw [← ef, ← eg]⟩

theorem Seen.mul (h : Seen J m F) (k : Seen J n G) :
    Seen J (m + n) (fun v => F v * G v) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, hf.mul hg, fun v => by rw [← ef, ← eg]⟩

theorem Seen.sum {κ : Type} (l : List κ) (F : κ → List A → Rat)
    (h : ∀ k ∈ l, Seen J n (F k)) : Seen J n (fun v => sum l (fun k => F k v)) := by
  induction l with
  | nil => exact Seen.zero J n
  | cons k ks ih =>
    exact (h k List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

theorem Seen.hroot (h : Seen J 1 F) (k : Seen J 1 G) (rs : List Rat) :
    Seen J rs.length (fun v => hroot rs (F v) (G v)) := by
  induction rs with
  | nil => exact ⟨fun _ => 1, Form.const 1, fun _ => rfl⟩
  | cons r rs ih =>
    have lin : Seen J 1 (fun v => F v - r * G v) :=
      (h.add (k.smul (-r))).congr (fun v => by grind)
    rw [List.length_cons, Nat.add_comm]
    exact lin.mul ih

variable [DecidableEq ι] {R : DFA A B} {D : Nat} (em : Cell R.count D → ι)

theorem Seen.entry (J : List A → Mat ι) (i j : ι) : Seen J 1 (fun v => J v i j) :=
  ⟨_, Form.entry i j, fun _ => rfl⟩

-- The cell of a state with no shift and no track used.
def base {c : Nat} (D : Nat) {q : Nat} (h : q < c) : Cell c D :=
  ⟨(0, q, List.replicate D false), Nat.zero_le _, h, List.length_replicate⟩

-- The entry of the model that tells whether the unmarked word takes the
-- state q to the state q'.
open Classical in
noncomputable def lamp (em : Cell R.count D → ι) (q q' : Nat) (x : Mat ι) : Rat :=
  if h : q < R.count ∧ q' < R.count then x (em (base D h.1)) (em (base D h.2)) else 0

theorem lamp_seen (J : List A → Mat ι) (q q' : Nat) :
    Seen J 1 (fun v => lamp em q q' (J v)) := by
  unfold lamp
  split
  · exact Seen.entry J _ _
  · exact Seen.zero J 1

variable (link : ∀ v i j, J v (em i) (em j) = flow R D v i j)
include link

omit [Enum ι] [DecidableEq ι] in
theorem lamp_flow {q : Nat} (v : List A) (lt : q < R.count) (q' : Nat) :
    lamp em q q' (J v) = if q' = R.silent v q then 1 else 0 := by
  unfold lamp
  split
  · next h =>
    refine (link v _ _).trans ((flow_diag R D v (base D h.1) (base D h.2) rfl rfl).trans ?_)
    by_cases e : q' = R.silent v q
    · rw [ite_eq_left e]; exact bit_true e.symm
    · rw [ite_eq_right e]; exact bit_false (fun h => e h.symm)
  · next h =>
    rw [ite_eq_right]
    intro e
    exact h ⟨lt, e ▸ R.silent_legal v q lt⟩

-- Summing a function of the state against the lamps picks the state the
-- unmarked word leads to.
omit [Enum ι] [DecidableEq ι] in
theorem lamp_pick {q : Nat} (v : List A) (lt : q < R.count) (f : Nat → Rat) :
    sum (List.range R.count) (fun q' => lamp em q q' (J v) * f q') =
      f (R.silent v q) := by
  rw [← sum_pick (R.silent v q) f List.nodup_range
    (List.mem_range.mpr (R.silent_legal v q lt))]
  apply sum_congr
  intro q' _
  rw [lamp_flow em link v lt]
  by_cases e : q' = R.silent v q
  · rw [ite_eq_left e, ite_eq_left e, Rat.one_mul]
  · rw [ite_eq_right e, ite_eq_right e, Rat.zero_mul]

theorem peek_seen (L P : Mat (Cell R.count D)) (i j : Nat × Nat × List Bool) :
    Seen J 1 (fun v => peek (L * flow R D v * P) i j) := by
  unfold peek
  split
  · split
    · next hi hj =>
      refine (Seen.sum Enum.all (fun x v => sum Enum.all (fun y =>
        (L (cell i hi) y * P x (cell j hj)) * J v (em y) (em x)))
        (fun x _ => Seen.sum Enum.all _ (fun y _ =>
          (Seen.entry J (em y) (em x)).smul _))).congr ?_
      intro v
      rw [mul_apply]
      apply sum_congr
      intro x _
      rw [mul_apply, ← sum_scale]
      apply sum_congr
      intro y _
      rw [link v y x]
      grind
    · exact Seen.zero J 1
  · exact Seen.zero J 1

theorem heard_seen (t d tag r : Nat) (L P : Mat (Cell R.count D)) :
    Seen J 1 (fun v => heard R t d D tag r (L * flow R D v * P)) := by
  unfold heard
  exact Seen.sum (List.range t) _ (fun _ _ => Seen.sum (List.range (d+1)) _ (fun _ _ =>
    Seen.sum (List.range R.count) _ (fun _ _ => (peek_seen em link L P _ _).smul _)))

-- The quiet value of a spot is a form in the matrix of the word read.
theorem Spot.quiet_seen (t d : Nat) (c : B) (rs : List Rat) (s : Spot R D)
    (w : List A) : Seen J (rs.length + 1) (fun v => (s.quiet v).val t d c rs w) := by
  have row : Seen J 1 (fun v =>
      sum (List.range R.count) (fun q' => lamp em s.state q' (J v) * 1)) :=
    Seen.sum (List.range R.count) (fun q' v => lamp em s.state q' (J v) * 1)
      (fun q' _ => ((lamp_seen em J s.state q').smul 1).congr (fun v => Rat.mul_comm _ _))
  unfold Spot.val
  refine Seen.sum (places s.free 0 w.length)
    (fun cs v => (s.quiet v).term t d c rs w cs) (fun cs _ => ?_)
  have state : Seen J 1 (fun v => sum (List.range R.count) (fun q' =>
      lamp em s.state q' (J v) *
        bit ((R.finish (R.chunk cs 0 w 0 q')).2.1 = some c))) :=
    Seen.sum (List.range R.count) (fun q' v => lamp em s.state q' (J v) *
        bit ((R.finish (R.chunk cs 0 w 0 q')).2.1 = some c))
      (fun q' _ => ((lamp_seen em J s.state q').smul _).congr (fun v => Rat.mul_comm _ _))
  have count := (heard_seen em link t d s.tag s.free.length s.left
    (gate R D w 0 cs)).hroot row rs
  rw [Nat.add_comm]
  refine (state.mul count).congr ?_
  intro v
  rw [lamp_pick em link v s.ok, lamp_pick em link v s.ok, hroot_one]
  rfl

theorem anchor_poly (t d : Nat) (c : B) (rs : List Rat) (s : Spot R D) (w : List A) :
    ∃ cf : List (ι × ι) → Rat, ∀ v,
      (anchor R D t d c rs).val ((anchor R D t d c rs).quiet s v) w =
        sum (tuples pairs (rs.length + 1)) (fun k => cf k * mono k (J v)) := by
  obtain ⟨g, ⟨cf, hc⟩, eq⟩ := s.quiet_seen em link t d c rs w
  exact ⟨cf, fun v => (eq v).trans (hc _)⟩

end Words.Cover
