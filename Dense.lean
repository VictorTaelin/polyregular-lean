-- Short templates are dense
-- =========================
-- A sketch is a list of items, each a letter or the dictionary of a
-- color. It lays out as loops and literal words, and fits the words that
-- repeat each loop at least once. The matrix of every word lies in the
-- closure of the matrices of the words that fit a short sketch: take a
-- shortest sketch whose closure holds it; were it long, Ramsey's theorem
-- would cut it into many consecutive groups of one idempotent color, and
-- the rule would replace the two middle groups by one dictionary.
import Rule
import Ramsey

namespace Words.Cover

variable {A ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

noncomputable def Model.lay (M : Model A ι) (alphabet : List A) :
    A ⊕ Nat → List (List A × List A)
  | .inl a => [([], [a])]
  | .inr f => M.dict alphabet f

def Model.Fits (M : Model A ι) (alphabet : List A) (τ : List (A ⊕ Nat))
    (z : List A) : Prop :=
  ∃ e : Nat → Nat, z = unroll (τ.flatMap (M.lay alphabet)) e

def Model.Tame (M : Model A ι) (τ : List (A ⊕ Nat)) : Prop :=
  ∀ f, Sum.inr f ∈ τ → M.Idem f

def Model.width (M : Model A ι) : Nat :=
  ramsey M.colors (2 * Graded.height ι + 4)

def Model.Known (M : Model A ι) (alphabet : List A) (z : List A) : Prop :=
  ∃ τ, τ.length < M.width ∧ M.Tame τ ∧ M.Fits alphabet τ z

-- The items of a sketch from position i up to position j.
def seg (τ : List (A ⊕ Nat)) (i j : Nat) : List (A ⊕ Nat) := (τ.drop i).take (j - i)

variable (M : Model A ι) (alphabet : List A)

theorem power_nil : ∀ k, power ([] : List A) k = []
  | 0 => rfl
  | k+1 => power_nil k

theorem unroll_append (ps qs : List (List A × List A)) (e : Nat → Nat) :
    unroll (ps ++ qs) e = unroll ps e ++ unroll qs (fun i => e (i + ps.length)) := by
  induction ps generalizing e with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, x⟩ := p
    rw [List.cons_append, unroll, unroll, ih]
    exact (List.append_assoc _ _ _).symm

theorem unroll_glue (ps qs : List (List A × List A)) (e e' : Nat → Nat) :
    ∃ g, unroll ps e ++ unroll qs e' = unroll (ps ++ qs) g := by
  induction ps generalizing e with
  | nil => exact ⟨e', rfl⟩
  | cons p ps ih =>
    obtain ⟨y, x⟩ := p
    obtain ⟨g, eq⟩ := ih (fun i => e (i+1))
    exact ⟨fun i => i.casesOn (e 0) g, by rw [unroll, List.append_assoc, eq]; rfl⟩

theorem Model.fits_append (τ σ : List (A ⊕ Nat)) (z : List A) :
    M.Fits alphabet (τ ++ σ) z ↔
      ∃ x y, M.Fits alphabet τ x ∧ M.Fits alphabet σ y ∧ z = x ++ y := by
  unfold Model.Fits
  rw [List.flatMap_append]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, _, ⟨e, rfl⟩, ⟨_, rfl⟩, unroll_append _ _ e⟩
  · rintro ⟨_, _, ⟨e, rfl⟩, ⟨e', rfl⟩, rfl⟩
    exact unroll_glue _ _ e e'

theorem unroll_letters (w : List A) (e : Nat → Nat) :
    unroll ((w.map Sum.inl).flatMap (M.lay alphabet)) e = w := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    show unroll (([], [a]) :: (w.map Sum.inl).flatMap (M.lay alphabet)) e = a :: w
    rw [unroll, power_nil, ih]
    rfl

theorem Model.fits_letters (w z : List A) :
    M.Fits alphabet (w.map .inl) z ↔ z = w :=
  ⟨fun ⟨e, h⟩ => h.trans (unroll_letters M alphabet w e),
    fun h => ⟨fun _ => 0, h.trans (unroll_letters M alphabet w _).symm⟩⟩

theorem Model.fits_dict (f : Nat) (z : List A) :
    M.Fits alphabet [.inr f] z ↔ M.Says alphabet f z := by
  unfold Model.Fits
  rw [List.flatMap_singleton]
  exact Iff.rfl

theorem Model.known_nil : M.Known alphabet [] :=
  ⟨[], Nat.pow_pos (Nat.succ_pos _), (fun _ mem => nomatch mem), fun _ => 0, rfl⟩

-- All the words that fit a tame sketch have one color.
theorem Model.fits_color (all : ∀ a, a ∈ alphabet) {σ : List (A ⊕ Nat)}
    (tame : M.Tame σ) {z z' : List A} (h : M.Fits alphabet σ z)
    (h' : M.Fits alphabet σ z') : M.color z = M.color z' := by
  induction σ generalizing z z' with
  | nil =>
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := h'
    rfl
  | cons i σ ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := (M.fits_append alphabet [i] σ z).mp h
    obtain ⟨x', y', hx', hy', rfl⟩ := (M.fits_append alphabet [i] σ z').mp h'
    have tail := ih (fun f mem => tame f (List.mem_cons_of_mem i mem)) hy hy'
    have head : M.color x = M.color x' := by
      cases i with
      | inl a =>
        rw [(M.fits_letters alphabet [a] x).mp hx, (M.fits_letters alphabet [a] x').mp hx']
      | inr f =>
        have idem := tame f List.mem_cons_self
        exact (Model.Says.color idem all ((M.fits_dict alphabet f x).mp hx)).trans
          (Model.Says.color idem all ((M.fits_dict alphabet f x').mp hx')).symm
    exact (M.right x x' y head).trans (M.left y y' x' tail)

theorem Model.fits_seg (τ : List (A ⊕ Nat)) {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k)
    (z : List A) : M.Fits alphabet (seg τ i k) z ↔
      ∃ x y, M.Fits alphabet (seg τ i j) x ∧ M.Fits alphabet (seg τ j k) y ∧ z = x ++ y := by
  have e : seg τ i k = seg τ i j ++ seg τ j k := by
    unfold seg
    rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
      Nat.add_sub_of_le ij]
  rw [e]
  exact M.fits_append alphabet _ _ z

theorem climb {p : Nat → Nat} {k : Nat} (inc : ∀ a, a < k → p a < p (a+1)) {a b : Nat}
    (ab : a ≤ b) (bk : b ≤ k) : p a ≤ p b := by
  induction ab with
  | refl => exact Nat.le_refl _
  | step ab ih => exact Nat.le_trans (ih (Nat.le_of_succ_le bk)) (Nat.le_of_lt (inc _ bk))

-- A long tame sketch is replaced by a shorter one whose words are as dense.
theorem Model.shorten (all : ∀ a, a ∈ alphabet) {τ : List (A ⊕ Nat)} (tame : M.Tame τ)
    {h : Nat} (big : Graded.height ι ≤ h + 1) (long : ramsey M.colors (2 * h + 4) ≤ τ.length) :
    ∃ σ, σ.length < τ.length ∧ M.Tame σ ∧ ∀ z, M.Fits alphabet τ z →
      Cl (fun y => ∃ z', M.Fits alphabet σ z' ∧ y = M.J z') (M.J z) := by
  obtain ⟨c, p, inc, top, mono⟩ := ramsey_spec M.colors (2 * h + 4)
    (fun i j => M.color (unroll ((seg τ i j).flatMap (M.lay alphabet)) (fun _ => 0)))
    (fun _ _ _ => M.few _)
  have sub (i j : Nat) : M.Tame (seg τ i j) :=
    fun f mem => tame f (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  have col : ∀ a b, a < b → b ≤ 2 * h + 4 → ∀ z,
      M.Fits alphabet (seg τ (p a) (p b)) z → M.color z = c :=
    fun a b lt le z fits =>
      (M.fits_color alphabet all (sub _ _) fits ⟨_, rfl⟩).trans (mono a b lt le)
  have idem : M.Idem c := by
    have fs : M.Fits alphabet (seg τ (p 0) (p 1)) _ := ⟨fun _ => 0, rfl⟩
    have ft : M.Fits alphabet (seg τ (p 1) (p 2)) _ := ⟨fun _ => 0, rfl⟩
    have cs := col 0 1 (by omega) (by omega) _ fs
    exact ⟨_, cs, (M.left _ _ _ (cs.trans (col 1 2 (by omega) (by omega) _ ft).symm)).trans
      (col 0 2 (by omega) (by omega) _ ((M.fits_seg alphabet τ (climb inc (by omega) (by omega))
        (climb inc (by omega) (by omega)) _).mpr ⟨_, _, fs, ft, rfl⟩))⟩
  have stack : ∀ n a b, b = a + n + 1 → b ≤ 2 * h + 4 → ∀ x,
      M.Fits alphabet (seg τ (p a) (p b)) x → M.Stack c (n+1) x := by
    intro n
    induction n with
    | zero => exact fun a b eb le x fits => .one (col a b (by omega) le x fits)
    | succ n ih =>
      intro a b eb le x fits
      obtain ⟨x1, x2, f1, f2, rfl⟩ := (M.fits_seg alphabet τ
        (climb inc (b := a + n + 1) (by omega) (by omega)) (climb inc (by omega) le) x).mp fits
      exact .more (ih a _ rfl (by omega) x1 f1) (col _ b (by omega) le x2 f2)
  have s1 : p (h + 1) < p (h + 2) := inc _ (by omega)
  have s2 : p (h + 2) < p (h + 3) := inc _ (by omega)
  have s3 : p (h + 3) ≤ p (2 * h + 4) := climb inc (by omega) (Nat.le_refl _)
  refine ⟨seg τ 0 (p (h + 1)) ++ ([.inr c] ++ seg τ (p (h + 3)) τ.length), ?_, ?_, ?_⟩
  · simp only [seg, List.length_append, List.length_take, List.length_drop,
      List.length_singleton]
    omega
  · exact fun f mem => (List.mem_append.mp mem).elim (sub _ _ f) fun m =>
      (List.mem_append.mp m).elim (fun m => Sum.inr.inj (List.mem_singleton.mp m) ▸ idem)
        (sub _ _ f)
  · intro z fits
    rw [← (List.take_length : seg τ 0 τ.length = τ)] at fits
    obtain ⟨u, _, fu, fr, rfl⟩ :=
      (M.fits_seg alphabet τ (j := p (h + 1)) (Nat.zero_le _) (by omega) z).mp fits
    obtain ⟨m, v, fm, fv, rfl⟩ :=
      (M.fits_seg alphabet τ (j := p (h + 3)) (by omega) (by omega) _).mp fr
    obtain ⟨pre, x, -, fx, rfl⟩ := (M.fits_seg alphabet τ (Nat.zero_le _)
      (climb inc (Nat.zero_le _) (by omega)) u).mp fu
    obtain ⟨y, post, fy, -, rfl⟩ := (M.fits_seg alphabet τ s3 (by omega) v).mp fv
    have mat (q : List A) : M.J (pre ++ x ++ (q ++ (y ++ post))) =
        M.J pre * M.J (x ++ q ++ y) * M.J post := by
      rw [← M.mult, ← M.mult]
      simp only [List.append_assoc]
    rw [mat]
    refine (Cl.map (G := fun t => M.J pre * t * M.J post)
      (((Map.const _).mul Map.id).mul (Map.const _))
      (idem.rule all big (stack h 0 _ (by omega) (by omega) x fx)
        (col _ _ (by omega) (by omega) m fm)
        (stack h _ _ (by omega) (Nat.le_refl _) y fy))).mono ?_
    rintro _ ⟨_, ⟨w, says, rfl⟩, rfl⟩
    exact ⟨_, (M.fits_append alphabet _ _ _).mpr ⟨_, _, fu, (M.fits_append alphabet _ _ _).mpr
      ⟨w, _, (M.fits_dict alphabet c w).mpr says, fv, rfl⟩, rfl⟩, (mat w).symm⟩

theorem Model.dense (all : ∀ a, a ∈ alphabet) (w : List A) :
    Cl (fun y => ∃ z, M.Known alphabet z ∧ y = M.J z) (M.J w) := by
  have main : ∀ n (τ : List (A ⊕ Nat)), τ.length = n → M.Tame τ →
      Cl (fun y => ∃ z, M.Fits alphabet τ z ∧ y = M.J z) (M.J w) →
      Cl (fun y => ∃ z, M.Known alphabet z ∧ y = M.J z) (M.J w) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro τ len tame cl
      by_cases short : τ.length < M.width
      · exact cl.mono (fun y ⟨z, fits, e⟩ => ⟨z, ⟨τ, short, tame, fits⟩, e⟩)
      · obtain ⟨σ, less, tame', step⟩ :=
          M.shorten alphabet all tame (Nat.le_succ _) (Nat.le_of_not_lt short)
        exact ih σ.length (len ▸ less) σ rfl tame'
          (cl.trans (fun y ⟨z, fits, e⟩ => e ▸ step z fits))
  refine main _ (w.map .inl) rfl ?_ (Cl.base ⟨w, (M.fits_letters alphabet w w).mpr rfl, rfl⟩)
  intro f mem
  obtain ⟨a, _, e⟩ := List.mem_map.mp mem
  cases e

end Words.Cover
