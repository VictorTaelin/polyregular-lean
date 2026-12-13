-- The size of a sketch
-- ====================
-- A sketch lays out as the tail of a template. Each item costs a bounded
-- number of letters and loops: a letter two, a dictionary the lengths of
-- its loops, which are short words between two guards. Every loop has an
-- idempotent color. The words made of a few known words with single
-- letters between them fit a sketch of bounded length.
import Dense
import Correction

namespace Words.Cover

variable {A ι κ : Type}

def geom (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => geom p n + p ^ n

theorem flat_count (l : List κ) (g : κ → List A) (b : Nat)
    (each : ∀ k ∈ l, (g k).length = b) : (l.flatMap g).length = l.length * b := by
  induction l with
  | nil => exact (Nat.zero_mul b).symm
  | cons k ks ih =>
    rw [List.flatMap_cons, List.length_append, each k List.mem_cons_self,
      ih (fun j hj => each j (List.mem_cons_of_mem k hj)), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem tuples_count (l : List κ) (n : Nat) : (tuples l n).length = l.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuples, flat_count l _ (l.length ^ n) (fun a _ => by rw [List.length_map, ih]),
      Nat.pow_succ, Nat.mul_comm]

theorem range_count (g : Nat → List A) (p : Nat) (each : ∀ n, (g n).length = p ^ n)
    (h : Nat) : ((List.range h).flatMap g).length = geom p h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, each, geom]

theorem span_append (ps qs : List (List A × List A)) :
    span (ps ++ qs) = span ps + span qs := by
  induction ps with
  | nil => rw [List.nil_append, span, Nat.zero_add]
  | cons p ps ih =>
    obtain ⟨y, x⟩ := p
    rw [List.cons_append, span, span, ih]
    omega

variable [DecidableEq ι] [Enum ι] [Graded ι] (M : Model A ι) (alphabet : List A)

omit [DecidableEq ι] [Graded ι] in
theorem pairs_count :
    (pairs : List (ι × ι)).length =
      (Enum.all : List ι).length * (Enum.all : List ι).length :=
  flat_count _ _ _ (fun _ _ => List.length_map _)

omit [DecidableEq ι] in
theorem monos_count : (monos ι).length =
    geom ((Enum.all : List ι).length * (Enum.all : List ι).length) (Graded.height ι) :=
  range_count _ _ (fun n => by rw [tuples_count, pairs_count]) _

def Model.cost (M : Model A ι) (a : Nat) : Nat :=
  geom a (M.limit + 1) * (2 * (Graded.height ι * M.colors) + M.limit + 1) + 2

variable {M alphabet} {f : Nat}

theorem Model.stock_count : (M.stock alphabet f).length ≤ geom alphabet.length (M.limit + 1) := by
  unfold Model.stock
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_of_eq (range_count _ _ (fun n => tuples_count alphabet n) _))

theorem Model.stock_short {v : List A} (h : v ∈ M.stock alphabet f) : v.length ≤ M.limit := by
  obtain ⟨n, hn, hv⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  rw [tuples_length hv]
  exact Nat.le_of_lt_succ (List.mem_range.mp hn)

theorem Model.Idem.dict_span (idem : M.Idem f) :
    span (M.dict alphabet f) ≤ M.cost alphabet.length := by
  have guard : (M.guard f).length ≤ Graded.height ι * M.colors := by
    unfold Model.guard
    rw [power_length, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ idem.rep.1
  have each (vs : List (List A)) (short : ∀ v ∈ vs, v.length ≤ M.limit) :
      span (vs.map (fun v => (M.guard f ++ v ++ M.guard f, ([] : List A)))) ≤
        vs.length * (2 * (Graded.height ι * M.colors) + M.limit + 1) := by
    induction vs with
    | nil => exact Nat.zero_le _
    | cons v vs ih =>
      have a := ih (fun u hu => short u (List.mem_cons_of_mem v hu))
      have b := short v List.mem_cons_self
      rw [List.map_cons, span, List.length_append, List.length_append, List.length_nil,
        List.length_cons, Nat.succ_mul]
      omega
  unfold Model.dict Model.cost
  exact Nat.le_trans (each _ (fun v hv => M.stock_short hv))
    (Nat.le_trans (Nat.mul_le_mul_right _ M.stock_count) (Nat.le_add_right _ _))

theorem Model.Tame.span {τ : List (A ⊕ Nat)} (tame : M.Tame τ) :
    span (τ.flatMap (M.lay alphabet)) ≤ τ.length * M.cost alphabet.length := by
  induction τ with
  | nil => exact Nat.zero_le _
  | cons i τ ih =>
    have rest := ih (fun f hf => tame f (List.mem_cons_of_mem i hf))
    have here : Words.span (M.lay alphabet i) ≤ M.cost alphabet.length := by
      cases i with
      | inl a => exact Nat.le_add_left 2 _
      | inr f => exact (tame f List.mem_cons_self).dict_span
    rw [List.flatMap_cons, span_append, List.length_cons, Nat.succ_mul]
    omega

theorem Model.Tame.loops {τ : List (A ⊕ Nat)} (tame : M.Tame τ) :
    ∀ p ∈ τ.flatMap (M.lay alphabet), M.color (p.1 ++ p.1) = M.color p.1 := by
  intro p hp
  obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hp
  cases i with
  | inl a => rw [List.mem_singleton.mp hl]; rfl
  | inr f =>
    have idem := tame f hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    have c : M.color (M.guard f ++ v ++ M.guard f) = f :=
      (idem.pad (idem.pad (M.stock_color hv) _).1 _).2
    exact (idem.mul c c).trans c.symm

theorem Model.reached (M : Model A ι) (alphabet : List A) (n : Nat) (z : List A)
    (h : Reach (M.Known alphabet) n z) :
    ∃ τ, τ.length ≤ (n + 1) * M.width + n ∧ M.Tame τ ∧ M.Fits alphabet τ z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨τ, len, tame, fits⟩ := h
    exact ⟨τ, by omega, tame, fits⟩
  | succ n ih =>
    obtain ⟨u, z', ⟨σ, len, tame, fits⟩, more, shape⟩ := h
    obtain ⟨τ, len', tame', fits'⟩ := ih z' more
    rcases shape with rfl | ⟨a, rfl⟩
    · refine ⟨σ ++ τ, ?_, ?_, (M.fits_append alphabet σ τ _).mpr ⟨u, z', fits, fits', rfl⟩⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · intro f hf
        exact (List.mem_append.mp hf).elim (tame f) (tame' f)
    · refine ⟨σ ++ (.inl a :: τ), ?_, ?_, (M.fits_append alphabet σ _ _).mpr
        ⟨u, a :: z', fits, ?_, rfl⟩⟩
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact tame f h
        · rcases List.mem_cons.mp h with e | h
          · cases e
          · exact tame' f h
      · exact (M.fits_append alphabet [.inl a] τ _).mpr
          ⟨[a], z', (M.fits_letters alphabet [a] [a]).mpr rfl, fits', rfl⟩

end Words.Cover
