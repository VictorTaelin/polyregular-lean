-- Sums along one segment that see only the type
-- =============================================
-- A gauge is a way to read a count: modulo q, or capped at c. A list of
-- pairs holds the entries of one segment in two configurations, sentinels
-- included. If f y is read the same whenever y sits alike among the entries
-- at gap C and period P, then the sum of f over the segment is read the same
-- on two lists that are alike at a larger gap and a multiple of the period.
-- The proof cuts the segment at the entries. Between two neighbouring
-- entries the two sides have the same length, or both are long and their
-- lengths differ by a multiple of the period times the step. Places near an
-- entry match one to one; the excess is whole periods far from every entry,
-- which the gauge absorbs.
namespace Words.Drop

structure Gauge where
  rel : Nat → Nat → Prop
  step : Nat
  need : Nat
  pos : 0 < step
  refl : ∀ a, rel a a
  symm : ∀ a b, rel a b → rel b a
  trans : ∀ a b c, rel a b → rel b c → rel a c
  add : ∀ a b c d, rel a b → rel c d → rel (a + c) (b + d)
  absorb : ∀ a s j, rel (need * s + a + step * j * s) (need * s + a)

def spaced (C : Nat) (u v : Int) : Prop :=
  u = v ∨ ((C : Int) < u ∧ (C : Int) < v) ∨ (u < -(C : Int) ∧ v < -(C : Int))

def isum (f : Int → Nat) (a : Int) : Nat → Nat
  | 0 => 0
  | l+1 => isum f a l + f (a + l)

def Gauge.mod (q : Nat) (pos : 0 < q) : Gauge where
  rel a b := a % q = b % q
  step := q
  need := 0
  pos := pos
  refl := fun _ => rfl
  symm := fun _ _ h => h.symm
  trans := fun _ _ _ h k => h.trans k
  add := fun a b c d h k => by
    show (a + c) % q = (b + d) % q
    rw [Nat.add_mod, h, k, ← Nat.add_mod]
  absorb := fun a s j => by
    show (0 * s + a + q * j * s) % q = (0 * s + a) % q
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem capped {a b c : Nat} (h : min a c = min b c) :
    a = b ∨ (c ≤ a ∧ c ≤ b) := by omega

def Gauge.cap (c : Nat) : Gauge where
  rel a b := min a c = min b c
  step := 1
  need := c
  pos := Nat.one_pos
  refl := fun _ => rfl
  symm := fun _ _ h => h.symm
  trans := fun _ _ _ h k => h.trans k
  add := fun a b x y h k => by
    show min (a + x) c = min (b + y) c
    rcases capped h with rfl | ⟨h, h'⟩
    · rcases capped k with rfl | ⟨k, k'⟩
      · rfl
      · rw [Nat.min_eq_right (Nat.le_trans k (Nat.le_add_left _ _)),
          Nat.min_eq_right (Nat.le_trans k' (Nat.le_add_left _ _))]
    · rw [Nat.min_eq_right (Nat.le_trans h (Nat.le_add_right _ _)),
        Nat.min_eq_right (Nat.le_trans h' (Nat.le_add_right _ _))]
  absorb := fun a s j => by
    show min (c * s + a + 1 * j * s) c = min (c * s + a) c
    cases s with
    | zero => rfl
    | succ s =>
      have h := Nat.le_trans (Nat.le_mul_of_pos_right c (Nat.succ_pos s))
        (Nat.le_add_right _ a)
      rw [Nat.min_eq_right (Nat.le_trans h (Nat.le_add_right _ _)), Nat.min_eq_right h]

-- Sums over intervals of integers

private theorem isumadd (f : Int → Nat) (a : Int) (k m : Nat) :
    isum f a (k + m) = isum f a k + isum f (a + k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show isum f a (k + m) + f (a + ((k + m : Nat) : Int)) =
      isum f a k + (isum f (a + k) m + f (a + k + m))
    rw [ih, Int.natCast_add, Int.add_assoc, Nat.add_assoc]

private theorem isumrel (𝔤 : Gauge) (f g : Int → Nat) (a b : Int) (k : Nat)
    (h : ∀ t : Nat, t < k → 𝔤.rel (f (a + t)) (g (b + t))) :
    𝔤.rel (isum f a k) (isum g b k) := by
  induction k with
  | zero => exact 𝔤.refl 0
  | succ k ih =>
    exact 𝔤.add _ _ _ _ (ih fun t ht => h t (Nat.lt_succ_of_lt ht))
      (h k (Nat.lt_succ_self k))

private theorem isumrep (𝔤 : Gauge) (f g : Int → Nat) (a b : Int) (P m : Nat)
    (h : ∀ i t : Nat, i < m → t < P →
      𝔤.rel (f (a + (P * i : Nat) + t)) (g (b + t))) :
    𝔤.rel (isum f a (P * m)) (m * isum g b P) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact 𝔤.refl 0
  | succ m ih =>
    rw [Nat.mul_succ, isumadd, Nat.succ_mul]
    exact 𝔤.add _ _ _ _ (ih fun i t hi => h i t (Nat.lt_succ_of_lt hi))
      (isumrel 𝔤 f g _ b P fun t ht => h m t (Nat.lt_succ_self m) ht)

private theorem off (b : Int) (k t : Nat) : b + k + t = b + (k + t : Nat) := by
  rw [Int.natCast_add, Int.add_assoc]

private theorem soak (𝔤 : Gauge) (a a' x t m r σ j : Nat) (h1 : 𝔤.rel a a')
    (h2 : 𝔤.rel x (𝔤.step * j * σ)) (h3 : 𝔤.rel m (𝔤.need * σ))
    (h4 : 𝔤.rel (m + r) t) : 𝔤.rel (a + (m + r)) (a' + x + t) := by
  have s := 𝔤.add _ _ _ _ (𝔤.refl a) (𝔤.add _ _ _ _ h3 (𝔤.refl r))
  have u := 𝔤.add _ _ _ _ (𝔤.add _ _ _ _ (𝔤.symm _ _ h1) h2)
    (𝔤.trans _ _ _ (𝔤.symm _ _ h4) (𝔤.add _ _ _ _ h3 (𝔤.refl r)))
  have v := 𝔤.absorb (a + r) σ j
  rw [show 𝔤.need * σ + (a + r) + 𝔤.step * j * σ =
    a + 𝔤.step * j * σ + (𝔤.need * σ + r) by omega,
    Nat.add_left_comm (𝔤.need * σ) a r] at v
  exact 𝔤.trans _ _ _ s (𝔤.trans _ _ _ (𝔤.symm _ _ v) (𝔤.symm _ _ u))

-- Gaps that stay alike after a shift

private theorem spsymm {C : Nat} {u v : Int} (h : spaced C u v) : spaced C v u := by
  rcases h with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨k, h⟩)
  · exact Or.inr (Or.inr ⟨k, h⟩)

private theorem spsign {D : Nat} {v v' : Int} (h : spaced D v v') :
    (v = 0 → v' = 0) ∧ (0 < v → 0 < v') := by
  rcases h with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨fun e => h ▸ e, fun e => h ▸ e⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

private theorem spdown (C D : Nat) (le : C ≤ D) (u u' b b' : Int) (s s' : Nat)
    (h : spaced D (u - b) (u' - b')) (hu : u ≤ b)
    (he : s = s' ∨ (C < s ∧ C < s')) :
    spaced C (u - (b + s)) (u' - (b' + s')) := by
  rcases h with h | ⟨h, _⟩ | h
  · rcases he with he | he
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  · omega
  · exact Or.inr (Or.inr (by omega))

private theorem spup (C D : Nat) (le : C ≤ D) (u u' b b' : Int) (d d' s s' : Nat)
    (h : spaced D (u - (b + d)) (u' - (b' + d'))) (hu : b + d ≤ u)
    (he : (s < d ∧ d + s' = d' + s) ∨ (C + s < d ∧ C + s' < d')) :
    spaced C (u - (b + s)) (u' - (b' + s')) := by
  rcases h with h | h | ⟨h, _⟩
  · rcases he with he | he
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inl (by omega))
  · omega

-- A hole: no entry lies strictly between b and a
private def hole (D : Nat) (E : Int → Int → Prop) (b b' a a' : Int) : Prop :=
  ∀ u u', E u u' →
    spaced D (u - b) (u' - b') ∧ spaced D (u - a) (u' - a') ∧ (u ≤ b ∨ a ≤ u)

private theorem holeswap {D : Nat} {E : Int → Int → Prop} {b b' a a' : Int}
    (h : hole D E b b' a a') : hole D (fun u u' => E u' u) b' b a' a := by
  intro u u' hu
  obtain ⟨h1, h2, h3⟩ := h u' u hu
  refine ⟨spsymm h1, spsymm h2, ?_⟩
  rcases h3 with h3 | h3
  · rcases h1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact Or.inl (by omega)
  · rcases h2 with h2 | ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact Or.inr (by omega)

private theorem holediag {D : Nat} {E : Int → Int → Prop} {b b' a a' : Int}
    (h : hole D E b b' a a') :
    hole D (fun u u' => u = u' ∧ ∃ w, E u w) b b a a := by
  rintro u u' ⟨rfl, w, hw⟩
  exact ⟨Or.inl rfl, Or.inl rfl, (h u w hw).2.2⟩

private theorem dvdoff (P x y k m : Int) (h : P ∣ x) (e : y + P * k = x + P * m) :
    P ∣ y := by
  rw [show y = x + P * m - P * k by omega]
  exact Int.dvd_sub (Int.dvd_add h (Int.dvd_mul_right P m))
    (Int.dvd_mul_right P k)

private theorem modeq (P y y' : Int) (h : P ∣ y - y') : y % P = y' % P :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

private theorem jump (M d d' : Nat) (h : d ≤ d') (dv : (M : Int) ∣ d' - d) :
    ∃ j, d' = d + M * j :=
  (Int.natCast_dvd_natCast.mp (Int.natCast_sub h ▸ dv)).imp
    fun _ hj => (Nat.sub_eq_iff_eq_add' h).mp hj

-- f is read alike at places that sit alike among the entries E
private def reads (𝔤 : Gauge) (C P : Nat) (E : Int → Int → Prop) (F F' : Int → Nat)
    (n n' : Int) : Prop :=
  ∀ y y' : Int, -1 ≤ y → y < n → -1 ≤ y' → y' < n' →
    (∀ u u', E u u' → spaced C (u - y) (u' - y')) → (P : Int) ∣ y - y' →
    𝔤.rel (F y) (F' y')

private def pad (f : Int → Nat) (x : Int) : Nat := if x < 0 then 0 else f x

private theorem lift (𝔤 : Gauge) (C : Nat) (f f' : Int → Nat) (y y' : Int)
    (lo : -1 ≤ y) (lo' : -1 ≤ y') (hz : spaced C (-1 - y) (-1 - y'))
    (h : 0 ≤ y → 0 ≤ y' → 𝔤.rel (f y) (f' y')) :
    𝔤.rel (pad f y) (pad f' y') := by
  have e : y < 0 ↔ y' < 0 := by
    rcases hz with hz | ⟨hz, _⟩ | ⟨hz, hz'⟩ <;> omega
  unfold pad
  by_cases hy : y < 0
  · rw [ite_eq_left hy, ite_eq_left (e.mp hy)]; exact 𝔤.refl 0
  · rw [ite_eq_right hy, ite_eq_right (fun k => hy (e.mpr k))]
    exact h (Int.not_lt.mp hy) (Int.not_lt.mp fun k => hy (e.mpr k))

private theorem padsum (f : Int → Nat) (n : Int) (h : -1 ≤ n) :
    isum (pad f) (-1) (n + 1).toNat = isum f 0 n.toNat := by
  have z : ∀ k : Nat, isum (pad f) 0 k = isum f 0 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show isum (pad f) 0 k + pad f (0 + k) = isum f 0 k + f (0 + k)
      rw [ih, pad, ite_eq_right (by omega)]
  by_cases h0 : n < 0
  · rw [show (n + 1).toNat = 0 by omega, show n.toNat = 0 by omega]; rfl
  · rw [show (n + 1).toNat = 1 + n.toNat by omega, isumadd, ← z]
    exact Nat.zero_add _

private theorem padcut (F : Int → Nat) (b : Int) (d : Nat) (lo : -1 ≤ b) :
    isum F (-1) (b + d + 1).toNat = isum F (-1) (b + 1).toNat + isum F b d := by
  rw [show (b + d + 1).toNat = (b + 1).toNat + d by omega, isumadd,
    show (-1 : Int) + ((b + 1).toNat : Int) = b by omega]

-- The sum over one hole: place by place, then with whole periods in excess

private theorem point (𝔤 : Gauge) (C D P : Nat) (le : C ≤ D) (E : Int → Int → Prop)
    (F F' : Int → Nat) (n n' : Int) (cross : reads 𝔤 C P E F F' n n')
    (b b' : Int) (d d' : Nat) (hh : hole D E b b' (b + d) (b' + d'))
    (lo : -1 ≤ b) (lo' : -1 ≤ b') (hi : b + d ≤ n) (hi' : b' + d' ≤ n')
    (res : (P : Int) ∣ b - b') (s s' k m : Nat)
    (h1 : s = s' ∨ (C < s ∧ C < s'))
    (h2 : (s < d ∧ d + s' = d' + s) ∨ (C + s < d ∧ C + s' < d'))
    (e : s + P * k = s' + P * m) : 𝔤.rel (F (b + s)) (F' (b' + s')) :=
  cross _ _ (by omega) (by omega) (by omega) (by omega)
    (fun u u' hu => (hh u u' hu).2.2.elim
      (fun hg => spdown C D le u u' b b' s s' (hh u u' hu).1 hg h1)
      (fun hg => spup C D le u u' b b' d d' s s' (hh u u' hu).2.1 hg h2))
    (dvdoff P _ _ k m res (by omega))

private theorem far (C x : Nat) : C < C + 1 + x :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self C) (Nat.le_add_right _ x)

private theorem gaplt (𝔤 : Gauge) (C P : Nat) (E : Int → Int → Prop)
    (F F' : Int → Nat) (n n' : Int) (cross : reads 𝔤 C P E F F' n n')
    (self : reads 𝔤 C P (fun u u' => u = u' ∧ ∃ w, E u w) F F n n)
    (b b' : Int) (d d' j : Nat)
    (hh : hole (2 * C + 2 + P * (𝔤.need + 1)) E b b' (b + d) (b' + d'))
    (lo : -1 ≤ b) (lo' : -1 ≤ b') (hi : b + d ≤ n) (hi' : b' + d' ≤ n')
    (res : (P : Int) ∣ b - b') (big : 2 * C + 2 + P * (𝔤.need + 1) < d)
    (dd : d' = d + P * 𝔤.step * j) :
    𝔤.rel (isum F b d) (isum F' b' d') := by
  have le : C ≤ 2 * C + 2 + P * (𝔤.need + 1) := by omega
  have m1 : P * (𝔤.need + 1) = P * 𝔤.need + P := Nat.mul_succ _ _
  obtain ⟨r, hr, rfl⟩ : ∃ r, C + P ≤ r ∧ d = C + 1 + (P * 𝔤.need + r) :=
    ⟨d - (C + 1) - P * 𝔤.need, by omega, by omega⟩
  have dd' : d' = C + 1 + P * (𝔤.step * j) + (P * 𝔤.need + r) := by
    rw [dd, Nat.mul_assoc]; omega
  subst dd'
  have pt := point 𝔤 C _ P le E F F' n n' cross b b' _ _ hh lo lo' hi hi' res
  rw [isumadd F b (C + 1), isumadd F _ (P * 𝔤.need),
    isumadd F' b' (C + 1 + P * (𝔤.step * j)), isumadd F' b' (C + 1)]
  refine soak 𝔤 _ _ _ _ _ _ (isum F (b + (C + 1 : Nat)) P) j ?_ ?_ ?_ ?_
  · exact isumrel 𝔤 F F' b b' (C + 1) fun t ht =>
      pt t t 0 0 (Or.inl rfl) (Or.inr (by omega)) rfl
  · refine isumrep 𝔤 F' F _ _ P _ fun i t li ht => ?_
    have li : P * i + P ≤ P * (𝔤.step * j) := Nat.mul_le_mul_left P li
    rw [off, off, off]
    exact 𝔤.symm _ _ (pt (C + 1 + t) (C + 1 + (P * i + t)) i 0
      (Or.inr ⟨far C _, far C _⟩) (Or.inr (by omega)) (by omega))
  · refine isumrep 𝔤 F F _ _ P _ fun i t li ht => ?_
    have li : P * i + P ≤ P * 𝔤.need := Nat.mul_le_mul_left P li
    rw [off, off, off]
    exact point 𝔤 C _ P le _ F F n n self b b _ _ (holediag hh) lo lo hi hi
      ⟨0, Int.sub_self b⟩ (C + 1 + (P * i + t)) (C + 1 + t) 0 i
      (Or.inr ⟨far C _, far C _⟩) (Or.inr (by omega)) (by omega)
  · rw [← isumadd]
    refine isumrel 𝔤 F F' _ _ _ fun t ht => ?_
    rw [off, off]
    exact pt (C + 1 + t) (C + 1 + P * (𝔤.step * j) + t) (𝔤.step * j) 0
      (Or.inr ⟨far C _, Nat.lt_of_lt_of_le (far C _) (Nat.le_add_right _ t)⟩)
      (Or.inl ⟨Nat.add_lt_add_left ht _, by omega⟩) (Nat.add_right_comm _ _ _)

private theorem gapsum (𝔤 : Gauge) (C P : Nat) (E : Int → Int → Prop)
    (F F' : Int → Nat) (n n' : Int) (cross : reads 𝔤 C P E F F' n n')
    (self : reads 𝔤 C P (fun u u' => u = u' ∧ ∃ w, E u w) F F n n)
    (self' : reads 𝔤 C P (fun u u' => u = u' ∧ ∃ w, E w u) F' F' n' n')
    (b b' : Int) (d d' : Nat)
    (hh : hole (2 * C + 2 + P * (𝔤.need + 1)) E b b' (b + d) (b' + d'))
    (lo : -1 ≤ b) (lo' : -1 ≤ b') (hi : b + d ≤ n) (hi' : b' + d' ≤ n')
    (sp : spaced (2 * C + 2 + P * (𝔤.need + 1)) (d : Int) (d' : Int))
    (res : ((P * 𝔤.step : Nat) : Int) ∣ b - b')
    (dv : ((P * 𝔤.step : Nat) : Int) ∣ (d : Int) - d') :
    𝔤.rel (isum F b d) (isum F' b' d') := by
  have resP : (P : Int) ∣ b - b' :=
    Int.dvd_trans (Int.natCast_mul P 𝔤.step ▸ Int.dvd_mul_right _ _) res
  rcases sp with sp | ⟨sp, sp'⟩ | ⟨sp, _⟩
  · obtain rfl := Int.natCast_inj.mp sp
    exact isumrel 𝔤 F F' b b' d fun t ht =>
      point 𝔤 C _ P (by omega) E F F' n n' cross b b' d d hh lo lo' hi hi' resP
        t t 0 0 (Or.inl rfl) (Or.inl ⟨ht, rfl⟩) rfl
  · rcases Nat.le_total d d' with h | h
    · obtain ⟨j, hj⟩ := jump _ d d' h (Int.neg_sub (d : Int) d' ▸ Int.dvd_neg.mpr dv)
      exact gaplt 𝔤 C P E F F' n n' cross self b b' d d' j hh lo lo' hi hi' resP
        (Int.ofNat_lt.mp sp) hj
    · obtain ⟨j, hj⟩ := jump _ d' d h dv
      exact 𝔤.symm _ _ (gaplt 𝔤 C P _ F' F n' n
        (fun y y' l1 h1 l2 h2 hs dv => 𝔤.symm _ _ (cross y' y l2 h2 l1 h1
          (fun u u' hu => spsymm (hs u' u hu))
          (Int.neg_sub y y' ▸ Int.dvd_neg.mpr dv)))
        self' b' b d' d j (holeswap hh) lo' lo hi' hi
        (Int.neg_sub b b' ▸ Int.dvd_neg.mpr resP) (Int.ofNat_lt.mp sp') hj)
  · omega

-- Among q₀ and the entries of l, the largest one below a
private theorem below (a : Int) (l : List (Int × Int)) (q₀ : Int × Int) (h : q₀.1 < a) :
    ∃ q, (q = q₀ ∨ q ∈ l) ∧ q.1 < a ∧ q₀.1 ≤ q.1 ∧
      ∀ p ∈ l, p.1 ≤ q.1 ∨ a ≤ p.1 := by
  induction l generalizing q₀ with
  | nil => exact ⟨q₀, Or.inl rfl, h, Int.le_refl _, fun _ hp => nomatch hp⟩
  | cons x t ih =>
    by_cases hx : q₀.1 < x.1 ∧ x.1 < a
    · obtain ⟨q, hq, qa, le, hm⟩ := ih x hx.2
      exact ⟨q, Or.inr (hq.elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)),
        qa, Int.le_trans (Int.le_of_lt hx.1) le, fun p hp =>
          (List.mem_cons.mp hp).elim (fun e => Or.inl (e ▸ le)) (hm p)⟩
    · obtain ⟨q, hq, qa, le, hm⟩ := ih q₀ h
      exact ⟨q, hq.imp id (List.mem_cons_of_mem _), qa, le, fun p hp =>
        (List.mem_cons.mp hp).elim (fun e => by subst e; omega) (hm p)⟩

theorem sum_typed (𝔤 : Gauge) (C P : Nat) (l : List (Int × Int))
    (n n' : Int) (f f' : Int → Nat)
    (zero : ((-1 : Int), (-1 : Int)) ∈ l) (one : (n, n') ∈ l)
    (inside : ∀ p ∈ l, -1 ≤ p.1 ∧ p.1 ≤ n ∧ -1 ≤ p.2 ∧ p.2 ≤ n')
    (near : ∀ p ∈ l, ∀ q ∈ l,
      spaced (2 * C + 2 + P * (𝔤.need + 1)) (p.1 - q.1) (p.2 - q.2))
    (residue : ∀ p ∈ l,
      p.1 % ((P * 𝔤.step : Nat) : Int) = p.2 % ((P * 𝔤.step : Nat) : Int))
    (cross : ∀ y y' : Int, 0 ≤ y → y < n → 0 ≤ y' → y' < n' →
      (∀ p ∈ l, spaced C (p.1 - y) (p.2 - y')) →
      y % (P : Int) = y' % (P : Int) → 𝔤.rel (f y) (f' y'))
    (self : ∀ y y' : Int, 0 ≤ y → y < n → 0 ≤ y' → y' < n →
      (∀ p ∈ l, spaced C (p.1 - y) (p.1 - y')) →
      y % (P : Int) = y' % (P : Int) → 𝔤.rel (f y) (f y'))
    (self' : ∀ y y' : Int, 0 ≤ y → y < n' → 0 ≤ y' → y' < n' →
      (∀ p ∈ l, spaced C (p.2 - y) (p.2 - y')) →
      y % (P : Int) = y' % (P : Int) → 𝔤.rel (f' y) (f' y')) :
    𝔤.rel (isum f 0 n.toNat) (isum f' 0 n'.toNat) := by
  have ins : ∀ u u', (u, u') ∈ l → -1 ≤ u ∧ u ≤ n ∧ -1 ≤ u' ∧ u' ≤ n' :=
    fun u u' h => inside (u, u') h
  have nr : ∀ u u' v v', (u, u') ∈ l → (v, v') ∈ l →
      spaced (2 * C + 2 + P * (𝔤.need + 1)) (u - v) (u' - v') :=
    fun u u' v v' h k => near (u, u') h (v, v') k
  have rs : ∀ u u', (u, u') ∈ l → ((P * 𝔤.step : Nat) : Int) ∣ u - u' :=
    fun u u' h => Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (residue (u, u') h))
  have cr : reads 𝔤 C P (fun u u' => (u, u') ∈ l) (pad f) (pad f') n n' :=
    fun y y' lo hi lo' hi' hs dv => lift 𝔤 C f f' y y' lo lo' (hs _ _ zero)
      fun p p' => cross y y' p hi p' hi' (fun q hq => hs q.1 q.2 hq)
        (modeq _ _ _ dv)
  have sf : reads 𝔤 C P (fun u u' => u = u' ∧ ∃ w, (u, w) ∈ l) (pad f) (pad f)
      n n := fun y y' lo hi lo' hi' hs dv =>
    lift 𝔤 C f f y y' lo lo' (hs _ _ ⟨rfl, _, zero⟩)
      fun p p' => self y y' p hi p' hi' (fun q hq => hs _ _ ⟨rfl, q.2, hq⟩)
        (modeq _ _ _ dv)
  have sf' : reads 𝔤 C P (fun u u' => u = u' ∧ ∃ w, (w, u) ∈ l) (pad f')
      (pad f') n' n' := fun y y' lo hi lo' hi' hs dv =>
    lift 𝔤 C f' f' y y' lo lo' (hs _ _ ⟨rfl, _, zero⟩)
      fun p p' => self' y y' p hi p' hi' (fun q hq => hs _ _ ⟨rfl, q.1, hq⟩)
        (modeq _ _ _ dv)
  have key : ∀ k : Nat, ∀ a a' : Int, (a, a') ∈ l → a + 1 ≤ k →
      𝔤.rel (isum (pad f) (-1) (a + 1).toNat)
        (isum (pad f') (-1) (a' + 1).toNat) := by
    have start : ∀ a a' : Int, (a, a') ∈ l → ¬-1 < a →
        𝔤.rel (isum (pad f) (-1) (a + 1).toNat)
          (isum (pad f') (-1) (a' + 1).toNat) := by
      intro a a' ha a0
      obtain rfl := Int.le_antisymm (Int.not_lt.mp a0) (ins a a' ha).1
      obtain rfl := Int.eq_of_sub_eq_zero ((spsign (nr _ a' _ _ ha zero)).1 rfl)
      exact 𝔤.refl 0
    intro k
    induction k with
    | zero => exact fun a a' ha hk => start a a' ha (by omega)
    | succ k ih =>
      intro a a' ha hk
      by_cases a0 : -1 < a
      · obtain ⟨⟨b, b'⟩, hq, qa, _, hm⟩ := below a l (-1, -1) a0
        have hq := hq.elim (· ▸ zero) id
        have qa : b < a := qa
        have h1 := ins a a' ha
        have h2 := ins b b' hq
        have sp := nr a a' b b' ha hq
        have dv := Int.dvd_sub (rs a a' ha) (rs b b' hq)
        obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
          (Int.sub_nonneg_of_le (Int.le_of_lt qa))
        obtain ⟨d', hd'⟩ := Int.eq_ofNat_of_zero_le
          (Int.le_of_lt ((spsign sp).2 (Int.sub_pos_of_lt qa)))
        rw [hd, hd'] at sp
        rw [show a - a' - (b - b') = d - d' by omega] at dv
        obtain rfl := Int.sub_eq_iff_eq_add'.mp hd
        obtain rfl := Int.sub_eq_iff_eq_add'.mp hd'
        rw [padcut _ b d h2.1, padcut _ b' d' h2.2.2.1]
        exact 𝔤.add _ _ _ _ (ih b b' hq (by omega)) (gapsum 𝔤 C P _ (pad f)
          (pad f') n n' cr sf sf' b b' d d' (fun u u' hu =>
            ⟨nr u u' b b' hu hq, nr u u' _ _ hu ha, hm (u, u') hu⟩)
          h2.1 h2.2.2.1 h1.2.1 h1.2.2.2 sp (rs b b' hq) dv)
      · exact start a a' ha a0
  have h := key (n + 1).toNat n n' one (by omega)
  have h1 := ins n n' one
  rwa [padsum f n h1.1, padsum f' n' h1.2.2.1] at h

end Words.Drop
