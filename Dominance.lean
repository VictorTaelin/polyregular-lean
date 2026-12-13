-- Products of one-parameter groups are dense
-- ==========================================
-- Take matrices k of the group at an idempotent p and the products of
-- their powers, in a fixed order, at positive integer exponents. If the
-- logarithms of those products stay in the span of the logarithms of the
-- k, then every group element whose logarithm is in that span lies in the
-- closure of the products: a polynomial function vanishing on them
-- vanishes, degree by degree from the lowest, on the image of the span.
import Powers
import Chart
import Linear
import Forms

namespace Words.Cover

section
variable {ι : Type} {x : Mat ι} {s : Mat ι → Prop} {cs : List (Mat ι → Rat)}

-- A linear form that kills a set kills its combinations.
theorem Lin.kill [Enum ι] (h : Lin s x) (c : ι × ι → Rat)
    (zero : ∀ y, s y → sum pairs (fun q => c q * y q.1 q.2) = 0) :
    sum pairs (fun q => c q * x q.1 q.2) = 0 := by
  obtain ⟨l, mem, eq⟩ := h
  have e : ∀ q ∈ pairs, c q * x q.1 q.2 =
      sum l (fun a => a.1 * (c q * a.2 q.1 q.2)) := by
    intro q _
    rw [eq, ← sum_mul]
    exact sum_congr (fun a _ => by grind)
  rw [sum_congr e, sum_swap]
  exact sum_none (fun a ha => by rw [sum_mul, zero a.2 (mem a ha), Rat.mul_zero])

theorem Lin.smul (h : Lin s x) (c : Rat) : Lin s (c • x) := by
  obtain ⟨l, mem, eq⟩ := h
  refine ⟨l.map (fun a => (c * a.1, a.2)), ?_, fun i j => ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact mem a ha
  · rw [sum_map, smul_apply, eq, ← sum_mul]
    exact sum_congr (fun a _ => (Rat.mul_assoc _ _ _).symm)

theorem blend_none (h : ∀ c ∈ cs, c x = 0) (t : Rat) :
    blend cs t x = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [blend, h c List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem c hb)), Rat.mul_zero, Rat.add_zero]

theorem blend_curve (pol : ∀ c ∈ cs, Pol c) {γ : Rat → Mat ι} (h : Curve γ) :
    UniPoly (fun t => blend cs t (γ t)) := by
  induction cs with
  | nil => exact UniPoly.const 0
  | cons c cs ih =>
    exact ((pol c List.mem_cons_self).curve h).add
      (UniPoly.id.mul (ih (fun b hb => pol b (List.mem_cons_of_mem c hb))))

-- If through every point of a set passes a curve that stays in the set
-- away from 0, and the blend vanishes along it there, then every
-- coefficient of the blend vanishes on the set, the lowest first.
theorem blend_low (L : Mat ι → Prop) (cs : List (Mat ι → Rat))
    (pol : ∀ c ∈ cs, Pol c)
    (through : ∀ x, L x → ∃ γ : Rat → Mat ι, Curve γ ∧ γ 0 = x ∧
      ∀ t, t ≠ 0 → L (γ t) ∧ blend cs t (γ t) = 0) :
    ∀ c ∈ cs, ∀ x, L x → c x = 0 := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    have low : ∀ x, L x → c x = 0 := by
      intro x lx
      obtain ⟨γ, cγ, rfl, on⟩ := through x lx
      have z : c (γ 0) + 0 * blend cs 0 (γ 0) = 0 :=
        (blend_curve pol cγ).roots (fun n pos => (on n (fun e =>
          Nat.ne_of_gt pos (Rat.natCast_inj.mp e))).2) 0
      rwa [Rat.zero_mul, Rat.add_zero] at z
    intro b hb
    rcases List.mem_cons.mp hb with e | h
    · rw [e]; exact low
    · refine ih (fun a ha => pol a (List.mem_cons_of_mem c ha)) (fun x lx => ?_) b h
      obtain ⟨γ, cγ, e, on⟩ := through x lx
      refine ⟨γ, cγ, e, fun t ne => ⟨(on t ne).1, ?_⟩⟩
      have z := (on t ne).2
      rw [blend, low _ (on t ne).1, Rat.zero_add] at z
      exact (Rat.mul_eq_zero.mp z).resolve_left ne

end

variable {ι : Type} [DecidableEq ι] [Enum ι] [Graded ι]

def chain (p : Mat ι) : List (Mat ι) → (Nat → Rat) → Mat ι
  | [], _ => p
  | k::ks, n => pw p k (n 0) * chain p ks (fun i => n (i+1))

-- The combination of the logarithms with coefficients n: the direction
-- in which the chain at the exponents n * t leaves p.
def lead (p : Mat ι) : List (Mat ι) → (Nat → Rat) → Mat ι
  | [], _ => 0
  | k::ks, n => lead p ks (fun i => n (i+1)) + n 0 • log p k

-- A sequence from its head and its tail.
def push {α : Type} (a : α) (n : Nat → α) : Nat → α
  | 0 => a
  | i+1 => n i

variable {p x y : Mat ι} {ks : List (Mat ι)}

-- The chain at any rational exponents is in the closure of the chains at
-- positive integer exponents.
theorem chain_cl (p : Mat ι) (ks : List (Mat ι)) (n : Nat → Rat) :
    Cl (fun z => ∃ m : Nat → Nat, z = chain p ks (fun i => (m i : Rat) + 1))
      (chain p ks n) := by
  induction ks generalizing n with
  | nil => exact Cl.base ⟨fun _ => 0, rfl⟩
  | cons k ks ih =>
    have head : Cl (fun z => ∃ m : Nat, z = pw p k ((m : Rat) + 1)) (pw p k (n 0)) :=
      Cl.curve (pw_curve p k) (fun m pos => match m, pos with
        | m+1, _ => Cl.base ⟨m, congrArg (pw p k) (Rat.natCast_add m 1)⟩) (n 0)
    refine Cl.mono ?_ (head.mul (ih (fun i => n (i+1))))
    rintro z ⟨a, b, ⟨m, rfl⟩, ⟨ms, rfl⟩, rfl⟩
    exact ⟨push m ms, rfl⟩

theorem log_map (p : Mat ι) : Map (fun y => log p y) := by
  have all (n : Nat) : Map (fun y : Mat ι => ser (rate 0) (y - p) n) := by
    induction n with
    | zero => exact Map.const 0
    | succ n ih => exact ih.add (Map.smul _ ((Map.id.sub (Map.const p)).pow n))
  exact all _

-- The logarithm of the chain stays in the span at any rational exponents.
theorem chain_lin
    (stay : ∀ m : Nat → Nat, Lin (fun l => ∃ k ∈ ks, l = log p k)
      (log p (chain p ks (fun i => (m i : Rat) + 1)))) (n : Nat → Rat) :
    Lin (fun l => ∃ k ∈ ks, l = log p k) (log p (chain p ks n)) := by
  have span := dual pairs pairs_nodup
    (fun v => ∃ k ∈ ks, v = fun q => log p k q.1 q.2)
    (fun q => log p (chain p ks n) q.1 q.2) ?_
  · obtain ⟨l, mem, eq⟩ := span
    refine ⟨l.map (fun a => (a.1, fun i j => a.2 (i, j))), ?_, fun i j => ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, hk, e⟩ := mem a ha
      exact ⟨k, hk, by rw [e]⟩
    · rw [sum_map]
      exact eq (i, j) (pairs_mem _)
  · intro c zero
    exact chain_cl p ks n (fun z => sum pairs (fun q => c q * log p z q.1 q.2))
      (Pol.sum pairs _ (fun q _ => (Pol.const (c q)).mul (log_map p q.1 q.2)))
      (fun z ⟨m, e⟩ => by
        rw [e]
        exact (stay m).kill c (fun y ⟨k, hk, e⟩ => zero _ ⟨k, hk, by rw [e]⟩))

theorem Unip.prod (idem : p * p = p) (h : Unip p x) (k : Unip p y) :
    Unip p (x * y) := by
  refine ⟨by rw [← mul_assoc, h.1], by rw [mul_assoc, k.2.1], ?_⟩
  have e : x * y - p = (x - p) * (y - p) + (x - p) + (y - p) := by
    have a : (x - p) * (y - p) = x * y - x * p - p * y + p * p := by grind
    rw [a, h.2.1, k.1, idem]; grind
  rw [e]
  exact (((h.2.2.mul k.2.2).weak (Nat.le_add_left 1 1)).add h.2.2).add k.2.2

theorem chain_unip (idem : p * p = p) (unip : ∀ k ∈ ks, Unip p k)
    (n : Nat → Rat) : Unip p (chain p ks n) := by
  induction ks generalizing n with
  | nil => exact ⟨idem, idem, fun i j ne => absurd Rat.sub_self ne⟩
  | cons k ks ih =>
    exact (pw_unip idem (unip k List.mem_cons_self) _).prod idem
      (ih (fun j hj => unip j (List.mem_cons_of_mem k hj)) _)

-- The chain at the exponents n * t is p + t • μ t for a curve μ through
-- lead p ks n.
theorem chain_curve (idem : p * p = p) (unip : ∀ k ∈ ks, Unip p k)
    (n : Nat → Rat) :
    ∃ μ : Rat → Mat ι, Curve μ ∧ μ 0 = lead p ks n ∧ (∀ t, p * μ t = μ t) ∧
      (∀ t, Up 1 (μ t)) ∧ ∀ t, chain p ks (fun i => n i * t) = p + t • μ t := by
  induction ks generalizing n with
  | nil =>
    exact ⟨fun _ => 0, Curve.const 0, rfl, fun _ => Lean.Grind.Semiring.mul_zero p,
      fun _ => Up.zero, fun t => by
        show p = p + t • (0 : Mat ι)
        rw [smul_zero, Lean.Grind.Semiring.add_zero]⟩
  | cons k ks ih =>
    have u := unip k List.mem_cons_self
    obtain ⟨μ, cμ, μ0, left, up, eq⟩ :=
      ih (fun j hj => unip j (List.mem_cons_of_mem k hj)) (fun i => n (i+1))
    have cs := (slope_curve p k).scale (n 0)
    refine ⟨fun t => μ t + (n 0 • slope p k (n 0 * t) +
        (n 0 * t) • (slope p k (n 0 * t) * μ t)),
      cμ.add ((Curve.smul (UniPoly.const (n 0)) cs).add
        (Curve.smul ((UniPoly.const (n 0)).mul UniPoly.id) (cs.mul cμ))),
      ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · show μ 0 + (n 0 • slope p k (n 0 * 0) +
        (n 0 * 0) • (slope p k (n 0 * 0) * μ 0)) = lead p ks _ + n 0 • log p k
      rw [Rat.mul_zero, zero_smul, μ0, Lean.Grind.Semiring.add_zero]
      rfl
    · rw [mul_add, mul_add, mul_smul, mul_smul, ← mul_assoc, slope_left idem u, left]
    · exact (up t).add ((slope_up u _).smul.add
        (((slope_up u _).mul (up t)).weak (Nat.le_add_left 1 1)).smul)
    · show pw p k (n 0 * t) * chain p ks (fun i => n (i+1) * t) = _
      rw [eq, pw_slope idem u, add_mul, mul_add, mul_add, idem, mul_smul, mul_smul,
        left, smul_mul, smul_mul, slope_right idem u, smul_add, smul_add, smul_smul,
        smul_smul, Rat.mul_comm t (n 0), Lean.Grind.Semiring.add_assoc]

theorem lead_zero (p : Mat ι) (ks : List (Mat ι)) : lead p ks (fun _ => 0) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    show lead p ks (fun _ => 0) + (0 : Rat) • log p k = 0
    rw [ih, zero_smul, Lean.Grind.Semiring.add_zero]

-- Adding a multiple of the logarithm of a member adds to its coefficient.
theorem lead_add {k : Mat ι} (mem : k ∈ ks) (a : Rat) (n : Nat → Rat) :
    ∃ m, lead p ks m = lead p ks n + a • log p k := by
  induction ks generalizing n with
  | nil => cases mem
  | cons j ks ih =>
    rcases List.mem_cons.mp mem with e | h
    · refine ⟨push (n 0 + a) (fun i => n (i+1)), ?_⟩
      show lead p ks (fun i => n (i+1)) + (n 0 + a) • log p j = _
      rw [add_smul, ← Lean.Grind.Semiring.add_assoc, e]
      rfl
    · obtain ⟨m, hm⟩ := ih h (fun i => n (i+1))
      refine ⟨push (n 0) m, ?_⟩
      show lead p ks m + n 0 • log p j =
        lead p ks (fun i => n (i+1)) + n 0 • log p j + a • log p k
      rw [hm]; grind

theorem lin_lead (h : Lin (fun l => ∃ k ∈ ks, l = log p k) x) :
    ∃ n, x = lead p ks n := by
  obtain ⟨l, mem, eq⟩ := h
  induction l generalizing x with
  | nil =>
    exact ⟨fun _ => 0, (funext fun i => funext fun j =>
      (eq i j).trans (zero_apply i j).symm).trans (lead_zero p ks).symm⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih (x := fun i j => sum l (fun b => b.1 * b.2 i j))
      (fun b hb => mem b (List.mem_cons_of_mem a hb)) (fun _ _ => rfl)
    obtain ⟨k, hk, e⟩ := mem a List.mem_cons_self
    obtain ⟨m, hm⟩ := lead_add (p := p) hk a.1 n
    exact ⟨m, by rw [hm, ← hn, ← e]; funext i j; exact (eq i j).trans (Rat.add_comm _ _)⟩

theorem dominate (p : Mat ι) (idem : p * p = p) (ks : List (Mat ι))
    (unip : ∀ k ∈ ks, Unip p k)
    (stay : ∀ m : Nat → Nat, Lin (fun l => ∃ k ∈ ks, l = log p k)
      (log p (chain p ks (fun i => (m i : Rat) + 1))))
    (y : Mat ι) (uy : Unip p y)
    (ly : Lin (fun l => ∃ k ∈ ks, l = log p k) (log p y)) :
    Cl (fun z => ∃ m : Nat → Nat, z = chain p ks (fun i => (m i : Rat) + 1)) y := by
  intro f pol zero
  obtain ⟨cs, cpol, ceq⟩ := (pol.comp (exp_map (rate 0) p)).graded
  have van := blend_low (Lin (fun l => ∃ k ∈ ks, l = log p k)) cs cpol ?_
  · have e := ceq 1 (log p y)
    rw [one_smul, show exp (rate 0) p (log p y) = y from exp_series rfl rfl uy] at e
    rw [e]
    exact blend_none (fun c hc => van c hc _ ly) 1
  · intro x lx
    obtain ⟨n, rfl⟩ := lin_lead lx
    obtain ⟨μ, cμ, μ0, -, up, eq⟩ := chain_curve idem unip n
    obtain ⟨ρ, cρ, ser⟩ := series_curve (c := rate 0) (p := p) rfl rfl cμ up
    refine ⟨fun t => μ t + t • ρ t, cμ.add (Curve.smul UniPoly.id cρ), ?_,
      fun t ne => ?_⟩
    · show μ 0 + (0 : Rat) • ρ 0 = _
      rw [zero_smul, μ0, Lean.Grind.Semiring.add_zero]
    · have lg : log p (chain p ks (fun i => n i * t)) = t • (μ t + t • ρ t) := by
        rw [eq]; exact ser t
      refine ⟨?_, ?_⟩
      · have l := (chain_lin stay (fun i => n i * t)).smul t⁻¹
        rw [lg, smul_smul, Rat.inv_mul_cancel _ ne, one_smul] at l
        exact l
      · rw [← ceq, ← lg]
        show f (exp (rate 0) p (series (rate 0) p (chain p ks fun i => n i * t))) = 0
        rw [exp_series rfl rfl (chain_unip idem unip _)]
        exact chain_cl p ks _ f pol zero

end Words.Cover
