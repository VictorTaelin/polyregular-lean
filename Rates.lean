-- How fast the thresholds grow
-- ============================
-- One pruning step replaces the common size X of gap and reach by a power
-- of X. The exponents are the degrees of the expressions that bound the
-- window, the gap for looking back, the new reach, and the gap and period
-- for indices modulo q. After j steps the bound on the exponents is X to
-- the power `grade k j`.
import Tally
import Growth

namespace Words.Drop

-- Closed forms of the lifted thresholds
-- -------------------------------------

theorem cap_lift (c C P : Nat) : ∀ j, (lift (Gauge.cap c) j (C, P)).2 = P ∧
    (lift (Gauge.cap c) j (C, P)).1 + (2 + P * (c + 1)) ≤ 2 ^ j * (C + (2 + P * (c + 1)))
  | 0 => ⟨rfl, by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _⟩
  | j+1 => by
    obtain ⟨a, b⟩ := cap_lift c C P j
    constructor
    · show (lift (Gauge.cap c) j (C, P)).2 * 1 = P
      rw [Nat.mul_one, a]
    · show 2 * (lift (Gauge.cap c) j (C, P)).1 + 2 +
        (lift (Gauge.cap c) j (C, P)).2 * (c + 1) + (2 + P * (c + 1)) ≤ _
      rw [a, Nat.pow_succ, Nat.mul_right_comm]
      omega

theorem mod_step (x u v M C : Nat) (m : 1 ≤ M) (uv : u ≤ v)
    (b : x + (2 + u) ≤ M * (C + (2 + u))) :
    2 * x + 2 + u * (0 + 1) + (2 + v) ≤ M * 2 * (C + (2 + v)) := by
  have e : C + (2 + v) = (C + (2 + u)) + (v - u) := by omega
  have h : v - u ≤ M * (v - u) := Nat.le_mul_of_pos_left _ m
  have d : M * 2 * (C + (2 + v)) = 2 * (M * (C + (2 + u))) + 2 * (M * (v - u)) := by
    rw [e, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_add M, Nat.mul_add 2]
  rw [d]
  omega

theorem mod_lift (q : Nat) (qpos : 0 < q) (C P : Nat) : ∀ j,
    (lift (Gauge.mod q qpos) j (C, P)).2 = P * q ^ j ∧
    (lift (Gauge.mod q qpos) j (C, P)).1 + (2 + P * q ^ j) ≤ 2 ^ j * (C + (2 + P * q ^ j))
  | 0 => ⟨(Nat.mul_one P).symm, by
      show C + (2 + P * q ^ 0) ≤ 2 ^ 0 * (C + (2 + P * q ^ 0))
      rw [Nat.pow_zero 2, Nat.one_mul]; exact Nat.le_refl _⟩
  | j+1 => by
    obtain ⟨a, b⟩ := mod_lift q qpos C P j
    constructor
    · show (lift (Gauge.mod q qpos) j (C, P)).2 * q = P * q ^ (j+1)
      rw [a, Nat.pow_succ, Nat.mul_assoc]
    · show 2 * (lift (Gauge.mod q qpos) j (C, P)).1 + 2 +
        (lift (Gauge.mod q qpos) j (C, P)).2 * (0 + 1) + (2 + P * q ^ (j+1)) ≤
          2 ^ (j+1) * (C + (2 + P * q ^ (j+1)))
      rw [a, Nat.pow_succ 2 j]
      exact mod_step _ _ _ _ _ Nat.one_le_two_pow
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right qpos (Nat.le_succ j))) b

theorem recall_le (k J C P : Nat) : (recall k J (C, P)).2 = P ∧
    (recall k J (C, P)).1 ≤
      2 ^ k * (2 ^ k * (C + (2 + P * (J + 1))) + (2 + P * (1 + 1))) := by
  obtain ⟨a, b⟩ := cap_lift J C P k
  obtain ⟨c, d⟩ := cap_lift 1 (lift (Gauge.cap J) k (C, P)).1
    (lift (Gauge.cap J) k (C, P)).2 k
  refine ⟨c.trans a, Nat.le_trans (Nat.le_of_add_right_le d) (Nat.mul_le_mul_left _ ?_)⟩
  rw [a]
  omega

-- The expressions that bound one step
-- -----------------------------------

def win (k : Nat) : Poly :=
  .mul (.atom 2) (.pow (.add (.add (.mul (.atom 6) (.mul (.atom 3) (.mul (.atom 4) (.atom 0))))
    (.mul (.atom 4) (.add (.mul (.atom 6) (.add (.add (.mul (.atom 7) (.mul (.atom 4) (.atom 0)))
      (.atom 0)) (.atom 1))) (.atom 5)))) (.atom 5)) k)

def past (k : Nat) : Poly :=
  .mul (.pow (.atom 4) k) (.add (.mul (.pow (.atom 4) k) (.add (.atom 0) (.add (.atom 4)
    (.mul (.atom 1) (.add (.mul (.atom 5) (.atom 2)) (.atom 3)))))) (.add (.atom 4)
      (.mul (.atom 1) (.add (.atom 3) (.atom 3)))))

def stretch : Poly :=
  .add (.add (.add (.mul (.atom 5) (.mul (.atom 3) (.atom 0))) (.mul (.atom 4) (.atom 2)))
    (.mul (.atom 4) (.atom 1))) (.atom 0)

def turn (k : Nat) : Poly :=
  .mul (.pow (.atom 3) k) (.add (.atom 0) (.add (.atom 3) (.mul (.atom 1) (.pow (.atom 2) k))))

def beat (k : Nat) : Poly := .mul (.atom 1) (.pow (.atom 2) k)

def room (k : Nat) : Poly :=
  .mul (.atom 1) (.pow (.add (.add (.mul (.atom 5) (.mul (.atom 1) (.mul (.atom 2) (.atom 0))))
    (.mul (.atom 2) (.add (.mul (.atom 5) (.atom 3)) (.atom 4)))) (.atom 4)) k)

def last (k : Nat) : Poly :=
  .add (.mul (.pow (.atom 4) k) (.add (.mul (.pow (.atom 4) k) (.add (.atom 0) (.add (.atom 4)
    (.mul (.atom 1) (.add (.add (.atom 2) (.atom 3)) (.atom 3)))))) (.add (.atom 4)
      (.mul (.atom 1) (.add (.atom 3) (.atom 3)))))) (.atom 1)

def next (k X : Nat) : Nat :=
  ((X ^ (win k).deg) ^ (past k).deg) ^ (stretch.deg + (turn k).deg + (beat k).deg)

def fin (k : Nat) : Nat → Nat → Nat
  | 0, X => (X ^ (room k).deg) ^ (last k).deg
  | j+1, X => fin k j (next k X)

def grade (k : Nat) : Nat → Nat
  | 0 => (room k).deg * (last k).deg
  | j+1 => (win k).deg * ((past k).deg *
      ((stretch.deg + (turn k).deg + (beat k).deg) * grade k j))

theorem fin_eq (k : Nat) : ∀ j X, fin k j X = X ^ grade k j
  | 0, X => (Nat.pow_mul X _ _).symm
  | j+1, X => by
    show fin k j (next k X) = _
    rw [fin_eq k j, next, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    rfl

theorem cons_le {X a : Nat} {l : List Nat} (h : a ≤ X) (t : ∀ x ∈ l, x ≤ X) :
    ∀ x ∈ a :: l, x ≤ X :=
  List.forall_mem_cons.mpr ⟨h, t⟩

theorem nil_le {X : Nat} : ∀ x ∈ ([] : List Nat), x ≤ X :=
  fun _ h => nomatch h

theorem self_pow {Z : Nat} (p : Poly) : Z ≤ Z ^ p.deg :=
  Nat.le_self_pow (Nat.ne_of_gt p.deg_pos) Z

-- One step stays below the next size
-- ----------------------------------

theorem rate_win {X P T W k : Nat} (h4 : 4 ≤ X) (hP : P ≤ X) (hT : T ≤ X) (hW : W ≤ X)
    (hk : k ≤ X) :
    T * (2 * (W * (k * X)) + k * (2 * (3 * (k * X) + X + P) + 1) + 1) ^ k ≤
      X ^ (win k).deg :=
  Poly.le X (by omega) [X, P, T, W, k, 1, 2, 3]
    (cons_le (Nat.le_refl X) (cons_le hP (cons_le hT (cons_le hW (cons_le hk
      (cons_le (by omega) (cons_le (by omega) (cons_le (by omega) nil_le)))))))) (win k)

theorem rate_past {X P R k : Nat} (h4 : 4 ≤ X) (hP : P ≤ X) (hR : X ≤ R) :
    (recall k (3 * R) (X, P)).1 ≤ R ^ (past k).deg :=
  Nat.le_trans (recall_le k (3 * R) X P).2
    (Poly.le R (by omega) [X, P, R, 1, 2, 3]
      (cons_le hR (cons_le (by omega) (cons_le (Nat.le_refl R) (cons_le (by omega)
        (cons_le (by omega) (cons_le (by omega) nil_le)))))) (past k))

theorem rate_stretch {X P Cd Z k : Nat} (h4 : 4 ≤ X) (hZ : X ≤ Z) (hP : P ≤ X)
    (hC : Cd ≤ Z) (hk : k ≤ X) : 4 * (k * X) + 2 * Cd + 2 * P + X ≤ Z ^ stretch.deg :=
  Poly.le Z (by omega) [X, P, Cd, k, 2, 4]
    (cons_le hZ (cons_le (by omega) (cons_le hC (cons_le (by omega)
      (cons_le (by omega) (cons_le (by omega) nil_le)))))) stretch

theorem rate_turn {X P q Z k : Nat} (qpos : 0 < q) (h4 : 4 ≤ X) (hZ : X ≤ Z)
    (hP : P ≤ X) (hq : q ≤ X) :
    (lift (Gauge.mod q qpos) k (X, P)).1 ≤ Z ^ (turn k).deg ∧
    (lift (Gauge.mod q qpos) k (X, P)).2 ≤ Z ^ (beat k).deg := by
  obtain ⟨a, b⟩ := mod_lift q qpos X P k
  have env : ∀ x ∈ [X, P, q, 2], x ≤ Z :=
    cons_le hZ (cons_le (by omega) (cons_le (by omega) (cons_le (by omega) nil_le)))
  exact ⟨Nat.le_trans (Nat.le_of_add_right_le b) (Poly.le Z (by omega) _ env (turn k)),
    a ▸ Poly.le Z (by omega) _ env (beat k)⟩

theorem rate_room {X T k : Nat} (h4 : 4 ≤ X) (hT : T ≤ X) (hk : k ≤ X) :
    T * (2 * (T * (k * X)) + k * (2 * 0 + 1) + 1) ^ k ≤ X ^ (room k).deg :=
  Poly.le X (by omega) [X, T, k, 0, 1, 2]
    (cons_le (Nat.le_refl X) (cons_le hT (cons_le hk (cons_le (by omega)
      (cons_le (by omega) (cons_le (by omega) nil_le)))))) (room k)

theorem rate_last {X P Y k : Nat} (h4 : 4 ≤ X) (hY : X ≤ Y) (hP : P ≤ X) :
    (recall k (Y + 1) (X, P)).1 + (recall k (Y + 1) (X, P)).2 ≤ Y ^ (last k).deg := by
  obtain ⟨a, b⟩ := recall_le k (Y + 1) X P
  rw [a]
  exact Nat.le_trans (Nat.add_le_add_right b P)
    (Poly.le Y (by omega) [X, P, Y, 1, 2]
      (cons_le hY (cons_le (by omega) (cons_le (Nat.le_refl Y) (cons_le (by omega)
        (cons_le (by omega) nil_le))))) (last k))

end Words.Drop
