-- Growth of the bound
-- ===================
-- An expression built from numbers below X by sums, products and powers is
-- below a power of X, with an exponent read off the expression. A power of
-- m is below a constant times 2^m. So if 2^(e-1) is below a polynomial in ν
-- and ν is below a polynomial in e, then ν is below an explicit constant.
namespace Words.Drop

inductive Poly where
  | atom : Nat → Poly
  | add : Poly → Poly → Poly
  | mul : Poly → Poly → Poly
  | pow : Poly → Nat → Poly

def Poly.eval (env : List Nat) : Poly → Nat
  | .atom i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .pow a m => a.eval env ^ m

def Poly.deg : Poly → Nat
  | .atom _ => 1
  | .add a b => a.deg + b.deg
  | .mul a b => a.deg + b.deg
  | .pow a m => a.deg * m + 1

theorem Poly.deg_pos : ∀ p : Poly, 1 ≤ p.deg
  | .atom _ => Nat.le_refl 1
  | .add a _ => Nat.le_trans (deg_pos a) (Nat.le_add_right _ _)
  | .mul a _ => Nat.le_trans (deg_pos a) (Nat.le_add_right _ _)
  | .pow _ _ => Nat.le_add_left 1 _

theorem pow_sum {X i j : Nat} (hX : 2 ≤ X) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    X ^ i + X ^ j ≤ X ^ (i + j) := by
  have a : 2 ≤ X ^ i := Nat.le_trans hX (Nat.le_self_pow (by omega) X)
  have b : 2 ≤ X ^ j := Nat.le_trans hX (Nat.le_self_pow (by omega) X)
  have c := Nat.mul_le_mul_right (X ^ j) a
  have d := Nat.mul_le_mul_left (X ^ i) b
  rw [Nat.pow_add]
  omega

theorem Poly.le (X : Nat) (hX : 2 ≤ X) (env : List Nat) (h : ∀ a ∈ env, a ≤ X) :
    ∀ p : Poly, p.eval env ≤ X ^ p.deg
  | .atom i => by
    show env.getD i 0 ≤ X ^ 1
    rw [Nat.pow_one, List.getD_eq_getElem?_getD]
    cases e : env[i]? with
    | none => exact Nat.zero_le X
    | some a => exact h a (List.mem_of_getElem? e)
  | .add a b => Nat.le_trans (Nat.add_le_add (Poly.le X hX env h a) (Poly.le X hX env h b))
    (pow_sum hX a.deg_pos b.deg_pos)
  | .mul a b => by
    show _ ≤ X ^ (a.deg + b.deg)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Poly.le X hX env h a) (Poly.le X hX env h b)
  | .pow a m => by
    show a.eval env ^ m ≤ X ^ (a.deg * m + 1)
    refine Nat.le_trans (Nat.pow_le_pow_left (Poly.le X hX env h a) m) ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 1)

theorem pow_two_le (m d : Nat) (hd : 0 < d) : m ^ d ≤ d ^ d * 2 ^ m := by
  have a := Nat.lt_mul_div_succ m hd
  have b : m / d + 1 ≤ 2 ^ (m / d) := Nat.lt_two_pow_self
  have c := Nat.mul_div_le m d
  calc m ^ d ≤ (d * (m / d + 1)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt a) d
    _ = d ^ d * (m / d + 1) ^ d := Nat.mul_pow _ _ _
    _ ≤ d ^ d * (2 ^ (m / d)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b d)
    _ = d ^ d * 2 ^ (m / d * d) := by rw [← Nat.pow_mul]
    _ ≤ d ^ d * 2 ^ m := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact c))

theorem escape (T k D c e ν : Nat) (h1 : 2 ^ (e - 1) ≤ T * (T * ν + 1) ^ k)
    (h2 : ν ≤ (c + (2 * e + 2)) ^ D) :
    ν ≤ (c + ((T * (T + 1) ^ k) ^ 4 * (4 * (D * k) + 1) ^ (4 * (D * k) + 1) * 2 ^ c + 8))
      ^ D := by
  have zpos : 0 < c + (2 * e + 2) := by omega
  have zD : 1 ≤ (c + (2 * e + 2)) ^ D := Nat.one_le_pow _ _ zpos
  have s1 : T * ν + 1 ≤ (T + 1) * (c + (2 * e + 2)) ^ D := by
    have := Nat.mul_le_mul_left T h2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have s2 : 2 ^ (e - 1) ≤ T * (T + 1) ^ k * ((c + (2 * e + 2)) ^ D) ^ k := by
    refine Nat.le_trans h1 ?_
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left T (Nat.pow_le_pow_left s1 k)
  have s3 : (2 ^ (e - 1)) ^ 4 ≤
      (T * (T + 1) ^ k) ^ 4 * (((c + (2 * e + 2)) ^ D) ^ k) ^ 4 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left s2 4
  have s4 : (((c + (2 * e + 2)) ^ D) ^ k) ^ 4 ≤
      (4 * (D * k) + 1) ^ (4 * (D * k) + 1) * 2 ^ (c + (2 * e + 2)) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have ex : D * (k * 4) ≤ 4 * (D * k) + 1 := by
      rw [← Nat.mul_assoc, Nat.mul_comm (D * k) 4]
      exact Nat.le_add_right _ 1
    exact Nat.le_trans (Nat.pow_le_pow_right zpos ex) (pow_two_le _ _ (Nat.succ_pos _))
  have s5 : 2 ^ (4 * (e - 1)) ≤ (T * (T + 1) ^ k) ^ 4 *
      ((4 * (D * k) + 1) ^ (4 * (D * k) + 1) * 2 ^ (c + (2 * e + 2))) := by
    rw [Nat.mul_comm 4 (e - 1), Nat.pow_mul]
    exact Nat.le_trans s3 (Nat.mul_le_mul_left _ s4)
  refine Nat.le_trans h2 (Nat.pow_le_pow_left (Nat.add_le_add_left ?_ c) D)
  by_cases small : e ≤ 3
  · omega
  · have x : 4 * (e - 1) = (2 * e - 6) + (2 * e + 2) := by omega
    rw [x, Nat.pow_add, Nat.pow_add 2 c, ← Nat.mul_assoc, ← Nat.mul_assoc] at s5
    have s6 := Nat.le_of_mul_le_mul_right s5 (Nat.one_le_two_pow)
    have : 2 * e - 6 < 2 ^ (2 * e - 6) := Nat.lt_two_pow_self
    omega

end Words.Drop
