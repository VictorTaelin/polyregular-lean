-- A number below 4^e has a small non-divisor
-- ==========================================
-- The numbers e+1, ..., 2e+1 have a common multiple of at least 4^e: for
-- 0 < m, if m, m+1, ..., m+n all divide d then (m+n)! divides
-- d·(m−1)!·n!, by induction on n, and (2e+1)! ≥ 4^e·e!·e!.
namespace Words.Drop

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

-- k+1, ..., k+1+n all divide d: so does (k+1+n)! divide d·k!·n!.
-- With P = d·k!·n!: (k+n+2)! divides (k+n+2)·P by the hypothesis at k and
-- (k+1)·P by the hypothesis at k+1, so it divides their difference (n+1)·P.
private theorem factd : ∀ n k d, (∀ j, j ≤ n → (k + 1 + j) ∣ d) →
    fact (k + 1 + n) ∣ d * fact k * fact n
  | 0, k, d, h => by
    show (k + 1) * fact k ∣ d * fact k * 1
    rw [Nat.mul_one]
    exact Nat.mul_dvd_mul (h 0 (Nat.le_refl 0)) (Nat.dvd_refl _)
  | n + 1, k, d, h => by
    have a : (k + 1 + n + 1) * fact (k + 1 + n) ∣ (k + 1 + (n + 1)) * (d * fact k * fact n) :=
      Nat.mul_dvd_mul_left (k + 1 + n + 1)
        (factd n k d (fun j hj => h j (Nat.le_succ_of_le hj)))
    have b := factd n (k + 1) d (fun j hj =>
      (show k + 1 + (j + 1) = k + 1 + 1 + j by omega) ▸ h (j + 1) (Nat.succ_le_succ hj))
    rw [show k + 1 + 1 + n = k + 1 + n + 1 by omega] at b
    have b' : (k + 1 + n + 1) * fact (k + 1 + n) ∣ (k + 1) * (d * fact k * fact n) :=
      (show d * ((k + 1) * fact k) * fact n = (k + 1) * (d * fact k * fact n) by ac_rfl) ▸ b
    rw [Nat.add_mul (k + 1) (n + 1)] at a
    have c := (Nat.dvd_add_right b').mp a
    exact (show (n + 1) * (d * fact k * fact n) = d * fact k * ((n + 1) * fact n) by ac_rfl) ▸ c

private theorem facte : ∀ n, 4 ^ n * fact n * fact n ≤ fact (2 * n + 1)
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 4 ^ n * (2 * 2) * ((n + 1) * fact n) * ((n + 1) * fact n)
      ≤ (2 * n + 3) * ((2 * n + 2) * fact (2 * n + 1))
    rw [show 4 ^ n * (2 * 2) * ((n + 1) * fact n) * ((n + 1) * fact n)
        = (2 * (n + 1)) * ((2 * (n + 1)) * (4 ^ n * fact n * fact n)) by ac_rfl]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (facte n))

theorem sieve (e d : Nat) (all : ∀ q, e + 1 ≤ q → q ≤ 2 * e + 1 → q ∣ d)
    (lt : d < 4 ^ e) : d = 0 := by
  rcases Nat.eq_zero_or_pos d with h | h
  · exact h
  · have a := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos h (fact_pos e)) (fact_pos e))
      (factd e e d (fun j hj => all (e + 1 + j) (by omega) (by omega)))
    have b := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right lt (fact_pos e)) (fact_pos e)
    have c := facte e
    rw [show e + 1 + e = 2 * e + 1 by omega] at a
    omega

end Words.Drop
