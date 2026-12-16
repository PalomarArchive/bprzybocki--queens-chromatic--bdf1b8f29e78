module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Modular arithmetic helpers

Small facts about `Int.emod` and divisibility used by the constructions.
-/

@[expose] public section

namespace QueensChromatic

/-- `x % m = y` when `0 ≤ y < m` and `m ∣ x - y`. -/
theorem emod_eq_of_dvd {x y m : ℤ} (h0 : 0 ≤ y) (h1 : y < m) (h : m ∣ x - y) : x % m = y := by
  obtain ⟨q, hq⟩ := h
  rw [show x = y + m * q by linarith, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt h0 h1

/-- Two integers in `[0, m)` that are congruent modulo `m` are equal. -/
theorem eq_of_dvd_of_bounds {x y m : ℤ} (hx0 : 0 ≤ x) (hx1 : x < m) (hy0 : 0 ≤ y) (hy1 : y < m)
    (h : m ∣ x - y) : x = y := by
  have := emod_eq_of_dvd hy0 hy1 h
  rw [Int.emod_eq_of_lt hx0 hx1] at this
  exact this

theorem dvd_sub_emod (x m : ℤ) : m ∣ x - x % m :=
  ⟨x / m, by rw [Int.emod_def]; ring⟩

theorem emod_bounds {m : ℤ} (hm : 0 < m) (x : ℤ) : 0 ≤ x % m ∧ x % m < m :=
  ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

/-- `x % m` depends only on the residue of `x`. -/
theorem emod_congr {x y m : ℤ} (h : m ∣ x - y) : x % m = y % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)

/-- Cancel a factor coprime to `m` from a divisibility by `m`. -/
theorem dvd_of_dvd_mul_left_coprime {m a z : ℤ} (ha : IsCoprime m a) (h : m ∣ a * z) : m ∣ z :=
  ha.dvd_of_dvd_mul_left h

/-- A number coprime to `6` is coprime to `2`, `3`, `4` and `6` as integers. -/
theorem isCoprime_of_coprime_six {m : ℕ} (h : Nat.Coprime m 6) {a : ℤ}
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6) : IsCoprime (m : ℤ) a := by
  have h2 : Nat.Coprime m 2 := Nat.Coprime.coprime_dvd_right (by norm_num) h
  have h3 : Nat.Coprime m 3 := Nat.Coprime.coprime_dvd_right (by norm_num) h
  have h4 : Nat.Coprime m 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Coprime.pow_right _ h2
  rcases ha with rfl | rfl | rfl | rfl
  · exact Nat.isCoprime_iff_coprime.2 h2
  · exact Nat.isCoprime_iff_coprime.2 h3
  · exact Nat.isCoprime_iff_coprime.2 h4
  · exact Nat.isCoprime_iff_coprime.2 h

theorem dvd_le_of_lt_two {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h2 : x < 2 * m) : x ≤ m := by
  obtain ⟨q, rfl⟩ := h
  by_contra hq
  have : 2 ≤ q := by
    by_contra h'
    have : q ≤ 1 := by omega
    nlinarith
  nlinarith

/-- `m ∣ x` with `-m < x < 3m` leaves three values. -/
theorem dvd_cases {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h0 : -m < x) (h1 : x < 3 * m) :
    x = 0 ∨ x = m ∨ x = 2 * m := by
  obtain ⟨w, rfl⟩ := h
  have : -1 < w := by
    by_contra hc
    have : m * w ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith
  have : w < 3 := by
    by_contra hc
    have : m * 3 ≤ m * w := mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl
  · left; ring
  · right; left; ring
  · right; right; ring

theorem eq_of_dvd_pos {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h0 : 0 < x) (h1 : x < 2 * m) :
    x = m := by
  rcases dvd_cases hm h (by omega) (by omega) with h | h | h <;> omega

theorem eq_of_dvd_neg {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h0 : -2 * m < x) (h1 : x < 0) :
    x = -m := by
  have := eq_of_dvd_pos hm (dvd_neg.2 h) (by omega) (by omega)
  omega

/-- `m ∣ x` with `-m < x < m` forces `x = 0`. -/
theorem zero_of_dvd {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h0 : -m < x) (h1 : x < m) : x = 0 := by
  rcases dvd_cases hm h h0 (by omega) with h | h | h <;> omega

/-- Characterize `a / b` and `a % b` by `a = r + b q` with `0 ≤ r < b`. -/
theorem divmod_eq {a b q r : ℤ} (hb : 0 < b) (h : a = r + b * q) (h0 : 0 ≤ r) (h1 : r < b) :
    a / b = q ∧ a % b = r :=
  (Int.ediv_emod_unique hb).2 ⟨h.symm, h0, h1⟩

/-- Basic facts about a row `r < 2 m`. -/
theorem row_facts {m r : ℕ} (hr : r < 2 * m) :
    (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + ((r % 2 : ℕ) : ℤ) ∧ 0 ≤ ((r / 2 : ℕ) : ℤ) ∧
      ((r / 2 : ℕ) : ℤ) < m := by
  refine ⟨by omega, by omega, by omega⟩

end QueensChromatic
