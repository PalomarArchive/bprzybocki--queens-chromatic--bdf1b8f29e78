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

/-!
# Reduction to representative orders

For `n ≥ 11` with `gcd(n, 6) > 1`, write `n = d k` with `d = 2^a 3^b` and `k` coprime to six.
If `d ≥ 11`, use `d`. Otherwise `d ∈ {2, 3, 4, 6, 8, 9}`. If a prime `p ∣ k` has `d p ≥ 11`,
use `d p`. The remaining case has `d = 2` and `k` a power of five, so `k ≥ 25` and we use `50`.
In each case the chosen order `s` divides `n` with `n / s` coprime to six.
-/

@[expose] public section

namespace QueensChromatic

/-- The representative orders: `2^a 3^b ≥ 11`, `d p ≥ 11` with `d ∈ {2, 3, 4, 6, 8, 9}` and
`p ≥ 5` prime, and `50`. -/
def IsRep (s : ℕ) : Prop :=
  (11 ≤ s ∧ ∃ a b : ℕ, s = 2 ^ a * 3 ^ b) ∨
  (11 ≤ s ∧ ∃ d p : ℕ, d ∈ ({2, 3, 4, 6, 8, 9} : Finset ℕ) ∧ p.Prime ∧ 5 ≤ p ∧ s = d * p) ∨
  s = 50

theorem coprime_six_iff {k : ℕ} : Nat.Coprime k 6 ↔ ¬2 ∣ k ∧ ¬3 ∣ k := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right,
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd Nat.prime_two),
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd Nat.prime_three)]

theorem coprime_six_of_dvd {k k' : ℕ} (h : k' ∣ k) (hk : Nat.Coprime k 6) :
    Nat.Coprime k' 6 :=
  Nat.Coprime.coprime_dvd_left h hk

/-- A prime factor of a number coprime to six is at least five. -/
theorem five_le_of_prime_dvd {k p : ℕ} (hk : Nat.Coprime k 6) (hp : p.Prime) (hpk : p ∣ k) :
    5 ≤ p := by
  obtain ⟨h2, h3⟩ := coprime_six_iff.1 hk
  have hp2 := hp.two_le
  by_contra h
  interval_cases p
  · exact h2 hpk
  · exact h3 hpk
  · exact absurd hp (by decide)

theorem small_smooth {a b : ℕ} (h : 2 ^ a * 3 ^ b < 11) (h1 : 2 ^ a * 3 ^ b ≠ 1) :
    2 ^ a * 3 ^ b ∈ ({2, 3, 4, 6, 8, 9} : Finset ℕ) := by
  have ha : a < 4 := by
    by_contra ha
    have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hb : b < 3 := by
    by_contra hb
    have : 3 ^ 3 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  interval_cases a <;> interval_cases b <;> simp_all

/-- **Representative rule.** -/
theorem exists_rep {n : ℕ} (hn : 11 ≤ n) :
    Nat.Coprime n 6 ∨ ∃ s k, IsRep s ∧ n = s * k ∧ Nat.Coprime k 6 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨a, n₁, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 2 (by norm_num)
  have hn₁ : n₁ ≠ 0 := by rintro rfl; simp at hn0
  obtain ⟨b, k, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₁ 3 (by norm_num)
  have hk2 : ¬2 ∣ k := fun h => h2 (Dvd.dvd.mul_left h _)
  have hk : Nat.Coprime k 6 := coprime_six_iff.2 ⟨hk2, h3⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn0
  rw [← mul_assoc] at hn ⊢
  by_cases hd1 : 2 ^ a * 3 ^ b = 1
  · left
    rw [hd1, one_mul]
    exact hk
  right
  by_cases hd11 : 11 ≤ 2 ^ a * 3 ^ b
  · exact ⟨_, k, Or.inl ⟨hd11, a, b, rfl⟩, rfl, hk⟩
  have hdS := small_smooth (by omega) hd1
  generalize 2 ^ a * 3 ^ b = d at hn hdS hd1 hd11 ⊢
  have hk1 : k ≠ 1 := by rintro rfl; omega
  -- The least prime factor of `k`.
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp5 := five_le_of_prime_dvd hk hp hpk
  obtain ⟨k', hk'⟩ := hpk
  by_cases hdp : 11 ≤ d * p
  · refine ⟨d * p, k', Or.inr (Or.inl ⟨hdp, d, p, hdS, hp, hp5, rfl⟩), ?_, ?_⟩
    · rw [hk', mul_assoc]
    · exact coprime_six_of_dvd (Dvd.intro_left p hk'.symm) hk
  -- Now `d = 2` and `p = 5`.
  have hd2 : d = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdS
    rcases hdS with h | h | h | h | h | h <;> subst h <;> omega
  have hp5' : p = 5 := by rw [hd2] at hdp; omega
  -- Split off the factors of five from `k`.
  obtain ⟨e, k₂, h5, hk₂⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 5 (by norm_num)
  have hk₂6 : Nat.Coprime k₂ 6 := coprime_six_of_dvd (Dvd.intro_left _ hk₂.symm) hk
  by_cases hk₂1 : k₂ = 1
  · -- `k` is a power of five, at least `25`.
    rw [hk₂1, mul_one] at hk₂
    have he : 2 ≤ e := by
      by_contra he
      interval_cases e <;> rw [hd2, hk₂] at hn <;> norm_num at hn
    refine ⟨50, 5 ^ (e - 2), Or.inr (Or.inr rfl), ?_, ?_⟩
    · rw [hd2, hk₂, show e = (e - 2) + 2 by omega, pow_add]
      ring_nf
      simp
    · exact Nat.Coprime.pow_left _ (by norm_num)
  · -- A prime factor `q ≠ 5` of `k` gives `2 q ≥ 14`.
    set q := k₂.minFac
    have hq : q.Prime := Nat.minFac_prime hk₂1
    have hqk : q ∣ k₂ := Nat.minFac_dvd k₂
    have hq5 := five_le_of_prime_dvd hk₂6 hq hqk
    have hq5' : q ≠ 5 := by rintro h; exact h5 (h ▸ hqk)
    obtain ⟨k₃, hk₃⟩ := hqk
    refine ⟨d * q, 5 ^ e * k₃, Or.inr (Or.inl ⟨by rw [hd2]; omega, d, q, hdS, hq, hq5, rfl⟩),
      ?_, ?_⟩
    · rw [hk₂, hk₃]
      ring
    · exact coprime_six_of_dvd (Dvd.intro_left q (by rw [hk₂, hk₃]; ring)) hk

end QueensChromatic
