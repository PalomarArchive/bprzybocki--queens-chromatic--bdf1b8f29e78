module

public import QueensChromatic.Reduction

/-!
# Orders covered by the general constructions

Each representative order either satisfies the hypotheses of one of the general
constructions or is one of 154 target orders that need a finite witness.
-/

@[expose] public section

namespace QueensChromatic

/-- Hypotheses of the construction of order `3m` with exactly one factor of three. -/
def OddOnceHyp (m : ℕ) : Prop := (m % 6 = 5 ∧ 17 ≤ m) ∨ (m % 6 = 1 ∧ 43 ≤ m)

/-- Hypotheses of the four-pattern construction of order `3m`:
`m` is odd and prime to five, and `⌊m/4⌋ ≥ 5b + 6`, where `b = 0, 4, 1, 0` for
`m ≡ 1, 2, 3, 4 (mod 5)`. -/
def OddNineHyp (m : ℕ) : Prop :=
  m % 2 = 1 ∧ m % 5 ≠ 0 ∧ 24 ≤ m ∧ (m % 5 = 3 → 44 ≤ m) ∧ (m % 5 = 2 → 104 ≤ m)

/-- Hypotheses of the construction of order `2m` with an odd multiplier. -/
def EvenOddHyp (m : ℕ) : Prop := 35 ≤ m ∧ Nat.Coprime m 6

/-- Hypotheses of the construction of order `2m` with an even multiplier. -/
def EvenEvenHyp (m : ℕ) : Prop := 66 ≤ m ∧ m % 2 = 0 ∧ Nat.Coprime m 15

/-- Hypotheses of the cut constructions of order `6m`, one line per parameter row. The
coprimality conditions are `gcd(m, A (A - 6) (A + 6)) = 1`. -/
def CutHyp (m : ℕ) : Prop :=
  (m % 6 = 1 ∧ 307 ≤ m ∧ Nat.Coprime m 1296) ∨   -- A = 12
  (m % 6 = 5 ∧ 467 ≤ m ∧ Nat.Coprime m 405) ∨    -- A = 9
  (m % 6 = 2 ∧ 476 ≤ m ∧ Nat.Coprime m 405) ∨    -- A = 9
  (m % 6 = 4 ∧ 466 ≤ m ∧ Nat.Coprime m 405) ∨    -- A = 9
  (m % 6 = 0 ∧ 1890 ≤ m ∧ Nat.Coprime m 935) ∨   -- A = 11
  (m % 6 = 3 ∧ 807 ≤ m ∧ Nat.Coprime m 224) ∨    -- A = 8
  (m % 12 = 9 ∧ 693 ≤ m ∧ Nat.Coprime m 224)     -- A = 8, four-row phases

/-- Orders covered by one of the general constructions. -/
def FormulaOrder (n : ℕ) : Prop :=
  (n % 3 = 0 ∧ (OddOnceHyp (n / 3) ∨ OddNineHyp (n / 3))) ∨
  (n % 2 = 0 ∧ (EvenOddHyp (n / 2) ∨ EvenEvenHyp (n / 2))) ∨
  (n % 6 = 0 ∧ CutHyp (n / 6))

instance : DecidablePred FormulaOrder := fun n => by
  unfold FormulaOrder OddOnceHyp OddNineHyp EvenOddHyp EvenEvenHyp CutHyp
  infer_instance

set_option maxRecDepth 4000 in
/-- The 154 target orders, which need finite witnesses. -/
def targets : List ℕ := [
  12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46,
  48, 50, 52, 54, 56, 57, 58, 62, 63, 64, 66, 68, 72, 76, 78, 81, 88, 92, 96, 99, 102, 104, 108,
  111, 114, 116, 124, 128, 138, 144, 162, 171, 174, 186, 192, 216, 222, 246, 258, 261, 282, 288,
  318, 324, 354, 366, 384, 402, 426, 432, 438, 474, 486, 498, 534, 576, 582, 606, 618, 642, 648,
  654, 678, 762, 768, 786, 822, 834, 864, 894, 906, 942, 972, 978, 1002, 1038, 1074, 1086, 1146,
  1152, 1158, 1182, 1194, 1266, 1296, 1338, 1362, 1374, 1398, 1434, 1446, 1458, 1506, 1536, 1542,
  1578, 1614, 1626, 1662, 1686, 1698, 1728, 1758, 1866, 1902, 1944, 2082, 2118, 2154, 2298, 2304,
  2334, 2406, 2514, 2586, 2592, 2658, 2694, 2766, 2916, 3456, 3888, 4608, 5184, 5832, 6912, 7776,
  8748, 9216, 10368]

set_option maxRecDepth 4000 in
/-! ### Primality for kernel computation -/

/-- Trial division, suitable for kernel reduction. -/
def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

theorem isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (by simpa using h2)
  · right
    intro h
    have := (Nat.prime_def_lt.1 hp).2 d hd (Nat.dvd_of_mod_eq_zero h)
    omega

/-! ### Large representatives satisfy a formula condition -/

theorem coprime_of_prime_gt {p c : ℕ} (hp : p.Prime) (hc : 0 < c) (h : c < p) :
    Nat.Coprime p c :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => absurd (Nat.le_of_dvd hc hd) (by omega)

theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  have h3 : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h; omega
  omega

theorem formulaOrder_dp {d p : ℕ} (hd : d ∈ ({2, 3, 4, 6, 8, 9} : Finset ℕ)) (hp : p.Prime)
    (h : 467 ≤ p) : FormulaOrder (d * p) := by
  have cp : ∀ c, 0 < c → c < 467 → Nat.Coprime p c := fun c hc hcp =>
    coprime_of_prime_gt hp hc (by omega)
  have h2 : ¬2 ∣ p := fun h => absurd (Nat.coprime_comm.1 (cp 2 (by norm_num) (by norm_num)))
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).not.2 (not_not.2 h))
  have h5 : ¬5 ∣ p := fun h => absurd (Nat.coprime_comm.1 (cp 5 (by norm_num) (by norm_num)))
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).not.2 (not_not.2 h))
  have h6 := prime_mod_six hp (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  unfold FormulaOrder OddOnceHyp OddNineHyp EvenOddHyp EvenEvenHyp CutHyp
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · right; left
    refine ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
    rw [show 2 * p / 2 = p by omega]
    exact cp 6 (by norm_num) (by norm_num)
  · left
    refine ⟨by omega, Or.inl ?_⟩
    rw [show 3 * p / 3 = p by omega]
    omega
  · right; left
    refine ⟨by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
    rw [show 4 * p / 2 = 2 * p by omega]
    exact Nat.Coprime.mul_left (by norm_num) (cp 15 (by norm_num) (by norm_num))
  · right; right
    refine ⟨by omega, ?_⟩
    rw [show 6 * p / 6 = p by omega]
    rcases h6 with h6 | h6
    · refine Or.inl ⟨h6, by omega, ?_⟩
      rw [show (1296 : ℕ) = 16 * 81 by norm_num]
      exact Nat.Coprime.mul_right (cp 16 (by norm_num) (by norm_num))
        (cp 81 (by norm_num) (by norm_num))
    · exact Or.inr (Or.inl ⟨h6, h, cp 405 (by norm_num) (by norm_num)⟩)
  · right; left
    refine ⟨by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
    rw [show 8 * p / 2 = 4 * p by omega]
    exact Nat.Coprime.mul_left (by norm_num) (cp 15 (by norm_num) (by norm_num))
  · left
    refine ⟨by omega, Or.inr ?_⟩
    rw [show 9 * p / 3 = 3 * p by omega]
    omega

theorem not_dvd_pow_of_coprime {q r y : ℕ} (hq : q.Prime) (h : Nat.Coprime q r) :
    ¬q ∣ r ^ y :=
  (Nat.Prime.coprime_iff_not_dvd hq).1 (Nat.Coprime.pow_right _ h)

theorem formulaOrder_smooth {a b : ℕ} (hab : ¬(a < 14 ∧ b < 9)) :
    FormulaOrder (2 ^ a * 3 ^ b) := by
  have h2 : ∀ y, ¬2 ∣ 3 ^ y := fun y => not_dvd_pow_of_coprime Nat.prime_two (by norm_num)
  have h3 : ∀ x, ¬3 ∣ 2 ^ x := fun x => not_dvd_pow_of_coprime Nat.prime_three (by norm_num)
  have h5 : ∀ y, ¬5 ∣ 3 ^ y := fun y => not_dvd_pow_of_coprime Nat.prime_five (by norm_num)
  have big2 : ∀ x, 13 ≤ x → 8192 ≤ 2 ^ x := fun x hx =>
    (Nat.pow_le_pow_right (by norm_num) hx : 2 ^ 13 ≤ 2 ^ x)
  have big3 : ∀ y, 8 ≤ y → 6561 ≤ 3 ^ y := fun y hy =>
    (Nat.pow_le_pow_right (by norm_num) hy : 3 ^ 8 ≤ 3 ^ y)
  have pos2 : ∀ x, 1 ≤ 2 ^ x := fun x => Nat.one_le_two_pow
  have pos3 : ∀ y, 1 ≤ 3 ^ y := fun y => Nat.one_le_pow _ _ (by norm_num)
  unfold FormulaOrder OddOnceHyp OddNineHyp EvenOddHyp EvenEvenHyp CutHyp
  rcases Nat.lt_or_ge b 2 with hb | hb
  · -- `b = 0` or `b = 1`, so `a ≥ 14`.
    have ha : 14 ≤ a := by omega
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    have hx := big2 x (by omega)
    have hx2 : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
    interval_cases b
    · right; left
      refine ⟨by rw [pow_succ]; omega, Or.inr ⟨?_, ?_, ?_⟩⟩ <;>
        rw [show 2 ^ (x + 1) * 3 ^ 0 / 2 = 2 ^ x by rw [pow_succ]; omega]
      · omega
      · omega
      · exact Nat.Coprime.pow_left _ (by norm_num)
    · right; right
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      rw [show 2 ^ (x + 1) * 3 ^ 1 / 6 = 2 ^ x by rw [pow_succ]; omega]
      have := h3 x
      have hcop : Nat.Coprime (2 ^ x) 405 := Nat.Coprime.pow_left _ (by norm_num)
      rcases (by omega : 2 ^ x % 6 = 2 ∨ 2 ^ x % 6 = 4) with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h, by omega, hcop⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega, hcop⟩)))
  rcases Nat.lt_or_ge a 2 with ha | ha
  · -- `a = 0` or `a = 1`, so `b ≥ 9`.
    have hb9 : 9 ≤ b := by omega
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
    have hy := big3 y (by omega)
    have hy3 : 3 ∣ 3 ^ y := dvd_pow_self 3 (by omega)
    have := h2 y
    interval_cases a
    · left
      refine ⟨by rw [pow_succ]; omega, Or.inr ?_⟩
      rw [show 2 ^ 0 * 3 ^ (y + 1) / 3 = 3 ^ y by rw [pow_succ]; omega]
      have := h5 y
      omega
    · right; right
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      rw [show 2 ^ 1 * 3 ^ (y + 1) / 6 = 3 ^ y by rw [pow_succ]; omega]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega, Nat.Coprime.pow_left _ (by norm_num)⟩)))))
  · -- `a, b ≥ 2`: the row `A = 11`.
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
    have hx2 : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
    have hy3 : 3 ∣ 3 ^ y := dvd_pow_self 3 (by omega)
    have hm : 2 ^ (x + 1) * 3 ^ (y + 1) = 6 * (2 ^ x * 3 ^ y) := by ring
    have hbig : 1890 ≤ 2 ^ x * 3 ^ y := by
      rcases (by omega : 13 ≤ x ∨ 8 ≤ y) with h | h
      · have := big2 x h
        have := pos3 y
        nlinarith
      · have := big3 y h
        have := pos2 x
        nlinarith
    right; right
    rw [hm]
    refine ⟨by omega, ?_⟩
    rw [show 6 * (2 ^ x * 3 ^ y) / 6 = 2 ^ x * 3 ^ y by omega]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hbig, ?_⟩))))
    · have : 6 ∣ 2 ^ x * 3 ^ y := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact Nat.mul_dvd_mul hx2 hy3
      omega
    · exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by norm_num))
        (Nat.Coprime.pow_left _ (by norm_num))

/-! ### Finite enumeration of the small representatives -/

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem smooth_small : ∀ a < 14, ∀ b < 9, 11 ≤ 2 ^ a * 3 ^ b →
    FormulaOrder (2 ^ a * 3 ^ b) ∨ 2 ^ a * 3 ^ b ∈ targets := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem dp_small : ∀ p < 467, isPrimeB p = true → 5 ≤ p → ∀ d ∈ [2, 3, 4, 6, 8, 9],
    11 ≤ d * p → FormulaOrder (d * p) ∨ d * p ∈ targets := by
  decide +kernel

/-- Every representative order is covered by a general construction or is a target. -/
theorem rep_cases {s : ℕ} (hs : IsRep s) : FormulaOrder s ∨ s ∈ targets := by
  rcases hs with ⟨h11, a, b, rfl⟩ | ⟨h11, d, p, hd, hp, hp5, rfl⟩ | rfl
  · by_cases hab : a < 14 ∧ b < 9
    · exact smooth_small a hab.1 b hab.2 h11
    · exact Or.inl (formulaOrder_smooth hab)
  · by_cases hp467 : p < 467
    · refine dp_small p hp467 (isPrimeB_of_prime hp) hp5 d ?_ h11
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hd
    · exact Or.inl (formulaOrder_dp hd hp (by omega))
  · right
    decide

end QueensChromatic
