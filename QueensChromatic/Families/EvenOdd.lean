module

public import QueensChromatic.Coverage
public import QueensChromatic.PhaseTest
public import QueensChromatic.ModArith

/-!
# Even orders `2m` with an odd multiplier

Let `m = 2k + 1 ≥ 35` with `gcd(m, 6) = 1`. Write rows as `r = 2i + a` with `a ∈ {0, 1}`.
The lower digit is `t = (4i + 14a + c) mod m`. For each `t` choose a cut
`β ∈ [k + 6, m - 4]` with `(t - 4β) mod m ∈ [0, 3]`. Put `f(i) = ((i - β - 1) mod m) mod 2`,
`φ₀(i) = f(i)` and `φ₁(i) = 1 + f(i - (k - 3))`. The color is the pair of `t` and
`(⌊(4i + 14a + c) / m⌋ + φ_a(i)) mod 2`.
-/

@[expose] public section

namespace QueensChromatic

namespace EvenOdd

/-- The numerator `4 i + 14 a + c` of the square `(r, c)` with `r = 2 i + a`. -/
def num (r c : ℕ) : ℤ := 4 * ((r / 2 : ℕ) : ℤ) + 14 * ((r % 2 : ℕ) : ℤ) + c

/-- The cut for the lower digit `t`. -/
def cut (m k t : ℤ) : ℤ := (4 * (k + 6) + (t - 4 * (k + 6)) % m) / 4

/-- The alternating phase starting after the cut `β`. -/
def f (m β x : ℤ) : ℤ := ((x - β - 1) % m) % 2

/-- The phase of row `2 i + a`. -/
def phase (m k β : ℤ) (a : ℕ) (i : ℤ) : ℤ :=
  if a = 0 then f m β i else 1 + f m β (i - (k - 3))

/-- The color of `(r, c)`: the lower digit and the high digit. -/
def color (m : ℕ) (k : ℤ) (r c : ℕ) : ℕ × ℤ :=
  ((num r c % m).toNat,
    (num r c / m + phase m k (cut m k (num r c % m)) (r % 2) ((r / 2 : ℕ) : ℤ)) % 2)

theorem cut_spec {m k t : ℤ} (hm : m = 2 * k + 1) (hk : 17 ≤ k) :
    k + 6 ≤ cut m k t ∧ cut m k t ≤ m - 4 ∧
      ∃ e, 0 ≤ e ∧ e ≤ 3 ∧ m ∣ t - 4 * cut m k t - e := by
  have hm0 : 0 < m := by omega
  obtain ⟨hw0, hw1⟩ := emod_bounds hm0 (t - 4 * (k + 6))
  have hd := dvd_sub_emod (t - 4 * (k + 6)) m
  unfold cut
  generalize (t - 4 * (k + 6)) % m = w at hw0 hw1 hd
  refine ⟨by omega, by omega, (4 * (k + 6) + w) % 4, by omega, by omega, ?_⟩
  convert hd using 1
  omega

theorem f_congr {m β x y : ℤ} (h : m ∣ x - y) : f m β x = f m β y := by
  unfold f
  rw [emod_congr (show m ∣ (x - β - 1) - (y - β - 1) by convert h using 1; ring)]

/-- An odd shift changes the parity of `f` unless it crosses the cut. -/
theorem f_shift {m β x δ : ℤ} (hδ : δ % 2 = 1)
    (h0 : 0 ≤ (x - β - 1) % m + δ) (h1 : (x - β - 1) % m + δ < m) :
    f m β (x + δ) % 2 ≠ f m β x % 2 := by
  unfold f
  have : (x + δ - β - 1) % m = (x - β - 1) % m + δ :=
    emod_eq_of_dvd h0 h1 (by convert dvd_sub_emod (x - β - 1) m using 1; ring)
  rw [this]
  omega

/-- The main case: rows of opposite parity, with the even row first. -/
theorem key {m : ℕ} {k : ℤ} (hm : (m : ℤ) = 2 * k + 1) (hk : 17 ≤ k)
    (hcop : Nat.Coprime m 6) {r c r' c' : ℕ} (hr : r < 2 * m) (hc : c < 2 * m)
    (hr' : r' < 2 * m) (hc' : c' < 2 * m) (ha : r % 2 = 0) (ha' : r' % 2 = 1) {s : ℤ}
    (hs : s = 0 ∨ s = 1 ∨ s = -1) (hslope : (c' : ℤ) - c = s * ((r' : ℤ) - r))
    (ht : num r c % m = num r' c' % m)
    (hh : (num r c / m + phase m k (cut m k (num r c % m)) 0 ((r / 2 : ℕ) : ℤ)) % 2 =
      (num r' c' / m + phase m k (cut m k (num r c % m)) 1 ((r' / 2 : ℕ) : ℤ)) % 2) :
    False := by
  have hm0 : (0 : ℤ) < m := by omega
  have hN : num r c = 4 * ((r / 2 : ℕ) : ℤ) + c := by unfold num; rw [ha]; ring
  have hN' : num r' c' = 4 * ((r' / 2 : ℕ) : ℤ) + 14 + c' := by unfold num; rw [ha']; ring
  obtain ⟨er, hi0, hi1⟩ := row_facts hr
  obtain ⟨er', hi0', hi1'⟩ := row_facts hr'
  rw [ha] at er
  rw [ha'] at er'
  rw [hN, hN'] at ht hh
  simp only [phase, ↓reduceIte, one_ne_zero] at hh
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have hc0' : (0 : ℤ) ≤ c' := Nat.cast_nonneg _
  have hc1 : (c : ℤ) < 2 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 2 * m := by exact_mod_cast hc'
  generalize ((r / 2 : ℕ) : ℤ) = i at er hi0 hi1 ht hh
  generalize ((r' / 2 : ℕ) : ℤ) = i' at er' hi0' hi1' ht hh
  generalize (r : ℤ) = R at er hslope
  generalize (r' : ℤ) = R' at er' hslope
  subst er er'
  generalize (c : ℤ) = C at *
  generalize (c' : ℤ) = C' at *
  -- The lower digit and its cut.
  obtain ⟨ht0, ht1⟩ := emod_bounds hm0 (4 * i + C)
  have hNt := dvd_sub_emod (4 * i + C) m
  generalize (4 * i + C) % m = t at ht ht0 ht1 hNt hh
  obtain ⟨hβ0, hβ1, e, he0, he3, hdve⟩ := cut_spec (t := t) hm hk
  generalize cut m k t = β at hβ0 hβ1 hdve hh
  -- Quotients.
  have eQ : 4 * i + C = m * ((4 * i + C) / m) + t := by
    have := Int.emod_def (4 * i + C) m
    have h2 : (4 * i + C) % m = t := by
      have := emod_eq_of_dvd ht0 ht1 hNt
      exact this
    linarith
  have eQ' : 4 * i' + 14 + C' = m * ((4 * i' + 14 + C') / m) + t := by
    have := Int.emod_def (4 * i' + 14 + C') m
    linarith
  generalize (4 * i + C) / m = Q at eQ hh
  generalize (4 * i' + 14 + C') / m = Q' at eQ' hh
  have hkD : (m : ℤ) * (Q' - Q) = 2 * (k * (Q' - Q)) + (Q' - Q) := by rw [hm]; ring
  have hD : (4 * i' + 14 + C') - (4 * i + C) = m * (Q' - Q) := by linarith
  generalize k * (Q' - Q) = E at hkD
  -- The source index of `f` in the odd row.
  obtain ⟨hu0, hu1⟩ := emod_bounds hm0 (i - β - 1)
  have hud := dvd_sub_emod (i - β - 1) m
  have cop : ∀ a : ℤ, (a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6) → ∀ z : ℤ, (m : ℤ) ∣ a * z →
      (m : ℤ) ∣ z := fun a ha z hz =>
    dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_six hcop ha) hz
  rcases hs with rfl | rfl | rfl
  · -- Columns: the phases are opposite.
    have hJ : (m : ℤ) ∣ i' - i - (k - 3) :=
      cop 4 (by norm_num) _ ⟨Q' - Q - 2, by linear_combination hD + 2 * hm - hslope⟩
    rw [f_congr (show (m : ℤ) ∣ (i' - (k - 3)) - i by convert hJ using 1; ring)] at hh
    generalize f m β i = F at hh
    omega
  · -- Diagonal `r - c` constant: the cut is crossed at `i = β`.
    have hJ : (m : ℤ) ∣ i' - i - (k - 2) :=
      cop 6 (by norm_num) _ ⟨Q' - Q - 3, by linear_combination hD + 3 * hm - hslope⟩
    rw [f_congr (show (m : ℤ) ∣ (i' - (k - 3)) - (i + 1) by convert hJ using 1; ring)] at hh
    have hpar : f m β (i + 1) % 2 = f m β i % 2 := by
      generalize f m β (i + 1) = F1 at hh
      generalize f m β i = F0 at hh
      omega
    have hwrap : (i - β - 1) % m = m - 1 := by
      by_contra hne
      exact f_shift (δ := 1) (by norm_num) (by omega) (by omega) hpar
    have hiβ : i = β :=
      eq_of_dvd_of_bounds hi0 hi1 (by omega) (by omega)
        (by rw [hwrap] at hud; convert dvd_add hud (dvd_refl (m : ℤ)) using 1; ring)
    subst hiβ
    have hi' : i' = i + k - 2 - m :=
      eq_of_dvd_of_bounds hi0' hi1' (by omega) (by omega)
        (by convert dvd_add hJ (dvd_refl (m : ℤ)) using 1; ring)
    subst hi'
    have hce : (m : ℤ) ∣ C - e := by
      convert dvd_add hNt hdve using 1; ring
    have := dvd_le_of_lt_two hm0 hce (by omega)
    omega
  · -- Diagonal `r + c` constant: the cut is crossed at `i ∈ [β + 1, β + 3]`.
    have hJ : (m : ℤ) ∣ i' - i - (k - 6) :=
      cop 2 (by norm_num) _ ⟨Q' - Q - 1, by linear_combination hD + hm - hslope⟩
    rw [f_congr (show (m : ℤ) ∣ (i' - (k - 3)) - (i + -3) by convert hJ using 1; ring)] at hh
    have hpar : f m β (i + -3) % 2 = f m β i % 2 := by
      generalize f m β (i + -3) = F1 at hh
      generalize f m β i = F0 at hh
      omega
    have hwrap : (i - β - 1) % m < 3 := by
      by_contra hne
      exact f_shift (δ := -3) (by norm_num) (by omega) (by omega) hpar
    generalize (i - β - 1) % m = u at hu0 hu1 hud hwrap
    have hiβ : i = β + 1 + u :=
      eq_of_dvd_of_bounds hi0 hi1 (by omega) (by omega) (by convert hud using 1; ring)
    subst hiβ
    have hi' : i' = β + 1 + u + k - 6 - m :=
      eq_of_dvd_of_bounds hi0' hi1' (by omega) (by omega)
        (by convert dvd_add hJ (dvd_refl (m : ℤ)) using 1; ring)
    subst hi'
    have hce : (m : ℤ) ∣ C - e + 4 + 4 * u := by
      convert dvd_add hNt hdve using 1; ring
    have := Int.le_of_dvd (by omega) hce
    omega

theorem isProper_color {m : ℕ} {k : ℤ} (hm : (m : ℤ) = 2 * k + 1) (hk : 17 ≤ k)
    (hcop : Nat.Coprime m 6) : IsProper (2 * m) (color m k) := by
  have hm0 : (0 : ℤ) < m := by omega
  intro r c r' c' hr hc hr' hc' hatt heq
  simp only [color, Prod.mk.injEq] at heq
  obtain ⟨ht, hh⟩ := heq
  have ht' : num r c % m = num r' c' % m := by
    have h1 := emod_bounds hm0 (num r c)
    have h2 := emod_bounds hm0 (num r' c')
    omega
  have hdvd : (m : ℤ) ∣ num r' c' - num r c := Int.ModEq.dvd ht'
  have hc1 : (c : ℤ) < 2 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 2 * m := by exact_mod_cast hc'
  by_cases hrr : r = r'
  · subst hrr
    refine ⟨rfl, ?_⟩
    rw [← ht'] at hh
    generalize phase m k (cut m k (num r c % m)) (r % 2) ((r / 2 : ℕ) : ℤ) = P at hh
    have eQ := Int.emod_def (num r c) m
    have eQ' := Int.emod_def (num r c') m
    rw [← ht'] at eQ'
    have hcc : (c' : ℤ) - c = m * (num r c' / m - num r c / m) := by
      unfold num at eQ eQ' ⊢; linarith
    generalize num r c / m = Q at hh hcc
    generalize num r c' / m = Q' at hh hcc
    have hlo : -2 < Q' - Q := by
      by_contra h
      nlinarith
    have hhi : Q' - Q < 2 := by
      by_contra h
      nlinarith
    have : Q' - Q = 0 := by omega
    rw [this, mul_zero] at hcc
    omega
  · exfalso
    obtain ⟨s, hs, hslope⟩ := hatt.exists_slope hrr
    obtain ⟨er, hi0, hi1⟩ := row_facts hr
    obtain ⟨er', hi0', hi1'⟩ := row_facts hr'
    have cop : ∀ a : ℤ, (a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6) → ∀ z : ℤ, (m : ℤ) ∣ a * z →
        (m : ℤ) ∣ z := fun a ha z hz =>
      dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_six hcop ha) hz
    -- Rows of equal parity cannot attack with the same lower digit.
    have same : r % 2 = r' % 2 → False := by
      intro hpar
      have hd : (m : ℤ) ∣ (4 + 2 * s) * (((r' / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ)) := by
        convert hdvd using 1
        unfold num
        rw [hpar]
        rw [hpar] at er
        linear_combination (-1 : ℤ) * hslope - s * er' + s * er
      have hii : (m : ℤ) ∣ ((r' / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ) := by
        rcases hs with rfl | rfl | rfl
        · exact cop 4 (by norm_num) _ (by simpa using hd)
        · exact cop 6 (by norm_num) _ (by norm_num at hd; exact hd)
        · exact cop 2 (by norm_num) _ (by norm_num at hd; exact hd)
      have := eq_of_dvd_of_bounds hi0' hi1' hi0 hi1 hii
      apply hrr
      have : (r : ℤ) = r' := by rw [er, er', this, hpar]
      exact_mod_cast this
    rcases Nat.mod_two_eq_zero_or_one r with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one r' with ha' | ha'
    · exact same (by rw [ha, ha'])
    · rw [← ht', ha, ha'] at hh
      exact key hm hk hcop hr hc hr' hc' ha ha' hs hslope ht' hh
    · rw [ha, ha'] at hh
      rw [← ht'] at hh
      refine key hm hk hcop hr' hc' hr hc ha' ha hs (by linarith) ht'.symm ?_
      rw [← ht']
      exact hh.symm
    · exact same (by rw [ha, ha'])

end EvenOdd

/-- **Even orders `2m` with `m ≥ 35` coprime to six.** -/
theorem colorable_evenOdd {m : ℕ} (h : EvenOddHyp m) :
    (queenGraph (2 * m)).Colorable (2 * m) := by
  obtain ⟨h35, hcop⟩ := h
  have hodd : m % 2 = 1 := by
    have h2 : Nat.gcd m 2 = 1 := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hcop
    by_contra hne
    have := Nat.gcd_eq_right (show 2 ∣ m by omega)
    omega
  have hm : (m : ℤ) = 2 * (((m - 1) / 2 : ℕ) : ℤ) + 1 := by omega
  have hm0 : (0 : ℤ) < m := by omega
  refine ((EvenOdd.isProper_color hm (by omega) hcop).isQueenColoring_pair ?_ ?_).colorable
  · intro r c _ _
    simp only [EvenOdd.color]
    have := emod_bounds hm0 (EvenOdd.num r c)
    omega
  · intro r c _ _
    simp only [EvenOdd.color]
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

end QueensChromatic
