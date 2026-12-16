module

public import QueensChromatic.Coverage
public import QueensChromatic.PhaseTest
public import QueensChromatic.ModArith

/-!
# Even orders `2m` with an even multiplier

Let `m = 2k ≥ 66` with `gcd(m, 15) = 1`, and `B = k - 6`. Write rows as `r = 2i + a`.
The lower digit is `t = (3i + B a + c) mod m`. Choose a cut `β ∈ [5, k - 7]` at each `t` with
`(t - 3β) mod m ∈ [m - 3, m - 1]`. Let `Ĵ₀` solve `3 Ĵ₀ + B ≡ 0 (mod 2m)`. With
`s = (i - β) mod m`, put `I₀(i) = β + s + m (s mod 2)` and `I₁(i) = I₀(i - Ĵ₀) + Ĵ₀ + m`.
The color is `(3 I_a(i) + B a + c) mod 2m`.
-/

@[expose] public section

namespace QueensChromatic

namespace EvenEven

/-- The lower digit numerator `3 i + B a + c`. -/
def num (k : ℤ) (r c : ℕ) : ℤ := 3 * ((r / 2 : ℕ) : ℤ) + (k - 6) * ((r % 2 : ℕ) : ℤ) + c

/-- The cut for the lower digit `t`. -/
def cut (m t : ℤ) : ℤ := (12 + (t - 12) % m) / 3 + 1

/-- A solution of `3 Ĵ₀ + B ≡ 0 (mod 2m)`. -/
def jhat (m k : ℤ) : ℤ := -(k - 6) * Int.gcdA 3 (2 * m)

/-- The reordered index starting at the cut `β`. -/
def I0 (m β x : ℤ) : ℤ := β + (x - β) % m + m * (((x - β) % m) % 2)

/-- The index of row `2 i + a`. -/
def I (m k β : ℤ) (a : ℕ) (i : ℤ) : ℤ :=
  if a = 0 then I0 m β i else I0 m β (i - jhat m k) + jhat m k + m

/-- The color of `(r, c)`. -/
def color (m : ℕ) (k : ℤ) (r c : ℕ) : ℤ :=
  (3 * I m k (cut m (num k r c % m)) (r % 2) ((r / 2 : ℕ) : ℤ) +
    (k - 6) * ((r % 2 : ℕ) : ℤ) + c) % (2 * m)

theorem cut_spec {m k t : ℤ} (hm : m = 2 * k) (hk : 33 ≤ k) :
    5 ≤ cut m t ∧ cut m t ≤ k - 7 ∧
      ∃ e, 1 ≤ e ∧ e ≤ 3 ∧ m ∣ t - 3 * cut m t + e := by
  have hm0 : 0 < m := by omega
  obtain ⟨hw0, hw1⟩ := emod_bounds hm0 (t - 12)
  have hd := dvd_sub_emod (t - 12) m
  unfold cut
  generalize (t - 12) % m = w at hw0 hw1 hd
  refine ⟨by omega, by omega, 3 - (12 + w) % 3, by omega, by omega, ?_⟩
  convert hd using 1
  omega

theorem jhat_spec {m k : ℤ} (h3 : IsCoprime (2 * m) 3) :
    2 * m ∣ 3 * jhat m k + (k - 6) := by
  have hg : Int.gcd 3 (2 * m) = 1 := Int.isCoprime_iff_gcd_eq_one.1 h3.symm
  have := Int.gcd_eq_gcd_ab 3 (2 * m)
  rw [hg] at this
  refine ⟨(k - 6) * Int.gcdB 3 (2 * m), ?_⟩
  unfold jhat
  linear_combination (k - 6) * this

theorem I0_congr {m β x y : ℤ} (h : m ∣ x - y) : I0 m β x = I0 m β y := by
  unfold I0
  rw [emod_congr (show m ∣ (x - β) - (y - β) by convert h using 1; ring)]

theorem I0_mod {m β x : ℤ} : m ∣ I0 m β x - x := by
  unfold I0
  have := dvd_sub_emod (x - β) m
  convert dvd_sub (dvd_mul_right m (((x - β) % m) % 2)) this using 1
  ring

/-- An odd shift within the ordering changes `I₀` by `δ ± m`. -/
theorem I0_shift {m β x δ : ℤ} (hδ : δ % 2 = 1)
    (h0 : 0 ≤ (x - β) % m + δ) (h1 : (x - β) % m + δ < m) :
    ¬2 * m ∣ I0 m β (x + δ) - I0 m β x - δ := by
  unfold I0
  have : (x + δ - β) % m = (x - β) % m + δ :=
    emod_eq_of_dvd h0 h1 (by convert dvd_sub_emod (x - β) m using 1; ring)
  rw [this]
  generalize (x - β) % m = u at h0 h1
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
    rcases Int.emod_two_eq_zero_or_one (u + δ) with hv | hv
  · omega
  · rw [hu, hv]
    rintro ⟨q, hq⟩
    have : m * (1 - 2 * q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  · rw [hu, hv]
    rintro ⟨q, hq⟩
    have : m * (1 + 2 * q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  · omega

/-- The main case: rows of opposite parity, with the even row first. -/
theorem key {m : ℕ} {k : ℤ} (hm : (m : ℤ) = 2 * k) (hk : 33 ≤ k)
    (h3 : IsCoprime (m : ℤ) 3) (h5 : IsCoprime (m : ℤ) 5) (h3' : IsCoprime (2 * (m : ℤ)) 3)
    (h15 : IsCoprime (2 * (m : ℤ)) 15)
    {r c r' c' : ℕ} (hr : r < 2 * m) (hc : c < 2 * m) (hr' : r' < 2 * m) (hc' : c' < 2 * m)
    (ha : r % 2 = 0) (ha' : r' % 2 = 1) {s : ℤ} (hs : s = 0 ∨ s = 1 ∨ s = -1)
    (hslope : (c' : ℤ) - c = s * ((r' : ℤ) - r))
    (ht : num k r c % m = num k r' c' % m)
    (hcol : 2 * (m : ℤ) ∣
      (3 * (I0 m (cut m (num k r c % m)) (((r' / 2 : ℕ) : ℤ) - jhat m k) + jhat m k + m) +
        (k - 6) + c') - (3 * I0 m (cut m (num k r c % m)) ((r / 2 : ℕ) : ℤ) + c)) :
    False := by
  have hm0 : (0 : ℤ) < m := by omega
  have hJ := jhat_spec (k := k) h3'
  have hJm : (m : ℤ) ∣ 3 * jhat m k + (k - 6) := (dvd_mul_left _ _).trans hJ
  have hN : num k r c = 3 * ((r / 2 : ℕ) : ℤ) + c := by unfold num; rw [ha]; ring
  have hN' : num k r' c' = 3 * ((r' / 2 : ℕ) : ℤ) + (k - 6) + c' := by
    unfold num; rw [ha']; ring
  obtain ⟨er, hi0, hi1⟩ := row_facts hr
  obtain ⟨er', hi0', hi1'⟩ := row_facts hr'
  rw [ha] at er
  rw [ha'] at er'
  rw [hN, hN'] at ht
  rw [hN] at hcol
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have hc0' : (0 : ℤ) ≤ c' := Nat.cast_nonneg _
  have hc1 : (c : ℤ) < 2 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 2 * m := by exact_mod_cast hc'
  generalize ((r / 2 : ℕ) : ℤ) = i at er hi0 hi1 ht hcol
  generalize ((r' / 2 : ℕ) : ℤ) = i' at er' hi0' hi1' ht hcol
  generalize (r : ℤ) = R at er hslope
  generalize (r' : ℤ) = R' at er' hslope
  subst er er'
  generalize (c : ℤ) = C at *
  generalize (c' : ℤ) = C' at *
  generalize jhat m k = J at hJ hJm hcol
  -- Lower digits and the cut.
  have hlow : (m : ℤ) ∣ (3 * i' + (k - 6) + C') - (3 * i + C) := Int.ModEq.dvd ht
  obtain ⟨ht0, ht1⟩ := emod_bounds hm0 (3 * i + C)
  have hNt := dvd_sub_emod (3 * i + C) m
  generalize (3 * i + C) % m = t at hcol ht0 ht1 hNt
  obtain ⟨hβ0, hβ1, e, he1, he3, hdve⟩ := cut_spec (t := t) hm hk
  generalize cut m t = β at hcol hβ0 hβ1 hdve
  -- Reduce the color condition to `Y = I₀(i' - J) - I₀(i)`.
  have hX : (m : ℤ) ∣ (I0 m β (i' - J) + J + m - I0 m β i) - (i' - i) := by
    have h1 := I0_mod (m := m) (β := β) (x := i' - J)
    have h2 := I0_mod (m := m) (β := β) (x := i)
    convert dvd_add (dvd_sub h1 h2) (dvd_refl (m : ℤ)) using 1
    ring
  obtain ⟨q, hq⟩ := hX
  have hcol' : 2 * (m : ℤ) ∣ (3 + 2 * s) * (I0 m β (i' - J) - I0 m β i) + (3 * J + (k - 6)) +
      2 * s * J + (3 + 2 * s) * m + s := by
    have : 2 * (m : ℤ) ∣ 2 * s * q * m := ⟨s * q, by ring⟩
    convert dvd_add hcol this using 1
    linear_combination 2 * s * hq - hslope
  have cop : ∀ {a z : ℤ}, IsCoprime (m : ℤ) a → (m : ℤ) ∣ a * z → (m : ℤ) ∣ z :=
    fun ha hz => dvd_of_dvd_mul_left_coprime ha hz
  have hkJ : (m : ℤ) ∣ k + 2 - J :=
    cop h3 (show (m : ℤ) ∣ 3 * (k + 2 - J) from by
      convert dvd_sub (show (m : ℤ) ∣ 2 * m from dvd_mul_left _ _) hJm using 1
      linear_combination (-2 : ℤ) * hm)
  have cop2 : ∀ {a z : ℤ}, IsCoprime (2 * (m : ℤ)) a → 2 * (m : ℤ) ∣ a * z →
      2 * (m : ℤ) ∣ z := fun ha hz => dvd_of_dvd_mul_left_coprime ha hz
  obtain ⟨hu0, hu1⟩ := emod_bounds hm0 (i - β)
  have hud := dvd_sub_emod (i - β) m
  rcases hs with rfl | rfl | rfl
  · -- Columns: `Y = 0` and the extra `m` separates the colors.
    have hii : (m : ℤ) ∣ i' - i - J := cop h3 (show (m : ℤ) ∣ 3 * (i' - i - J) from by
      convert dvd_sub hlow hJm using 1
      linear_combination -hslope)
    rw [I0_congr (show (m : ℤ) ∣ (i' - J) - i by convert hii using 1; ring)] at hcol'
    have : 2 * (m : ℤ) ∣ m := by
      convert dvd_sub (dvd_sub hcol' hJ) (dvd_refl (2 * (m : ℤ))) using 1
      ring
    have := Int.le_of_dvd hm0 this
    omega
  · -- Diagonal `r - c` constant: the cut is crossed at `i = β`.
    have hii : (m : ℤ) ∣ i' - i - (k + 1) := cop h5 (show (m : ℤ) ∣ 5 * (i' - i - (k + 1)) from by
      convert dvd_sub hlow (show (m : ℤ) ∣ 3 * m from dvd_mul_left _ _) using 1
      linear_combination -hslope + 3 * hm)
    rw [I0_congr (show (m : ℤ) ∣ (i' - J) - (i + -1) by
      convert dvd_add hii hkJ using 1; ring)] at hcol'
    have h15' : 2 * (m : ℤ) ∣ 15 * (I0 m β (i + -1) - I0 m β i - -1) := by
      have := dvd_sub (dvd_sub (dvd_mul_of_dvd_right hcol' 3) (dvd_mul_of_dvd_right hJ 5))
        (show 2 * (m : ℤ) ∣ 14 * m from ⟨7, by ring⟩)
      convert this using 1
      linear_combination (-1 : ℤ) * hm
    have hd := cop2 h15 h15'
    have hwrap : (i - β) % m = 0 := by
      by_contra hne
      exact I0_shift (x := i) (δ := -1) (by norm_num) (by omega) (by omega) hd
    rw [hwrap] at hud
    have hiβ : i = β := eq_of_dvd_of_bounds hi0 hi1 (by omega) (by omega) (by simpa using hud)
    subst hiβ
    have hi' : i' = i + k + 1 :=
      eq_of_dvd_of_bounds hi0' hi1' (by omega) (by omega) (by convert hii using 1; ring)
    subst hi'
    have hce : (m : ℤ) ∣ C + e := by convert dvd_add hNt hdve using 1; ring
    have := Int.le_of_dvd (by omega) hce
    omega
  · -- Diagonal `r + c` constant: the cut is crossed at `i ∈ [β - 5, β - 1]`.
    have hii : (m : ℤ) ∣ i' - i - (k + 7) := by
      convert dvd_sub hlow (dvd_refl (m : ℤ)) using 1
      linear_combination -hslope + hm
    rw [I0_congr (show (m : ℤ) ∣ (i' - J) - (i + 5) by
      convert dvd_add hii hkJ using 1; ring)] at hcol'
    have h3'' : 2 * (m : ℤ) ∣ 3 * (I0 m β (i + 5) - I0 m β i - 5) := by
      have := dvd_sub (dvd_sub (dvd_mul_of_dvd_right hcol' 3) hJ)
        (show 2 * (m : ℤ) ∣ 4 * m from ⟨2, by ring⟩)
      convert this using 1
      linear_combination hm
    have hd := cop2 h3' h3''
    have hwrap : m ≤ (i - β) % m + 5 := by
      by_contra hne
      exact I0_shift (x := i) (δ := 5) (by norm_num) (by omega) (by omega) hd
    generalize (i - β) % m = u at hu0 hu1 hud hwrap
    have hiβ : i = β + u - m := eq_of_dvd_of_bounds hi0 hi1 (by omega) (by omega)
      (by convert dvd_add hud (dvd_refl (m : ℤ)) using 1; ring)
    subst hiβ
    have hi' : i' = β + u - m + k + 7 :=
      eq_of_dvd_of_bounds hi0' hi1' (by omega) (by omega) (by convert hii using 1; ring)
    subst hi'
    have hce : (m : ℤ) ∣ C + e + 3 * (u - m) := by convert dvd_add hNt hdve using 1; ring
    have := dvd_le_of_lt_two hm0 hce (by omega)
    omega

/-- Both indices are congruent to `i` modulo `m`. -/
theorem I_mod {m k β i : ℤ} {a : ℕ} (ha : a = 0 ∨ a = 1) : m ∣ I m k β a i - i := by
  rcases ha with rfl | rfl
  · simpa [I] using I0_mod (m := m) (β := β) (x := i)
  · simp only [I, one_ne_zero, ↓reduceIte]
    convert dvd_add (I0_mod (m := m) (β := β) (x := i - jhat m k)) (dvd_refl m) using 1
    ring

theorem color_bounds {m : ℕ} (hm : 0 < m) (k : ℤ) (r c : ℕ) :
    0 ≤ color m k r c ∧ color m k r c < 2 * m :=
  emod_bounds (by omega) _

theorem isProper_color {m : ℕ} {k : ℤ} (hm : (m : ℤ) = 2 * k) (hk : 33 ≤ k)
    (h3 : IsCoprime (m : ℤ) 3) (h5 : IsCoprime (m : ℤ) 5) (h3' : IsCoprime (2 * (m : ℤ)) 3)
    (h15 : IsCoprime (2 * (m : ℤ)) 15) : IsProper (2 * m) (color m k) := by
  have hm0 : (0 : ℤ) < m := by omega
  intro r c r' c' hr hc hr' hc' hatt heq
  unfold color at heq
  have hcol := Int.ModEq.dvd heq
  -- Equal colors have equal lower digits, hence the same cut.
  have hdvd : (m : ℤ) ∣ num k r' c' - num k r c := by
    have hI := I_mod (m := m) (k := k) (β := cut m (num k r c % m)) (i := ((r / 2 : ℕ) : ℤ))
      (Nat.mod_two_eq_zero_or_one r)
    have hI' := I_mod (m := m) (k := k) (β := cut m (num k r' c' % m))
      (i := ((r' / 2 : ℕ) : ℤ)) (Nat.mod_two_eq_zero_or_one r')
    unfold num
    convert dvd_add (dvd_sub ((dvd_mul_left (m : ℤ) 2).trans hcol)
      (dvd_mul_of_dvd_right hI' 3)) (dvd_mul_of_dvd_right hI 3) using 1
    ring
  have ht' : num k r c % m = num k r' c' % m := (emod_congr hdvd).symm
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have hc0' : (0 : ℤ) ≤ c' := Nat.cast_nonneg _
  have hc1 : (c : ℤ) < 2 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 2 * m := by exact_mod_cast hc'
  by_cases hrr : r = r'
  · subst hrr
    refine ⟨rfl, ?_⟩
    rw [← ht'] at hcol
    have : (c' : ℤ) = c :=
      eq_of_dvd_of_bounds hc0' hc1' hc0 hc1 (by convert hcol using 1; ring)
    exact_mod_cast this.symm
  exfalso
  obtain ⟨s, hs, hslope⟩ := hatt.exists_slope hrr
  obtain ⟨er, hi0, hi1⟩ := row_facts hr
  obtain ⟨er', hi0', hi1'⟩ := row_facts hr'
  have cop : ∀ {a z : ℤ}, IsCoprime (m : ℤ) a → (m : ℤ) ∣ a * z → (m : ℤ) ∣ z :=
    fun ha hz => dvd_of_dvd_mul_left_coprime ha hz
  -- Rows of equal parity cannot attack with the same lower digit.
  have same : r % 2 = r' % 2 → False := by
    intro hpar
    have hd : (m : ℤ) ∣ (3 + 2 * s) * (((r' / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ)) := by
      convert hdvd using 1
      unfold num
      rw [hpar]
      rw [hpar] at er
      linear_combination (-1 : ℤ) * hslope - s * er' + s * er
    have hii : (m : ℤ) ∣ ((r' / 2 : ℕ) : ℤ) - ((r / 2 : ℕ) : ℤ) := by
      rcases hs with rfl | rfl | rfl
      · exact cop h3 (by convert hd using 1; ring)
      · exact cop h5 (by convert hd using 1; ring)
      · convert hd using 1; ring
    have := eq_of_dvd_of_bounds hi0' hi1' hi0 hi1 hii
    apply hrr
    have : (r : ℤ) = r' := by rw [er, er', this, hpar]
    exact_mod_cast this
  rcases Nat.mod_two_eq_zero_or_one r with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one r' with ha' | ha'
  · exact same (by rw [ha, ha'])
  · refine key hm hk h3 h5 h3' h15 hr hc hr' hc' ha ha' hs hslope ht' ?_
    rw [← ht', ha, ha'] at hcol
    simp only [I, one_ne_zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hcol
    convert hcol using 1
    ring
  · refine key hm hk h3 h5 h3' h15 hr' hc' hr hc ha' ha hs (by linarith) ht'.symm ?_
    have := dvd_neg.2 hcol
    rw [ht', ha, ha'] at this
    simp only [I, one_ne_zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at this
    convert this using 1
    ring
  · exact same (by rw [ha, ha'])

end EvenEven

/-- **Even orders `2m` with `m ≥ 66` even and coprime to fifteen.** -/
theorem colorable_evenEven {m : ℕ} (h : EvenEvenHyp m) :
    (queenGraph (2 * m)).Colorable (2 * m) := by
  obtain ⟨h66, heven, hcop⟩ := h
  have hm : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by omega
  have c3 : Nat.Coprime m 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  have c5 : Nat.Coprime m 5 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  have c3' : Nat.Coprime (2 * m) 3 := Nat.coprime_mul_iff_left.2 ⟨by norm_num, c3⟩
  have c15 : Nat.Coprime (2 * m) 15 := Nat.coprime_mul_iff_left.2 ⟨by norm_num, hcop⟩
  have h3 : IsCoprime (m : ℤ) 3 := by exact_mod_cast Nat.isCoprime_iff_coprime.2 c3
  have h5 : IsCoprime (m : ℤ) 5 := by exact_mod_cast Nat.isCoprime_iff_coprime.2 c5
  have h3' : IsCoprime (2 * (m : ℤ)) 3 := by exact_mod_cast Nat.isCoprime_iff_coprime.2 c3'
  have h15 : IsCoprime (2 * (m : ℤ)) 15 := by exact_mod_cast Nat.isCoprime_iff_coprime.2 c15
  have hP := EvenEven.isProper_color hm (by omega) h3 h5 h3' h15
  refine (hP.isQueenColoring Int.toNat ?_ ?_).colorable
  · intro r c r' c' _ _ _ _ he
    have h1 := EvenEven.color_bounds (by omega : 0 < m) ((m / 2 : ℕ) : ℤ) r c
    have h2 := EvenEven.color_bounds (by omega : 0 < m) ((m / 2 : ℕ) : ℤ) r' c'
    generalize EvenEven.color m ((m / 2 : ℕ) : ℤ) r c = x at he h1
    generalize EvenEven.color m ((m / 2 : ℕ) : ℤ) r' c' = y at he h2
    omega
  · intro r c _ _
    have h1 := EvenEven.color_bounds (by omega : 0 < m) ((m / 2 : ℕ) : ℤ) r c
    generalize EvenEven.color m ((m / 2 : ℕ) : ℤ) r c = x at h1 ⊢
    omega

end QueensChromatic
