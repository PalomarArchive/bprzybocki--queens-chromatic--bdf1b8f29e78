module

public import QueensChromatic.Coverage
public import QueensChromatic.PhaseTest
public import QueensChromatic.ModArith
public import QueensChromatic.Reduction

/-!
# Odd orders with one factor of three: colorings from phase tables

Let `m` be coprime to six and write rows as `r = 3i + a` with `0 ≤ a < 3`. Put `L = 9i + a`,
`t = (L + c) mod m`, `u = 2t mod m` and `y = 18i mod m`. Given a phase table `φ_u(y, a)` for
each `u`, the color of `(r, c)` is the pair of `t` and `(⌊(L + c) / m⌋ + φ_u(y, a)) mod 3`.

`Valid m u φ` lists the attack tests for one table, for `0 ≤ a < a + d ≤ 2`. A column attack
from `(y, a)` reaches `(y - 2d, a + d)` and forbids the phase difference `-εd`. A diagonal of
constant `r + c` reaches `(y, a + d)` and forbids `0`. A diagonal of constant `r - c` reaches
`(y - 3d, a + d)` and forbids `εd`, unless `Omit m u y a d` holds. Here `ε ≡ m (mod 3)` and the
indices are taken modulo `m`. `isProper_color` shows that valid tables give a proper coloring.
The omitted tests belong to attacks that leave the board.
-/

@[expose] public section

namespace QueensChromatic

namespace OddOnce

/-- `ε = 1` for `m ≡ 1 (mod 3)` and `ε = -1` otherwise. -/
def eps (m : ℤ) : ℤ := if m % 3 = 1 then 1 else -1

/-- The level `ℓ = (-y m⁻¹) mod 18`. For `y = 18 i mod m` it satisfies `18 i = y + ℓ m`. -/
def ell (m y : ℤ) : ℤ := (-y * m ^ 5) % 18

/-- The omission predicate for the test of constant `r - c` from `(y, a)` to `(y - 3d, a + d)`.
Here `z = u - y - 2a`. -/
def Omit (m u y : ℤ) (a d : ℕ) : Prop :=
  if m % 6 = 5 then
    (d = 1 ∧ (ell m y ≤ 2 ∨ (ell m y = 3 ∧ y < 3)) ∧
      (((u - y - 2 * a) % 2 = 0 ∧ (u - y - 2 * a < 0 ∨ u - y - 2 * a = m - 1)) ∨
        ((u - y - 2 * a) % 2 = 1 ∧ -1 ≤ u - y - 2 * a))) ∨
    (d = 2 ∧ (ell m y ≤ 5 ∨ (ell m y = 6 ∧ y < 6)) ∧
      (u - y - 2 * a = -2 ∨ u - y - 2 * a = m - 2))
  else
    d = 1 ∧ (16 ≤ ell m y ∨ (ell m y = 15 ∧ 3 ≤ y)) ∧
      (((u - y - 2 * a) % 2 = 0 ∧ 0 ≤ u - y - 2 * a ∧ u - y - 2 * a < m - 1) ∨
        ((u - y - 2 * a) % 2 = 1 ∧ u - y - 2 * a < -1))

instance (m u y : ℤ) (a d : ℕ) : Decidable (Omit m u y a d) := by
  unfold Omit
  infer_instance

/-- A valid phase table at `(m, u)`. -/
def Valid (m : ℕ) (u : ℤ) (φ : ℤ → ℕ → ℤ) : Prop :=
  ∀ y : ℕ, y < m → ∀ a : ℕ, a < 2 → ∀ d : ℕ, d < 3 → 1 ≤ d → a + d ≤ 2 →
    (φ (((y : ℤ) - 2 * d) % m) (a + d) - φ y a + eps m * d) % 3 ≠ 0 ∧
    (φ y (a + d) - φ y a) % 3 ≠ 0 ∧
    (¬Omit m u y a d → (φ (((y : ℤ) - 3 * d) % m) (a + d) - φ y a - eps m * d) % 3 ≠ 0)

/-- The numerator `L + c = 9 i + a + c` of `(r, c)` with `r = 3 i + a`. -/
def num (r c : ℕ) : ℤ := 9 * ((r / 3 : ℕ) : ℤ) + ((r % 3 : ℕ) : ℤ) + c

/-- The color of `(r, c)` from the phase tables `Φ u`. -/
def color (m : ℕ) (Φ : ℤ → ℤ → ℕ → ℤ) (r c : ℕ) : ℕ × ℤ :=
  ((num r c % m).toNat,
    (num r c / m + Φ (2 * (num r c % m) % m) (18 * ((r / 3 : ℕ) : ℤ) % m) (r % 3)) % 3)

/-! ### Arithmetic facts -/

theorem coprime_six_mod {m : ℕ} (h : Nat.Coprime m 6) : (m : ℤ) % 2 = 1 ∧ (m : ℤ) % 3 ≠ 0 := by
  obtain ⟨h2, h3⟩ := coprime_six_iff.1 h
  omega

theorem eps_spec {m : ℤ} (h : m % 3 ≠ 0) :
    (eps m = 1 ∨ eps m = -1) ∧ eps m * eps m = 1 ∧ ∃ w, m = 3 * w + eps m := by
  unfold eps
  split_ifs with h1
  · exact ⟨Or.inl rfl, by norm_num, m / 3, by omega⟩
  · exact ⟨Or.inr rfl, by norm_num, m / 3 + 1, by omega⟩

/-- If `m ≡ ε (mod 3)` with `ε = ±1` and `m K = X`, then `K ≡ ε X (mod 3)`. -/
theorem three_dvd_of_mul {m w ε K X : ℤ} (hw : m = 3 * w + ε) (hε : ε * ε = 1)
    (h : m * K = X) : 3 ∣ K - ε * X :=
  ⟨-(ε * w * K), by linear_combination ε * h - ε * K * hw - K * hε⟩

theorem pow_six_dvd {m : ℤ} (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) : 18 ∣ m ^ 6 - 1 := by
  have hr : m % 18 = 1 ∨ m % 18 = 5 ∨ m % 18 = 7 ∨ m % 18 = 11 ∨ m % 18 = 13 ∨ m % 18 = 17 := by
    omega
  have hp : (m % 18) ^ 6 % 18 = m ^ 6 % 18 := (Int.mod_modEq m 18).pow 6
  have : m ^ 6 % 18 = 1 := by
    rw [← hp]
    rcases hr with h | h | h | h | h | h <;> rw [h] <;> norm_num
  omega

theorem ell_spec {m : ℤ} (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (y : ℤ) :
    0 ≤ ell m y ∧ ell m y < 18 ∧ 18 ∣ y + ell m y * m := by
  unfold ell
  refine ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_⟩
  obtain ⟨w, hw⟩ := pow_six_dvd h2 h3
  obtain ⟨v, hv⟩ := dvd_sub_emod (-y * m ^ 5) 18
  exact ⟨-y * w - v * m, by linear_combination (-m) * hv - y * hw⟩

theorem isCoprime_eighteen {m : ℕ} (hm : Nat.Coprime m 6) : IsCoprime (18 : ℤ) m := by
  have h2 := isCoprime_of_coprime_six hm (a := 2) (by norm_num)
  have h3 := isCoprime_of_coprime_six hm (a := 3) (by norm_num)
  have : IsCoprime (m : ℤ) (2 * (3 * 3)) := h2.mul_right (h3.mul_right h3)
  exact this.symm

/-- `18 i = y + ℓ m` for `y = 18 i mod m`. -/
theorem ell_eq {m : ℕ} (hm : Nat.Coprime m 6) {i : ℤ} (hi0 : 0 ≤ i) (hi1 : i < m) :
    18 * i = 18 * i % m + ell m (18 * i % m) * m := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  obtain ⟨l0, l1, hl⟩ := ell_spec h2 h3 (18 * i % m)
  have he := Int.emod_add_ediv_mul (18 * i) m
  have hq0 : 0 ≤ 18 * i / m := Int.ediv_nonneg (by omega) hm0.le
  have hq1 : 18 * i / m < 18 := Int.ediv_lt_of_lt_mul hm0 (by linarith)
  have h18 : (18 : ℤ) ∣ (ell m (18 * i % m) - 18 * i / m) * m := by
    have := dvd_sub hl (dvd_mul_right 18 i)
    convert this using 1
    linear_combination (-1 : ℤ) * he
  have := (isCoprime_eighteen hm).dvd_of_dvd_mul_right h18
  have : ell m (18 * i % m) = 18 * i / m := by omega
  rw [this]
  linarith

/-! ### Omitted tests leave the board -/

/-- An attack along constant `r - c` whose test is omitted has its target off the board. -/
theorem omit_offboard {m : ℕ} (hm : Nat.Coprime m 6) {i i' c t u : ℤ} {a d : ℕ}
    (hd : d = 1 ∨ d = 2) (had : a + d ≤ 2)
    (hi0 : 0 ≤ i) (hi1 : i < m) (hi0' : 0 ≤ i') (hi1' : i' < m) (hc0 : 0 ≤ c) (hc1 : c < 3 * m)
    (hu0 : 0 ≤ u) (hu1 : u < m) (hu : (m : ℤ) ∣ u - 2 * t) (ht : (m : ℤ) ∣ 9 * i + a + c - t)
    (hii : (m : ℤ) ∣ 6 * (i' - i) + d) (hO : Omit m u (18 * i % m) a d) :
    c + 3 * (i' - i) + d < 0 ∨ 3 * m ≤ c + 3 * (i' - i) + d := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  have cop6 : ∀ {z : ℤ}, (m : ℤ) ∣ 6 * z → (m : ℤ) ∣ z := fun hz =>
    dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_six hm (by norm_num)) hz
  have hl := ell_eq hm hi0 hi1
  obtain ⟨l0, l1, -⟩ := ell_spec h2 h3 (18 * i % m)
  obtain ⟨hy0, hy1⟩ := emod_bounds hm0 (18 * i)
  obtain ⟨hj0, hj1⟩ := emod_bounds hm0 c
  have hjc : c % m ≤ c := by
    have := Int.emod_add_ediv_mul c m
    have := Int.ediv_nonneg hc0 hm0.le
    nlinarith
  have hcj : c ≤ c % m + 2 * m := by
    have := Int.emod_add_ediv_mul c m
    have : c / m < 3 := Int.ediv_lt_of_lt_mul hm0 (by linarith)
    have : c / m * m ≤ 2 * m := mul_le_mul_of_nonneg_right (by omega) hm0.le
    linarith
  have hz : (m : ℤ) ∣ 2 * (c % m) - (u - 18 * i % m - 2 * a) := by
    have h1 := dvd_sub_emod c m
    have h2 := dvd_sub_emod (18 * i) m
    convert dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right ht 2) hu)
      (dvd_neg.2 (dvd_mul_of_dvd_right h1 2))) h2 using 1
    ring
  have h2j := dvd_cases hm0 hz (by omega) (by omega)
  unfold Omit at hO
  generalize 18 * i % m = y at *
  generalize ell m y = l at *
  generalize c % m = j at *
  split_ifs at hO with h5
  · obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 6 * k - 1 := ⟨(m + 1) / 6, by omega⟩
    rcases hO with ⟨rfl, hidx, hcolc⟩ | ⟨rfl, hidx, hcolc⟩
    · -- `d = 1`: the source satisfies `i < k`, so `i' - i = m - k`.
      have hik : i < k := by
        rcases hidx with hl2 | ⟨rfl, hy3⟩
        · have : l * m ≤ 2 * m := mul_le_mul_of_nonneg_right hl2 hm0.le
          omega
        · omega
      have hX := eq_of_dvd_pos hm0 (cop6 (show (m : ℤ) ∣ 6 * (i' - i + k) by
        convert dvd_add hii (dvd_refl (m : ℤ)) using 1; push_cast; linear_combination (-1 : ℤ) * hk))
        (by omega) (by omega)
      right
      push_cast
      omega
    · -- `d = 2`: the source satisfies `i < 2k`, so `i' - i = m - 2k`.
      have hik : i < 2 * k := by
        rcases hidx with hl5 | ⟨rfl, hy6⟩
        · have : l * m ≤ 5 * m := mul_le_mul_of_nonneg_right hl5 hm0.le
          omega
        · omega
      have hX := eq_of_dvd_pos hm0 (cop6 (show (m : ℤ) ∣ 6 * (i' - i + 2 * k) by
        convert dvd_add hii (dvd_mul_left (m : ℤ) 2) using 1; push_cast; linear_combination (-2 : ℤ) * hk))
        (by omega) (by omega)
      right
      push_cast
      omega
  · -- `m = 6k + 1` and `d = 1`: the source satisfies `i ≥ m - k`, so `i' - i = k - m`.
    have h61 : (m : ℤ) % 6 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 6 * k + 1 := ⟨(m - 1) / 6, by omega⟩
    obtain ⟨rfl, hidx, hcolc⟩ := hO
    have hik : (m : ℤ) - k ≤ i := by
      rcases hidx with hl16 | ⟨rfl, hy3⟩
      · have : 16 * (m : ℤ) ≤ l * m := mul_le_mul_of_nonneg_right hl16 hm0.le
        omega
      · omega
    have hX := eq_of_dvd_neg hm0 (cop6 (show (m : ℤ) ∣ 6 * (i' - i - k) by
      convert dvd_sub hii (dvd_refl (m : ℤ)) using 1; push_cast; linear_combination hk))
      (by omega) (by omega)
    left
    push_cast
    omega

/-! ### The coloring is proper -/

/-- The main case: rows with `a' = a + d` for `d ∈ {1, 2}`. -/
theorem key {m : ℕ} (hm : Nat.Coprime m 6) {φ : ℤ → ℕ → ℤ} {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u < m)
    (hφ : Valid m u φ) {i i' c c' t K h : ℤ} {a d : ℕ} (hd : d = 1 ∨ d = 2) (had : a + d ≤ 2)
    (hi0 : 0 ≤ i) (hi1 : i < m) (hi0' : 0 ≤ i') (hi1' : i' < m)
    (hc0 : 0 ≤ c) (hc1 : c < 3 * m) (hc0' : 0 ≤ c') (hc1' : c' < 3 * m)
    (hh : h = 0 ∨ h = 1 ∨ h = -1)
    (hslope : c' - c = h * ((3 * i' + (a + d)) - (3 * i + a)))
    (hu : (m : ℤ) ∣ u - 2 * t) (ht : (m : ℤ) ∣ 9 * i + a + c - t)
    (hK : 9 * i' + (a + d) + c' - (9 * i + a + c) = m * K)
    (hcol : 3 ∣ K + φ (18 * i' % m) (a + d) - φ (18 * i % m) a) : False := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  have cop : ∀ {b z : ℤ}, (b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6) → (m : ℤ) ∣ b * z → (m : ℤ) ∣ z :=
    fun hb hz => dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_six hm hb) hz
  obtain ⟨heps, heps2, w, hw⟩ := eps_spec h3
  have h3K := three_dvd_of_mul hw heps2 hK.symm
  obtain ⟨hy0, hy1⟩ := emod_bounds hm0 (18 * i)
  obtain ⟨v, hv⟩ := dvd_sub_emod (18 * i) m
  obtain ⟨T1, T2, T3⟩ := hφ (18 * i % m).toNat (by omega) a (by omega) d (by omega) (by omega) had
  rw [Int.toNat_of_nonneg hy0] at T1 T2 T3
  rcases hh with rfl | rfl | rfl
  · -- A column reaches `y - 2d` and forbids `-εd`.
    have hy' : 18 * i' % m = (18 * i % m - 2 * d) % m :=
      emod_congr ⟨2 * K + v, by linear_combination 2 * hK + hv - 2 * hslope⟩
    rw [hy'] at hcol
    rcases heps with he | he <;> rw [he] at h3K T1 <;> omega
  · -- Constant `r - c` reaches `y - 3d` and forbids `εd`, unless the attack leaves the board.
    have hy' : 18 * i' % m = (18 * i % m - 3 * d) % m :=
      emod_congr (cop (b := 2) (by norm_num)
        ⟨3 * K + 2 * v, by linear_combination 3 * hK + 2 * hv - 3 * hslope⟩)
    have hii : (m : ℤ) ∣ 6 * (i' - i) + d :=
      cop (b := 2) (by norm_num) ⟨K, by linear_combination hK - hslope⟩
    by_cases hO : Omit m u (18 * i % m) a d
    · have := omit_offboard hm hd had hi0 hi1 hi0' hi1' hc0 hc1 hu0 hu1 hu ht hii hO
      omega
    · have := T3 hO
      rw [hy'] at hcol
      rcases heps with he | he <;> rw [he] at h3K this <;> omega
  · -- Constant `r + c` keeps `i` and forbids `0`.
    have hii : (m : ℤ) ∣ 6 * (i' - i) := ⟨K, by linear_combination hK - hslope⟩
    have := eq_of_dvd_of_bounds hi0' hi1' hi0 hi1 (cop (b := 6) (by norm_num) hii)
    subst this
    have hK0 : K = 0 := by
      have : (m : ℤ) * K = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · omega
      · exact h
    subst hK0
    omega

theorem isProper_color {m : ℕ} (hm : Nat.Coprime m 6) {Φ : ℤ → ℤ → ℕ → ℤ}
    (hΦ : ∀ u : ℤ, 0 ≤ u → u < m → Valid m u (Φ u)) : IsProper (3 * m) (color m Φ) := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  have cop : ∀ {b z : ℤ}, IsCoprime (m : ℤ) b → (m : ℤ) ∣ b * z → (m : ℤ) ∣ z :=
    fun hb hz => dvd_of_dvd_mul_left_coprime hb hz
  have c3 := isCoprime_of_coprime_six hm (a := 3) (by norm_num)
  have c4 := isCoprime_of_coprime_six hm (a := 4) (by norm_num)
  have c6 := isCoprime_of_coprime_six hm (a := 6) (by norm_num)
  intro r c r' c' hr hc hr' hc' hatt heq
  simp only [color, Prod.mk.injEq] at heq
  obtain ⟨ht, hh⟩ := heq
  have ht' : num r c % m = num r' c' % m := by
    have h1 := emod_bounds hm0 (num r c)
    have h2 := emod_bounds hm0 (num r' c')
    omega
  rw [← ht'] at hh
  have hhd := Int.ModEq.dvd hh
  have eQ := Int.emod_add_ediv_mul (num r c) m
  have eQ' := Int.emod_add_ediv_mul (num r' c') m
  have htd := dvd_sub_emod (num r c) m
  have htd' := dvd_sub_emod (num r' c') m
  rw [← ht'] at eQ' htd'
  have hu := emod_bounds hm0 (2 * (num r c % m))
  have hud := dvd_sub_emod (2 * (num r c % m)) m
  generalize num r c % m = t at hhd eQ eQ' htd htd' hu hud
  generalize num r c / m = Q at hhd eQ
  generalize num r' c' / m = Q' at hhd eQ'
  unfold num at eQ eQ' htd htd'
  have er : (r : ℤ) = 3 * ((r / 3 : ℕ) : ℤ) + ((r % 3 : ℕ) : ℤ) := by omega
  have er' : (r' : ℤ) = 3 * ((r' / 3 : ℕ) : ℤ) + ((r' % 3 : ℕ) : ℤ) := by omega
  have hi1 : ((r / 3 : ℕ) : ℤ) < m := by omega
  have hi1' : ((r' / 3 : ℕ) : ℤ) < m := by omega
  have hc1 : (c : ℤ) < 3 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 3 * m := by exact_mod_cast hc'
  by_cases hrr : r = r'
  · subst hrr
    refine ⟨rfl, ?_⟩
    have hcc : (c' : ℤ) - c = m * (Q' - Q) := by linarith
    have hlo : -3 < Q' - Q := by
      by_contra hcon
      have : (m : ℤ) * (Q' - Q) ≤ m * (-3) := mul_le_mul_of_nonneg_left (by omega) hm0.le
      linarith
    have hhi : Q' - Q < 3 := by
      by_contra hcon
      have : (m : ℤ) * 3 ≤ m * (Q' - Q) := mul_le_mul_of_nonneg_left (by omega) hm0.le
      linarith
    have : Q' - Q = 0 := by omega
    rw [this, mul_zero] at hcc
    omega
  exfalso
  obtain ⟨h, hh3, hslope⟩ := hatt.exists_slope hrr
  rw [er, er'] at hslope
  have hK : 9 * ((r' / 3 : ℕ) : ℤ) + ((r' % 3 : ℕ) : ℤ) + c' -
      (9 * ((r / 3 : ℕ) : ℤ) + ((r % 3 : ℕ) : ℤ) + c) = m * (Q' - Q) := by
    linarith
  generalize ((r / 3 : ℕ) : ℤ) = i at *
  generalize ((r' / 3 : ℕ) : ℤ) = i' at *
  have hi0 : 0 ≤ i := by omega
  have hi0' : 0 ≤ i' := by omega
  have ha := Nat.mod_lt r (show 0 < 3 by norm_num)
  have ha' := Nat.mod_lt r' (show 0 < 3 by norm_num)
  rcases lt_trichotomy (r % 3) (r' % 3) with hlt | heq3 | hgt
  · obtain ⟨d, hd⟩ : ∃ d, r' % 3 = r % 3 + d := ⟨r' % 3 - r % 3, by omega⟩
    rw [hd] at hslope hK hhd
    push_cast at hslope hK
    have hd12 : d = 1 ∨ d = 2 := by omega
    exact key (a := r % 3) (d := d) (i := i) (i' := i') (c := c) (c' := c') (t := t) (h := h)
      (K := Q' - Q) hm hu.1 hu.2 (hΦ _ hu.1 hu.2) hd12 (by omega) hi0 hi1 hi0' hi1'
      (Nat.cast_nonneg _) hc1 (Nat.cast_nonneg _) hc1' hh3 hslope
      (by convert dvd_neg.2 hud using 1; ring) htd hK (by convert hhd using 1; ring)
  · -- Equal row offsets force equal rows.
    rw [heq3] at hslope hK
    have hii : (m : ℤ) ∣ i' - i := by
      rcases hh3 with rfl | rfl | rfl
      · exact cop (c3.mul_right c3) ⟨Q' - Q, by linear_combination hK - hslope⟩
      · exact cop (c4.mul_right c3) ⟨Q' - Q, by linear_combination hK - hslope⟩
      · exact cop c6 ⟨Q' - Q, by linear_combination hK - hslope⟩
    have := eq_of_dvd_of_bounds hi0' hi1' hi0 hi1 hii
    apply hrr
    have : (r : ℤ) = r' := by rw [er, er', this, heq3]
    exact_mod_cast this
  · obtain ⟨d, hd⟩ : ∃ d, r % 3 = r' % 3 + d := ⟨r % 3 - r' % 3, by omega⟩
    rw [hd] at hslope hK hhd
    push_cast at hslope hK
    have hd12 : d = 1 ∨ d = 2 := by omega
    exact key (a := r' % 3) (d := d) (i := i') (i' := i) (c := c') (c' := c) (t := t) (h := h)
      (K := Q - Q') hm hu.1 hu.2 (hΦ _ hu.1 hu.2) hd12 (by omega) hi0' hi1' hi0
      hi1 (Nat.cast_nonneg _) hc1' (Nat.cast_nonneg _) hc1 hh3 (by linarith)
      (by convert dvd_neg.2 hud using 1; ring) htd' (by linear_combination -hK)
      (by convert dvd_neg.2 hhd using 1; ring)

/-- **Colorings from phase tables.** -/
theorem colorable_of_tables {m : ℕ} (hm : Nat.Coprime m 6) {Φ : ℤ → ℤ → ℕ → ℤ}
    (hΦ : ∀ u : ℤ, 0 ≤ u → u < m → Valid m u (Φ u)) :
    (queenGraph (3 * m)).Colorable (3 * m) := by
  obtain ⟨h2, -⟩ := coprime_six_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  refine ((isProper_color hm hΦ).isQueenColoring_pair ?_ ?_).colorable
  · intro r c _ _
    simp only [color]
    have := emod_bounds hm0 (num r c)
    omega
  · intro r c _ _
    simp only [color]
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

end OddOnce

end QueensChromatic
