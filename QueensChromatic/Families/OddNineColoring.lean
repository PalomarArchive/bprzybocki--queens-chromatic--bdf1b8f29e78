module

public import QueensChromatic.Coverage
public import QueensChromatic.PhaseTest
public import QueensChromatic.ModArith

/-!
# Odd orders `3m`: colorings from phase tables

Let `m ≥ 5` be coprime to ten and write rows as `r = 3i + a` with `0 ≤ a < 3`. Put
`y = 20(i + a) mod m` and `u = (y + 4c) mod m`. Given a phase table `φ_u(y, a)` for each `u`,
put `ŷ = y + m φ_u(y, a)`. The color of `(r, c)` is `(ŷ + 4c) mod 3m`.

`Valid m k₄ k₂₀ u φ` lists the attack tests for one table, for `0 ≤ a < a + d ≤ 2`. The labels
at one index have different phases. A diagonal of constant `r - c` reaches `y' = (y + 5d) mod m`,
and one of constant `r + c` reaches `y' = (y - 20d) mod m`; each forbids the phase difference
`(y + δ - y') / m (mod 3)`. These tests are omitted when `OmitP` and `OmitM` hold, and
`isProper_color` shows that the omitted attacks leave the board. The omission predicates are
stated in terms of the source square: its row index `i = (20⁻¹y - a) mod m` and its column
`j = 4⁻¹(u - y) mod m`, which is the column modulo `m`. The inverses are passed as `k₄, k₂₀`
with `m ∣ 4k₄ - 1` and `m ∣ 20k₂₀ - 1`.
-/

@[expose] public section

namespace QueensChromatic

namespace OddNine

/-- The row index `i = (20⁻¹ y - a) mod m` of the source square. -/
def srcRow (m k20 y : ℤ) (a : ℕ) : ℤ := (k20 * y - a) % m

/-- The column `j = 4⁻¹ (u - y) mod m` of the source square, modulo `m`. -/
def srcCol (m k4 u y : ℤ) : ℤ := (k4 * (u - y)) % m

/-- The omission predicate for the test of constant `r - c`, which only omits tests with
`d = 1`. For `m = 4k + 1` the source has `i ≤ k` and `j ≥ 3k + 2`; for `m = 4k + 3` it has
`i ≥ 3k + 3` and `j ≤ k + 1`. -/
def OmitP (m k4 k20 u y : ℤ) (a d : ℕ) : Prop :=
  d = 1 ∧
    ((m % 4 = 1 ∧ 4 * srcRow m k20 y a < m + 3 ∧ 3 * m + 5 ≤ 4 * srcCol m k4 u y) ∨
      (m % 4 = 3 ∧ 3 * m + 3 ≤ 4 * srcRow m k20 y a ∧ 4 * srcCol m k4 u y < m + 5))

instance (m k4 k20 u y : ℤ) (a d : ℕ) : Decidable (OmitP m k4 k20 u y a d) := by
  unfold OmitP
  infer_instance

/-- The omission predicate for the test of constant `r + c`: `i < 2d` and `j < m - 5d`. -/
def OmitM (m k4 k20 u y : ℤ) (a d : ℕ) : Prop :=
  srcRow m k20 y a < 2 * d ∧ srcCol m k4 u y < m - 5 * d

instance (m k4 k20 u y : ℤ) (a d : ℕ) : Decidable (OmitM m k4 k20 u y a d) := by
  unfold OmitM
  infer_instance

/-- A valid phase table at `(m, u)`. -/
def Valid (m : ℕ) (k4 k20 u : ℤ) (φ : ℤ → ℕ → ℤ) : Prop :=
  ∀ y : ℕ, y < m → ∀ a : ℕ, a < 2 → ∀ d : ℕ, d < 3 → 1 ≤ d → a + d ≤ 2 →
    (φ y (a + d) - φ y a) % 3 ≠ 0 ∧
    (¬OmitP m k4 k20 u y a d →
      (φ (((y : ℤ) + 5 * d) % m) (a + d) - φ y a - ((y : ℤ) + 5 * d) / m) % 3 ≠ 0) ∧
    (¬OmitM m k4 k20 u y a d →
      (φ (((y : ℤ) - 20 * d) % m) (a + d) - φ y a - ((y : ℤ) - 20 * d) / m) % 3 ≠ 0)

/-- The index `y = 20 (i + a) mod m` of row `r = 3 i + a`. -/
def yOf (m r : ℕ) : ℤ := 20 * (((r / 3 : ℕ) : ℤ) + ((r % 3 : ℕ) : ℤ)) % m

/-- The table index `u = (y + 4 c) mod m`. -/
def uOf (m r c : ℕ) : ℤ := (yOf m r + 4 * c) % m

/-- The color of `(r, c)` from the phase tables `Φ u`. -/
def color (m : ℕ) (Φ : ℤ → ℤ → ℕ → ℤ) (r c : ℕ) : ℤ :=
  (yOf m r + m * Φ (uOf m r c) (yOf m r) (r % 3) + 4 * c) % (3 * m)

/-! ### Arithmetic facts -/

theorem coprime_ten_iff {m : ℕ} : Nat.Coprime m 10 ↔ ¬2 ∣ m ∧ ¬5 ∣ m := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.coprime_mul_iff_right,
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd Nat.prime_two),
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd Nat.prime_five)]

theorem coprime_ten_mod {m : ℕ} (h : Nat.Coprime m 10) : (m : ℤ) % 2 = 1 ∧ (m : ℤ) % 5 ≠ 0 := by
  obtain ⟨h2, h5⟩ := coprime_ten_iff.1 h
  omega

theorem isCoprime_of_coprime_ten {m : ℕ} (h : Nat.Coprime m 10) {a : ℤ}
    (ha : a = 4 ∨ a = 5 ∨ a = 20) : IsCoprime (m : ℤ) a := by
  have h2 : Nat.Coprime m 2 := Nat.Coprime.coprime_dvd_right (by norm_num) h
  have h5 : Nat.Coprime m 5 := Nat.Coprime.coprime_dvd_right (by norm_num) h
  have h4 : Nat.Coprime m 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Coprime.pow_right _ h2
  have h20 : Nat.Coprime m 20 := by
    rw [show (20 : ℕ) = 4 * 5 by norm_num]; exact Nat.Coprime.mul_right h4 h5
  rcases ha with rfl | rfl | rfl
  · exact Nat.isCoprime_iff_coprime.2 h4
  · exact Nat.isCoprime_iff_coprime.2 h5
  · exact Nat.isCoprime_iff_coprime.2 h20

/-- `3m` is odd, so it is coprime to the powers of two. -/
theorem isCoprime_three_mul {m : ℕ} (h : Nat.Coprime m 10) {a : ℤ} (ha : a = 2 ∨ a = 4 ∨ a = 8) :
    IsCoprime (3 * (m : ℤ)) a := by
  obtain ⟨h2, -⟩ := coprime_ten_mod h
  have c2 : IsCoprime (3 * (m : ℤ)) 2 := ⟨1, -(3 * (m : ℤ) / 2), by omega⟩
  rcases ha with rfl | rfl | rfl
  · exact c2
  · have := c2.pow_right (n := 2)
    norm_num at this
    exact this
  · have := c2.pow_right (n := 3)
    norm_num at this
    exact this

/-- Inverses of `4` and `20` modulo `m`. -/
theorem exists_inv {m : ℕ} (hm : Nat.Coprime m 10) :
    ∃ k4 k20 : ℤ, (m : ℤ) ∣ 4 * k4 - 1 ∧ (m : ℤ) ∣ 20 * k20 - 1 := by
  obtain ⟨s, k4, h4⟩ := isCoprime_of_coprime_ten hm (a := 4) (by norm_num)
  obtain ⟨t, k20, h20⟩ := isCoprime_of_coprime_ten hm (a := 20) (by norm_num)
  exact ⟨k4, k20, ⟨-s, by linear_combination h4⟩, ⟨-t, by linear_combination h20⟩⟩

/-! ### Omitted tests leave the board -/

theorem srcRow_eq {m k20 i y : ℤ} {a : ℕ} (hk20 : m ∣ 20 * k20 - 1) (hi0 : 0 ≤ i) (hi1 : i < m)
    (hy : m ∣ 20 * (i + a) - y) : srcRow m k20 y a = i := by
  unfold srcRow
  apply emod_eq_of_dvd hi0 hi1
  convert dvd_add (dvd_mul_of_dvd_right hy (-k20)) (dvd_mul_of_dvd_left hk20 (i + a)) using 1
  ring

theorem srcCol_eq {m k4 c u y : ℤ} (hk4 : m ∣ 4 * k4 - 1) (hu : m ∣ u - (y + 4 * c)) :
    srcCol m k4 u y = c % m := by
  unfold srcCol
  apply emod_congr
  convert dvd_add (dvd_mul_of_dvd_right hu k4) (dvd_mul_of_dvd_left hk4 c) using 1
  ring


theorem cop_facts {m : ℕ} (hm : Nat.Coprime m 10) :
    (∀ {z : ℤ}, (m : ℤ) ∣ 4 * z → (m : ℤ) ∣ z) ∧ (∀ {z : ℤ}, (m : ℤ) ∣ 5 * z → (m : ℤ) ∣ z) ∧
      (∀ {z : ℤ}, (m : ℤ) ∣ 20 * z → (m : ℤ) ∣ z) :=
  ⟨fun hz => dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_ten hm (by norm_num)) hz,
    fun hz => dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_ten hm (by norm_num)) hz,
    fun hz => dvd_of_dvd_mul_left_coprime (isCoprime_of_coprime_ten hm (by norm_num)) hz⟩

/-- `c % m ≤ c ≤ c % m + 2m` on the board. -/
theorem col_facts {m c : ℤ} (hm0 : 0 < m) (hc0 : 0 ≤ c) (hc1 : c < 3 * m) :
    c % m ≤ c ∧ c ≤ c % m + 2 * m ∧ m ∣ c - c % m := by
  have he := Int.emod_add_ediv_mul c m
  have h0 := Int.ediv_nonneg hc0 hm0.le
  have h1 : c / m < 3 := Int.ediv_lt_of_lt_mul hm0 (by linarith)
  have : c / m * m ≤ 2 * m := mul_le_mul_of_nonneg_right (by omega) hm0.le
  refine ⟨by nlinarith, by linarith, dvd_sub_emod c m⟩

/-- An attack along constant `r - c` whose test is omitted has its target off the board. -/
theorem offboardP {m : ℕ} (hm : Nat.Coprime m 10) {k4 k20 i i' c u y : ℤ} {a : ℕ}
    (hk4 : (m : ℤ) ∣ 4 * k4 - 1) (hk20 : (m : ℤ) ∣ 20 * k20 - 1) (hi0 : 0 ≤ i) (hi1 : i < m)
    (hi0' : 0 ≤ i') (hi1' : i' < m) (hc0 : 0 ≤ c) (hc1 : c < 3 * m)
    (hy : (m : ℤ) ∣ 20 * (i + a) - y) (hu : (m : ℤ) ∣ u - (y + 4 * c))
    (hii : (m : ℤ) ∣ 20 * (i' - i) + 15) (hO : OmitP m k4 k20 u y a 1) :
    c + (3 * (i' - i) + 1) < 0 ∨ 3 * m ≤ c + (3 * (i' - i) + 1) := by
  obtain ⟨h2, h5⟩ := coprime_ten_mod hm
  have hm0 : (0 : ℤ) < m := by omega
  obtain ⟨cop4, cop5, -⟩ := cop_facts hm
  obtain ⟨hjc, hcj, -⟩ := col_facts hm0 hc0 hc1
  have hii' : (m : ℤ) ∣ 4 * (i' - i) + 3 := cop5 (by convert hii using 1; ring)
  obtain ⟨-, hO⟩ := hO
  rw [srcRow_eq hk20 hi0 hi1 hy, srcCol_eq hk4 hu] at hO
  generalize c % m = j at *
  rcases hO with ⟨h41, hR, hC⟩ | ⟨h43, hR, hC⟩
  · -- `m = 4k + 1`: `i ≤ k`, so `i' - i = 3k`, and `j ≥ 3k + 2`.
    obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 4 * k + 1 := ⟨(m - 1) / 4, by omega⟩
    have hX : i' - i - 3 * k = 0 := zero_of_dvd hm0
      (cop4 (by
        convert dvd_sub hii' (dvd_mul_left (m : ℤ) 3) using 1; linear_combination 3 * hk))
      (by omega) (by omega)
    right
    omega
  · -- `m = 4k + 3`: `i ≥ 3k + 3`, so `i' - i = -3k - 3`, and `j ≤ k + 1`.
    obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 4 * k + 3 := ⟨(m - 3) / 4, by omega⟩
    have hX : i' - i + 3 * k + 3 = 0 := zero_of_dvd hm0
      (cop4 (by
        convert dvd_add hii' (dvd_mul_left (m : ℤ) 3) using 1
        linear_combination (-3 : ℤ) * hk))
      (by omega) (by omega)
    left
    omega

/-- An attack along constant `r + c` whose test is omitted has its target off the board. -/
theorem offboardM {m : ℕ} (hm : Nat.Coprime m 10) (h5 : 5 ≤ m) {k4 k20 i i' c u y : ℤ}
    {a d : ℕ} (hk4 : (m : ℤ) ∣ 4 * k4 - 1) (hk20 : (m : ℤ) ∣ 20 * k20 - 1) (hd : d = 1 ∨ d = 2)
    (hi0 : 0 ≤ i) (hi1 : i < m) (hi0' : 0 ≤ i') (hi1' : i' < m) (hc0 : 0 ≤ c) (hc1 : c < 3 * m)
    (hy : (m : ℤ) ∣ 20 * (i + a) - y) (hu : (m : ℤ) ∣ u - (y + 4 * c))
    (hii : (m : ℤ) ∣ 20 * (i' - i) + 40 * d) (hO : OmitM m k4 k20 u y a d) :
    c - (3 * (i' - i) + d) < 0 ∨ 3 * m ≤ c - (3 * (i' - i) + d) := by
  have hm0 : (0 : ℤ) < m := by omega
  obtain ⟨-, -, cop20⟩ := cop_facts hm
  obtain ⟨-, hcj, -⟩ := col_facts hm0 hc0 hc1
  obtain ⟨hR, hC⟩ := hO
  rw [srcRow_eq hk20 hi0 hi1 hy] at hR
  rw [srcCol_eq hk4 hu] at hC
  -- The source has `i < 2d`, so `i' = i - 2d + m`, and `j < m - 5d`.
  have hi' : i' - i + 2 * d = m := eq_of_dvd_pos hm0 (cop20 (by convert hii using 1; ring))
    (by omega) (by omega)
  left
  omega

/-! ### The coloring is proper -/

/-- The main case: rows with `a' = a + d` for `d ∈ {1, 2}`. -/
theorem key {m : ℕ} (hm : Nat.Coprime m 10) (h5 : 5 ≤ m) {k4 k20 : ℤ}
    (hk4 : (m : ℤ) ∣ 4 * k4 - 1) (hk20 : (m : ℤ) ∣ 20 * k20 - 1) {φ : ℤ → ℕ → ℤ} {u : ℤ}
    (hφ : Valid m k4 k20 u φ) {i i' c c' K h : ℤ} {a d : ℕ}
    (hd : d = 1 ∨ d = 2) (had : a + d ≤ 2) (hi0 : 0 ≤ i) (hi1 : i < m) (hi0' : 0 ≤ i')
    (hi1' : i' < m) (hc0 : 0 ≤ c) (hc1 : c < 3 * m) (hc0' : 0 ≤ c') (hc1' : c' < 3 * m)
    (hh : h = 0 ∨ h = 1 ∨ h = -1)
    (hslope : c' - c = h * ((3 * i' + (a + d)) - (3 * i + a)))
    (hu : (m : ℤ) ∣ u - (20 * (i + a) % m + 4 * c))
    (hK : (20 * (i' + (a + d)) % m + m * φ (20 * (i' + (a + d)) % m) (a + d) + 4 * c') -
      (20 * (i + a) % m + m * φ (20 * (i + a) % m) a + 4 * c) = 3 * m * K) : False := by
  have hm0 : (0 : ℤ) < m := by omega
  obtain ⟨hy0, hy1⟩ := emod_bounds hm0 (20 * (i + a))
  obtain ⟨hy0', hy1'⟩ := emod_bounds hm0 (20 * (i' + (a + d)))
  have ev := Int.emod_add_ediv_mul (20 * (i + a)) m
  have ev' := Int.emod_add_ediv_mul (20 * (i' + (a + d))) m
  have hyd := dvd_sub_emod (20 * (i + a)) m
  obtain ⟨T1, T2, T3⟩ := hφ (20 * (i + a) % m).toNat (by omega) a (by omega) d (by omega)
    (by omega) had
  rw [Int.toNat_of_nonneg hy0] at T1 T2 T3
  have c3m2 := isCoprime_three_mul hm (a := 2) (by norm_num)
  have c3m8 := isCoprime_three_mul hm (a := 8) (by norm_num)
  generalize 20 * (i + a) % m = y at *
  generalize 20 * (i' + (a + d)) % m = y' at *
  generalize 20 * (i + a) / m = v at ev
  generalize 20 * (i' + (a + d)) / m = v' at ev'
  generalize φ y a = p at *
  rcases hh with rfl | rfl | rfl
  · -- A column: `y' = y` and the labels at `y` have equal phases.
    have hyy : y' = y := eq_of_dvd_of_bounds hy0' hy1' hy0 hy1
      ⟨3 * K - (φ y' (a + d) - p), by linear_combination hK - 4 * hslope⟩
    subst hyy
    have : (m : ℤ) * (φ y' (a + d) - p - 3 * K) = 0 := by linear_combination hK - 4 * hslope
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    · exact T1 (by omega)
  · -- Constant `r - c`: `ŷ' - ŷ ≡ 5d (mod 3m)`.
    obtain ⟨K2, hK2⟩ := dvd_of_dvd_mul_left_coprime c3m8
      (show 3 * (m : ℤ) ∣ 8 * ((y' + m * φ y' (a + d)) - (y + m * p) - 5 * d) from
        ⟨φ y' (a + d) - p - v' + v + 5 * K,
          by linear_combination 5 * hK + 3 * ev' - 3 * ev - 20 * hslope⟩)
    have hy' : (y + 5 * d) % m = y' :=
      emod_eq_of_dvd hy0' hy1' ⟨φ y' (a + d) - p - 3 * K2, by linear_combination -hK2⟩
    have ew := Int.emod_add_ediv_mul (y + 5 * d) m
    rw [hy'] at ew T2
    have : (m : ℤ) * (φ y' (a + d) - p - (y + 5 * d) / m - 3 * K2) = 0 := by
      linear_combination hK2 - ew
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    by_cases hO : OmitP m k4 k20 u y a d
    · have hd1 : d = 1 := hO.1
      subst hd1
      have := offboardP hm hk4 hk20 hi0 hi1 hi0' hi1' hc0 hc1 hyd hu
        ⟨3 * K2 - (φ y' (a + 1) - p) + v' - v, by linear_combination hK2 - ev' + ev⟩ hO
      omega
    · exact T2 hO (by omega)
  · -- Constant `r + c`: `ŷ' - ŷ ≡ -20d (mod 3m)`.
    obtain ⟨K2, hK2⟩ := dvd_of_dvd_mul_left_coprime c3m2
      (show 3 * (m : ℤ) ∣ 2 * ((y' + m * φ y' (a + d)) - (y + m * p) + 20 * d) from
        ⟨5 * K - (φ y' (a + d) - p - v' + v),
          by linear_combination 5 * hK - 3 * ev' + 3 * ev - 20 * hslope⟩)
    have hy' : (y - 20 * d) % m = y' :=
      emod_eq_of_dvd hy0' hy1' ⟨φ y' (a + d) - p - 3 * K2, by linear_combination -hK2⟩
    have ew := Int.emod_add_ediv_mul (y - 20 * d) m
    rw [hy'] at ew T3
    have : (m : ℤ) * (φ y' (a + d) - p - (y - 20 * d) / m - 3 * K2) = 0 := by
      linear_combination hK2 - ew
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    by_cases hO : OmitM m k4 k20 u y a d
    · have := offboardM hm h5 hk4 hk20 hd hi0 hi1 hi0' hi1' hc0 hc1 hyd hu
        ⟨3 * K2 - (φ y' (a + d) - p) + v' - v, by linear_combination hK2 - ev' + ev⟩ hO
      omega
    · exact T3 hO (by omega)

/-- Rows with equal offsets `a` and the same color are equal. -/
theorem key0 {m : ℕ} (hm : Nat.Coprime m 10) {φ : ℤ → ℕ → ℤ} {i i' c c' K h : ℤ} {a : ℕ}
    (hi0 : 0 ≤ i) (hi1 : i < m) (hi0' : 0 ≤ i') (hi1' : i' < m)
    (hh : h = 0 ∨ h = 1 ∨ h = -1) (hslope : c' - c = h * ((3 * i' + a) - (3 * i + a)))
    (hK : (20 * (i' + a) % m + m * φ (20 * (i' + a) % m) a + 4 * c') -
      (20 * (i + a) % m + m * φ (20 * (i + a) % m) a + 4 * c) = 3 * m * K) : i = i' := by
  obtain ⟨cop4, -, cop20⟩ := cop_facts hm
  have ev := Int.emod_add_ediv_mul (20 * (i + a)) m
  have ev' := Int.emod_add_ediv_mul (20 * (i' + a)) m
  generalize 20 * (i + a) % m = y at *
  generalize 20 * (i' + a) % m = y' at *
  generalize 20 * (i + a) / m = v at ev
  generalize 20 * (i' + a) / m = v' at ev'
  have hX : (m : ℤ) ∣ (20 + 12 * h) * (i' - i) :=
    ⟨3 * K - (φ y' a - φ y a) + v' - v, by linear_combination hK + ev - ev' - 4 * hslope⟩
  have hii : (m : ℤ) ∣ i' - i := by
    rcases hh with rfl | rfl | rfl
    · exact cop20 (by convert hX using 1; ring)
    · have h1 : (m : ℤ) ∣ 2 * (i' - i) := cop4 (cop4 (by convert hX using 1; ring))
      exact cop4 (by convert dvd_mul_of_dvd_right h1 2 using 1; ring)
    · have h1 : (m : ℤ) ∣ 2 * (i' - i) := cop4 (by convert hX using 1; ring)
      exact cop4 (by convert dvd_mul_of_dvd_right h1 2 using 1; ring)
  exact (eq_of_dvd_of_bounds hi0' hi1' hi0 hi1 hii).symm

theorem isProper_color {m : ℕ} (hm : Nat.Coprime m 10) (h5 : 5 ≤ m) {k4 k20 : ℤ}
    (hk4 : (m : ℤ) ∣ 4 * k4 - 1) (hk20 : (m : ℤ) ∣ 20 * k20 - 1) {Φ : ℤ → ℤ → ℕ → ℤ}
    (hΦ : ∀ u : ℤ, 0 ≤ u → u < m → Valid m k4 k20 u (Φ u)) : IsProper (3 * m) (color m Φ) := by
  have hm0 : (0 : ℤ) < m := by omega
  have c3m4 := isCoprime_three_mul hm (a := 4) (by norm_num)
  intro r c r' c' hr hc hr' hc' hatt heq
  unfold color at heq
  have hd := Int.ModEq.dvd heq
  have hu : uOf m r c = uOf m r' c' := by
    unfold uOf
    apply emod_congr
    obtain ⟨K, hK⟩ := hd
    exact ⟨Φ (uOf m r' c') (yOf m r') (r' % 3) - Φ (uOf m r c) (yOf m r) (r % 3) - 3 * K,
      by linear_combination -hK⟩
  rw [← hu] at hd
  have hu0 : (m : ℤ) ∣ (yOf m r + 4 * c) - uOf m r c := dvd_sub_emod _ _
  have hu' : (m : ℤ) ∣ (yOf m r' + 4 * c') - uOf m r c := by
    rw [hu]; exact dvd_sub_emod _ _
  have hub : 0 ≤ uOf m r c ∧ uOf m r c < m := emod_bounds hm0 _
  generalize uOf m r c = U at hd hu0 hu' hub
  have hc1 : (c : ℤ) < 3 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 3 * m := by exact_mod_cast hc'
  by_cases hrr : r = r'
  · subst hrr
    refine ⟨rfl, ?_⟩
    have : (3 * (m : ℤ)) ∣ 4 * ((c' : ℤ) - c) := by convert hd using 1; ring
    have := eq_of_dvd_of_bounds (by positivity) hc1' (by positivity) hc1
      (dvd_of_dvd_mul_left_coprime c3m4 this)
    exact_mod_cast this.symm
  exfalso
  obtain ⟨h, hh3, hslope⟩ := hatt.exists_slope hrr
  have er : (r : ℤ) = 3 * ((r / 3 : ℕ) : ℤ) + ((r % 3 : ℕ) : ℤ) := by omega
  have er' : (r' : ℤ) = 3 * ((r' / 3 : ℕ) : ℤ) + ((r' % 3 : ℕ) : ℤ) := by omega
  have hi1 : ((r / 3 : ℕ) : ℤ) < m := by omega
  have hi1' : ((r' / 3 : ℕ) : ℤ) < m := by omega
  rw [er, er'] at hslope
  obtain ⟨K, hK⟩ := hd
  unfold yOf at hK hu0 hu'
  have ha := Nat.mod_lt r (show 0 < 3 by norm_num)
  have ha' := Nat.mod_lt r' (show 0 < 3 by norm_num)
  rcases lt_trichotomy (r % 3) (r' % 3) with hlt | heq3 | hgt
  · obtain ⟨d, hd⟩ : ∃ d, r' % 3 = r % 3 + d := ⟨r' % 3 - r % 3, by omega⟩
    rw [hd] at hslope hK
    simp only [Nat.cast_add] at hslope hK
    exact key (a := r % 3) (d := d) (i := ((r / 3 : ℕ) : ℤ)) (i' := ((r' / 3 : ℕ) : ℤ)) (c := c)
      (c' := c') (K := K) (h := h) hm h5 hk4 hk20 (hΦ _ hub.1 hub.2) (by omega) (by omega)
      (by positivity) hi1 (by positivity) hi1' (by positivity) hc1 (by positivity) hc1' hh3
      hslope (by convert dvd_neg.2 hu0 using 1; ring) (by linear_combination hK)
  · -- Equal row offsets force equal rows.
    rw [heq3] at hslope hK
    have := key0 hm (by positivity) hi1 (by positivity) hi1' hh3 hslope hK
    apply hrr
    have : (r : ℤ) = r' := by rw [er, er', this, heq3]
    exact_mod_cast this
  · obtain ⟨d, hd⟩ : ∃ d, r % 3 = r' % 3 + d := ⟨r % 3 - r' % 3, by omega⟩
    rw [hd] at hslope hK
    simp only [Nat.cast_add] at hslope hK
    exact key (a := r' % 3) (d := d) (i := ((r' / 3 : ℕ) : ℤ)) (i' := ((r / 3 : ℕ) : ℤ))
      (c := c') (c' := c) (K := -K) (h := h) hm h5 hk4 hk20 (hΦ _ hub.1 hub.2) (by omega)
      (by omega) (by positivity) hi1' (by positivity) hi1 (by positivity) hc1' (by positivity)
      hc1 hh3 (by linarith) (by convert dvd_neg.2 hu' using 1; ring) (by linear_combination -hK)

theorem color_bounds {m : ℕ} (hm : 0 < m) (Φ : ℤ → ℤ → ℕ → ℤ) (r c : ℕ) :
    0 ≤ color m Φ r c ∧ color m Φ r c < 3 * m :=
  emod_bounds (by omega) _

/-- **Colorings from phase tables.** -/
theorem colorable_of_tables {m : ℕ} (hm : Nat.Coprime m 10) (h5 : 5 ≤ m) {k4 k20 : ℤ}
    (hk4 : (m : ℤ) ∣ 4 * k4 - 1) (hk20 : (m : ℤ) ∣ 20 * k20 - 1) {Φ : ℤ → ℤ → ℕ → ℤ}
    (hΦ : ∀ u : ℤ, 0 ≤ u → u < m → Valid m k4 k20 u (Φ u)) :
    (queenGraph (3 * m)).Colorable (3 * m) := by
  refine ((isProper_color hm h5 hk4 hk20 hΦ).isQueenColoring Int.toNat ?_ ?_).colorable
  · intro r c r' c' _ _ _ _ he
    have h1 := color_bounds (by omega : 0 < m) Φ r c
    have h2 := color_bounds (by omega : 0 < m) Φ r' c'
    generalize color m Φ r c = x at he h1
    generalize color m Φ r' c' = y at he h2
    omega
  · intro r c _ _
    have h1 := color_bounds (by omega : 0 < m) Φ r c
    generalize color m Φ r c = x at h1 ⊢
    omega

end OddNine

end QueensChromatic
