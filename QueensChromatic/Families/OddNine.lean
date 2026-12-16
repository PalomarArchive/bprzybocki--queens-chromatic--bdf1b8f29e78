module

public import QueensChromatic.Families.OddNineColoring

/-!
# The four-pattern construction for odd orders `3m`

Let `m` be odd and prime to five, and let `k = ⌊m/4⌋`. By `OddNine.colorable_of_tables` it
suffices to give a valid phase table at every `u`.

*Patterns.* A pattern is a bi-infinite word `ψ` over the six permutations of the phases `{0, 1, 2}`.
It is periodic with period 5 on the negative positions and from position `L` on, with a transition
`[0, L)` between. Placed at `y₀`, it gives the table whose index `y ≡ y₀ + 5J (mod m)`,
`0 ≤ J < m`, holds `ψ_J + ⌊(y₀ + 5J)/m⌋`. The attack tests of `Valid` become tests between
`ψ_J` and `ψ_{J+d}` or `ψ_{J-4d}` (`Tests`). When the index wraps around `m`, the quotient changes
by `±5`, and the tests become tests across the seam, which holds when `ψ_{m-s} = ψ_{-s} + 1` for
`1 ≤ s ≤ 8`. The `+1` tests from the sources `J = 0` and `J = 4b` are omitted.

*Placement.* With `x ∈ [1, k - b]` and `z ∈ [3k + 2 + 5b, 4k]` for `m = 4k + 1`, or
`x ∈ [3k + 4, 4k + 2 - b]` and `z ∈ [5b, k + 1]` for `m = 4k + 3`, where `5x + z ≡ 4⁻¹u`, the
placement `y₀ = 20x` satisfies `OmitP` at the omitted sources. Such `x, z` exist when
`k ≥ 5b + 6`.

*Data.* There is one pattern for each residue of `m` modulo 5, with `b = 0, 4, 1, 0` for
`m ≡ 1, 2, 3, 4`. Its tests are periodic beyond position `L + 13` and its seam depends only on
`m mod 5`, so a finite check (`PatOK`) covers every `m ≥ L + 8`.
-/

@[expose] public section

namespace QueensChromatic

namespace OddNine

/-! ### Tables from patterns -/

/-- The tests of a pattern `ψ` at position `n`, for `0 ≤ a < a + d ≤ 2`: the labels at `n` have
different phases, `ψ_n(a + d) ≠ ψ_{n-d}(a)` unless `d = 1` and the source `n - 1` is `0` or `4b`,
and `ψ_{n-4d}(a + d) ≠ ψ_n(a)`, all modulo 3. -/
def Tests (ψ : ℤ → ℕ → ℤ) (b : ℕ) (n : ℤ) : Prop :=
  ∀ a : ℕ, a < 2 → ∀ d : ℕ, d < 3 → 1 ≤ d → a + d ≤ 2 →
    (ψ n (a + d) - ψ n a) % 3 ≠ 0 ∧
    (¬(d = 1 ∧ (n - 1 = 0 ∨ n - 1 = 4 * b)) → (ψ n (a + d) - ψ (n - d) a) % 3 ≠ 0) ∧
    (ψ (n - 4 * d) (a + d) - ψ n a) % 3 ≠ 0

set_option synthInstance.maxSize 1024 in
instance (ψ : ℤ → ℕ → ℤ) (b : ℕ) (n : ℤ) : Decidable (Tests ψ b n) := by
  unfold Tests
  infer_instance

/-- The position `J = 5⁻¹ (y - y₀) mod m` of index `y`, using `5⁻¹ = 4 k₂₀`. -/
def idx (m : ℕ) (k20 y0 y : ℤ) : ℤ := (4 * k20 * (y - y0)) % m

/-- The table of the pattern `ψ` placed at `y₀`: index `y = (y₀ + 5J) mod m` holds
`ψ_J + ⌊(y₀ + 5J) / m⌋`. -/
def table (m : ℕ) (k20 y0 : ℤ) (ψ : ℤ → ℕ → ℤ) (y : ℤ) (a : ℕ) : ℤ :=
  ψ (idx m k20 y0 y) a + (y0 + 5 * idx m k20 y0 y) / m

theorem idx_bounds {m : ℕ} (hm0 : (0 : ℤ) < m) (k20 y0 y : ℤ) :
    0 ≤ idx m k20 y0 y ∧ idx m k20 y0 y < m :=
  emod_bounds hm0 _

theorem idx_spec {m : ℕ} {k20 : ℤ} (hk20 : (m : ℤ) ∣ 20 * k20 - 1) (y0 : ℤ) {y : ℤ}
    (hy0 : 0 ≤ y) (hy1 : y < m) : (y0 + 5 * idx m k20 y0 y) % m = y := by
  apply emod_eq_of_dvd hy0 hy1
  unfold idx
  convert dvd_sub (dvd_mul_of_dvd_left hk20 (y - y0))
    (dvd_mul_of_dvd_right (dvd_sub_emod (4 * k20 * (y - y0)) m) 5) using 1
  ring

/-- Moving from `y` to `(y + 5e) mod m` moves the position from `J` to `J + e - σm`, and the
quotient by `-5σ` relative to `(y + 5e) / m`. -/
theorem table_shift {m : ℕ} (hm0 : (0 : ℤ) < m) {k20 : ℤ} (hk20 : (m : ℤ) ∣ 20 * k20 - 1)
    (y0 : ℤ) (ψ : ℤ → ℕ → ℤ) {y e σ : ℤ} {a b : ℕ} (hy0 : 0 ≤ y) (hy1 : y < m)
    (h0 : 0 ≤ idx m k20 y0 y + e - σ * m) (h1 : idx m k20 y0 y + e - σ * m < m) :
    table m k20 y0 ψ ((y + 5 * e) % m) b - table m k20 y0 ψ y a - (y + 5 * e) / m =
      ψ (idx m k20 y0 y + e - σ * m) b - ψ (idx m k20 y0 y) a - 5 * σ := by
  have hJ : idx m k20 y0 ((y + 5 * e) % m) = idx m k20 y0 y + e - σ * m := by
    refine emod_eq_of_dvd h0 h1 ?_
    unfold idx
    convert dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_right (dvd_sub_emod (y + 5 * e) m) (-4 * k20))
      (dvd_sub_emod (4 * k20 * (y - y0)) m)) (dvd_mul_of_dvd_left hk20 e))
      (dvd_mul_left (m : ℤ) σ) using 1
    ring
  have eY := Int.emod_add_ediv_mul (y0 + 5 * idx m k20 y0 y) m
  rw [idx_spec hk20 y0 hy0 hy1] at eY
  have ew := Int.emod_add_ediv_mul (y + 5 * e) m
  have hw := emod_bounds hm0 (y + 5 * e)
  have hq := (divmod_eq hm0 (a := y0 + 5 * (idx m k20 y0 y + e - σ * m))
    (q := (y + 5 * e) / m + (y0 + 5 * idx m k20 y0 y) / m - 5 * σ)
    (by linear_combination -ew - eY) hw.1 hw.2).1
  unfold table
  rw [hJ, hq]
  ring

/-- **Tables from patterns.** If the tests hold at every position `n ≥ 0`, the seam holds, and
the omitted sources `0` and `4b` satisfy `OmitP`, the table is valid. -/
theorem valid_table {m : ℕ} (h8 : 8 ≤ m) {k4 k20 u y0 : ℤ} (hk20 : (m : ℤ) ∣ 20 * k20 - 1)
    {ψ : ℤ → ℕ → ℤ} {b : ℕ} (hL : ∀ n : ℤ, 0 ≤ n → Tests ψ b n)
    (hS : ∀ s : ℤ, 1 ≤ s → s ≤ 8 → ∀ a : ℕ, a < 3 → (ψ (m - s) a - ψ (-s) a - 1) % 3 = 0)
    (hO : ∀ J : ℤ, (J = 0 ∨ J = 4 * b) → ∀ a : ℕ, a < 2 →
      OmitP m k4 k20 u ((y0 + 5 * J) % m) a 1) :
    Valid m k4 k20 u (table m k20 y0 ψ) := by
  have hm0 : (0 : ℤ) < m := by omega
  intro y hy a ha d hd3 hd1 had
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hy1 : (y : ℤ) < m := by exact_mod_cast hy
  have hJ := idx_bounds hm0 k20 y0 y
  have hs := idx_spec hk20 y0 hy0 hy1
  obtain ⟨T1, -, T3⟩ := hL _ hJ.1 a ha d hd3 hd1 had
  refine ⟨by simpa only [table, add_sub_add_right_eq_sub] using T1, fun hnO => ?_, fun _ => ?_⟩
  · rcases lt_or_ge (idx m k20 y0 y + d) m with hw | hw
    · -- The target is at `J + d`.
      rw [table_shift hm0 hk20 y0 ψ (e := d) (σ := 0) hy0 hy1 (by omega) (by omega),
        show idx m k20 y0 y + d - 0 * m = idx m k20 y0 y + d by ring]
      obtain ⟨-, T2, -⟩ := hL (idx m k20 y0 y + d) (by omega) a ha d hd3 hd1 had
      have T2 := T2 fun ⟨hd, hJ'⟩ => hnO (by
        subst hd
        have := hO (idx m k20 y0 y) (by omega) a ha
        rwa [hs] at this)
      rw [show idx m k20 y0 y + d - d = idx m k20 y0 y by ring] at T2
      omega
    · -- The target wraps around to `J + d - m`, and the seam relates `ψ_J` to `ψ_{J - m}`.
      rw [table_shift hm0 hk20 y0 ψ (e := d) (σ := 1) hy0 hy1 (by omega) (by omega)]
      obtain ⟨-, T2, -⟩ := hL (idx m k20 y0 y + d - 1 * m) (by omega) a ha d hd3 hd1 had
      have T2 := T2 (by omega)
      have hS' := hS (m - idx m k20 y0 y) (by omega) (by omega) a (by omega)
      rw [show (m : ℤ) - (m - idx m k20 y0 y) = idx m k20 y0 y by ring,
        show -((m : ℤ) - idx m k20 y0 y) = idx m k20 y0 y + d - 1 * m - d by ring] at hS'
      omega
  · rw [show (y : ℤ) - 20 * d = y + 5 * (-4 * d) by ring]
    rcases le_or_gt (4 * (d : ℤ)) (idx m k20 y0 y) with hw | hw
    · -- The target is at `J - 4d`.
      rw [table_shift hm0 hk20 y0 ψ (e := -4 * d) (σ := 0) hy0 hy1 (by omega) (by omega),
        show idx m k20 y0 y + -4 * (d : ℤ) - 0 * m = idx m k20 y0 y - 4 * d by ring]
      omega
    · -- The target wraps around to `J - 4d + m`.
      rw [table_shift hm0 hk20 y0 ψ (e := -4 * d) (σ := -1) hy0 hy1 (by omega) (by omega)]
      have hS' := hS (4 * d - idx m k20 y0 y) (by omega) (by omega) (a + d) (by omega)
      rw [show (m : ℤ) - (4 * d - idx m k20 y0 y) = idx m k20 y0 y + -4 * d - -1 * m by ring,
        show -(4 * (d : ℤ) - idx m k20 y0 y) = idx m k20 y0 y - 4 * d by ring] at hS'
      omega

/-! ### Placement -/

/-- A residue modulo `m` is `5x + z` with `x ∈ [x₀, x₀ + X]` and `z ∈ [z₀, z₀ + Z]` when
`Z ≥ 4` and `m ≤ 5X + Z + 1`. -/
theorem exists_place {m T xlo X zlo Z : ℤ} (hX : 0 ≤ X) (hZ : 4 ≤ Z) (hm0 : 0 < m)
    (hcov : m ≤ 5 * X + Z + 1) :
    ∃ x z : ℤ, xlo ≤ x ∧ x ≤ xlo + X ∧ zlo ≤ z ∧ z ≤ zlo + Z ∧ m ∣ T - 5 * x - z := by
  have hd := dvd_sub_emod (T - 5 * xlo - zlo) m
  have hw := emod_bounds hm0 (T - 5 * xlo - zlo)
  generalize (T - 5 * xlo - zlo) % m = w at hd hw
  refine ⟨xlo + min (w / 5) X, zlo + w - 5 * min (w / 5) X, by omega, by omega, by omega,
    by omega, ?_⟩
  convert hd using 1
  ring

theorem srcRow_place {m k20 x b' : ℤ} {a : ℕ} (hk20 : m ∣ 20 * k20 - 1) (h0 : 0 ≤ x + b' - a)
    (h1 : x + b' - a < m) : srcRow m k20 ((20 * x + 20 * b') % m) a = x + b' - a := by
  unfold srcRow
  apply emod_eq_of_dvd h0 h1
  convert dvd_add (dvd_mul_of_dvd_right (dvd_sub_emod (20 * x + 20 * b') m) (-k20))
    (dvd_mul_of_dvd_left hk20 (x + b')) using 1
  ring

theorem srcCol_place {m k4 u x z b' : ℤ} (hk4 : m ∣ 4 * k4 - 1) (hxz : m ∣ k4 * u - 5 * x - z)
    (h0 : 0 ≤ z - 5 * b') (h1 : z - 5 * b' < m) :
    srcCol m k4 u ((20 * x + 20 * b') % m) = z - 5 * b' := by
  unfold srcCol
  apply emod_eq_of_dvd h0 h1
  convert dvd_sub (dvd_add hxz (dvd_mul_of_dvd_right (dvd_sub_emod (20 * x + 20 * b') m) k4))
    (dvd_mul_of_dvd_left hk4 (5 * x + 5 * b')) using 1
  ring

/-- **Placement.** For every `u` there is `y₀` such that the omitted sources `0` and `4b`
satisfy `OmitP`, when `⌊m/4⌋ ≥ 5b + 6`. -/
theorem placement {m : ℕ} {k4 k20 : ℤ} (hm2 : m % 2 = 1) (hk4 : (m : ℤ) ∣ 4 * k4 - 1)
    (hk20 : (m : ℤ) ∣ 20 * k20 - 1) {b : ℕ} (hb : 5 * b + 6 ≤ m / 4) (u : ℤ) :
    ∃ y0 : ℤ, ∀ J : ℤ, (J = 0 ∨ J = 4 * b) → ∀ a : ℕ, a < 2 →
      OmitP m k4 k20 u ((y0 + 5 * J) % m) a 1 := by
  have hm0 : (0 : ℤ) < m := by omega
  -- With `y₀ = 20x` and `J = 4b'`, the source is row `x + b' - a` and column `z - 5b'`.
  suffices H : ∃ x z : ℤ, (m : ℤ) ∣ k4 * u - 5 * x - z ∧ ∀ b' : ℤ, (b' = 0 ∨ b' = b) →
      ∀ a : ℕ, a < 2 → 0 ≤ x + b' - a ∧ x + b' - a < m ∧ 0 ≤ z - 5 * b' ∧ z - 5 * b' < m ∧
        (((m : ℤ) % 4 = 1 ∧ 4 * (x + b' - a) < m + 3 ∧ 3 * m + 5 ≤ 4 * (z - 5 * b')) ∨
          ((m : ℤ) % 4 = 3 ∧ 3 * m + 3 ≤ 4 * (x + b' - a) ∧ 4 * (z - 5 * b') < m + 5)) by
    obtain ⟨x, z, hxz, H⟩ := H
    refine ⟨20 * x, fun J hJ a ha => ?_⟩
    obtain ⟨b', hb', hJb⟩ : ∃ b' : ℤ, (b' = 0 ∨ b' = b) ∧ 20 * x + 5 * J = 20 * x + 20 * b' :=
      hJ.elim (fun h => ⟨0, Or.inl rfl, by rw [h]; ring⟩)
        (fun h => ⟨b, Or.inr rfl, by rw [h]; ring⟩)
    obtain ⟨h0, h1, h2, h3, h4⟩ := H b' hb' a ha
    unfold OmitP
    rw [hJb, srcRow_place hk20 h0 h1, srcCol_place hk4 hxz h2 h3]
    exact ⟨rfl, h4⟩
  rcases (by omega : (m : ℤ) % 4 = 1 ∨ (m : ℤ) % 4 = 3) with h4 | h4
  · obtain ⟨x, z, hx0, hx1, hz0, hz1, hxz⟩ := exists_place (T := k4 * u) (xlo := 1)
      (X := m / 4 - b - 1) (zlo := 3 * (m / 4) + 2 + 5 * b) (Z := m / 4 - 2 - 5 * b)
      (by omega) (by omega) hm0 (by omega)
    exact ⟨x, z, hxz, fun b' hb' a ha => by omega⟩
  · obtain ⟨x, z, hx0, hx1, hz0, hz1, hxz⟩ := exists_place (T := k4 * u)
      (xlo := 3 * (m / 4) + 4) (X := m / 4 - 2 - b) (zlo := 5 * b) (Z := m / 4 + 1 - 5 * b)
      (by omega) (by omega) hm0 (by omega)
    exact ⟨x, z, hxz, fun b' hb' a ha => by omega⟩

/-! ### The patterns -/

/-- A bi-infinite pattern of digits `0, …, 5`. The word `pre` repeats on the negative positions,
ending at `-1`; `tr` occupies `[0, L)`; and `suf` repeats from `L` on. The `+1` tests from the
sources `0` and `4b` are omitted, and `M` is a reference order for the seam. -/
structure Pat where
  pre : List ℕ
  tr : List ℕ
  suf : List ℕ
  b : ℕ
  M : ℕ

/-- The digit at position `j`. -/
def Pat.digit (p : Pat) (j : ℤ) : ℕ :=
  if j < 0 then p.pre.getD (j % 5).toNat 0
  else if j < p.tr.length then p.tr.getD j.toNat 0
  else p.suf.getD ((j - p.tr.length) % 5).toNat 0

/-- The digits `0, …, 5` stand for the permutations `012, 021, 102, 120, 201, 210`. -/
def perm (d a : ℕ) : ℕ :=
  (([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List ℕ)).getD d
    []).getD a 0

/-- The phase of label `a` at position `j`. -/
def Pat.B (p : Pat) (j : ℤ) (a : ℕ) : ℤ := perm (p.digit j) a

/-- The finite check of a pattern: the tests at the positions `n < L + 13`, and the seam
`ψ_{M-s} = ψ_{-s} + 1` for `1 ≤ s ≤ 8`. -/
def PatOK (p : Pat) : Prop :=
  4 * p.b < p.tr.length ∧ p.tr.length + 8 ≤ p.M ∧
    (∀ n : ℕ, n < p.tr.length + 13 → Tests p.B p.b n) ∧
    ∀ s : ℕ, s < 8 → ∀ a : ℕ, a < 3 →
      (p.B ((p.M : ℤ) - (s + 1)) a - p.B (-((s : ℤ) + 1)) a - 1) % 3 = 0

instance (p : Pat) : Decidable (PatOK p) := by
  unfold PatOK
  infer_instance

/-- Positions `j, j' ≥ L` that agree modulo 5 have the same digit. -/
theorem digit_suf (p : Pat) {j j' : ℤ} (hj : (p.tr.length : ℤ) ≤ j)
    (hj' : (p.tr.length : ℤ) ≤ j') (h : j % 5 = j' % 5) : p.digit j = p.digit j' := by
  have h1 : ¬j < 0 := by omega
  have h2 : ¬j < p.tr.length := by omega
  have h1' : ¬j' < 0 := by omega
  have h2' : ¬j' < p.tr.length := by omega
  unfold Pat.digit
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2',
    show (j - p.tr.length) % 5 = (j' - p.tr.length) % 5 by omega]

/-- The tests at `n` only read the digits at `n - 8, …, n`. -/
theorem tests_transfer {p : Pat} {n n' : ℤ}
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ 8 → p.digit (n - k) = p.digit (n' - k))
    (ho : ¬(n' - 1 = 0 ∨ n' - 1 = 4 * p.b)) (ht : Tests p.B p.b n') : Tests p.B p.b n := by
  intro a ha d hd3 hd1 had
  obtain ⟨T1, T2, T3⟩ := ht a ha d hd3 hd1 had
  have e0 := h 0 le_rfl (by norm_num)
  have e1 := h d (by omega) (by omega)
  have e2 := h (4 * d) (by omega) (by omega)
  simp only [sub_zero] at e0
  unfold Pat.B at T1 T2 T3 ⊢
  rw [e0, e1, e2]
  exact ⟨T1, fun _ => T2 fun hc => ho hc.2, T3⟩

theorem tests_all {p : Pat} (hp : PatOK p) {n : ℤ} (hn : 0 ≤ n) : Tests p.B p.b n := by
  obtain ⟨hb, -, hloc, -⟩ := hp
  by_cases hn1 : n < p.tr.length + 13
  · have := hloc n.toNat (by omega)
    rwa [Int.toNat_of_nonneg hn] at this
  · -- Reduce `n` modulo 5 into `[L + 8, L + 13)`.
    have h0 : (0 : ℤ) ≤ (n - p.tr.length - 8) % 5 + 8 + p.tr.length := by omega
    have := hloc ((n - p.tr.length - 8) % 5 + 8 + p.tr.length).toNat (by omega)
    rw [Int.toNat_of_nonneg h0] at this
    exact tests_transfer (fun k hk0 hk8 => digit_suf p (by omega) (by omega) (by omega))
      (by omega) this

theorem seam {p : Pat} (hp : PatOK p) {m : ℕ} (hmM : m % 5 = p.M % 5)
    (hmL : p.tr.length + 8 ≤ m) {s : ℤ} (hs1 : 1 ≤ s) (hs8 : s ≤ 8) {a : ℕ} (ha : a < 3) :
    (p.B (m - s) a - p.B (-s) a - 1) % 3 = 0 := by
  obtain ⟨-, hM, -, hseam⟩ := hp
  have := hseam (s - 1).toNat (by omega) a ha
  rw [show (((s - 1).toNat : ℕ) : ℤ) + 1 = s by omega] at this
  have e : p.digit (m - s) = p.digit (p.M - s) := digit_suf p (by omega) (by omega) (by omega)
  unfold Pat.B at this ⊢
  rw [e]
  exact this

/-- **Colorings from a pattern.** -/
theorem colorable_of_pat {p : Pat} (hp : PatOK p) {m : ℕ} (hm : Nat.Coprime m 10)
    (hmM : m % 5 = p.M % 5) (hmL : p.tr.length + 8 ≤ m) (hb : 5 * p.b + 6 ≤ m / 4) :
    (queenGraph (3 * m)).Colorable (3 * m) := by
  obtain ⟨k4, k20, hk4, hk20⟩ := exists_inv hm
  have hm2 : m % 2 = 1 := by have := coprime_ten_mod hm; omega
  choose Y hY using placement hm2 hk4 hk20 hb
  exact colorable_of_tables hm (by omega) hk4 hk20 (Φ := fun u => table m k20 (Y u) p.B)
    fun u _ _ => valid_table (by omega) hk20 (fun n hn => tests_all hp hn)
      (fun s h1 h8 a ha => seam hp hmM hmL h1 h8 ha) (hY u)

/-- The pattern for `m ≡ 1 (mod 5)`. -/
def pat1 : Pat where
  pre := [1, 3, 4, 0, 3]
  tr := [1, 2, 4, 0, 3, 4, 2, 4, 0]
  suf := [3, 4, 2, 4, 0]
  b := 0
  M := 21

/-- The pattern for `m ≡ 2 (mod 5)`. -/
def pat2 : Pat where
  pre := [0, 5, 2, 1, 5]
  tr := [0, 4, 2, 1, 5, 2, 4, 2, 1, 5, 2, 4, 2, 1, 5, 2, 4, 3, 1, 5, 2, 1, 3, 1, 5]
  suf := [2, 1, 3, 1, 5]
  b := 4
  M := 37

/-- The pattern for `m ≡ 3 (mod 5)`. -/
def pat3 : Pat where
  pre := [0, 5, 0, 3, 4]
  tr := [0, 4, 0, 3, 4, 3, 4, 0, 3, 1, 3, 4, 0]
  suf := [3, 1, 3, 4, 0]
  b := 1
  M := 23

/-- The pattern for `m ≡ 4 (mod 5)`. -/
def pat4 : Pat where
  pre := [1, 3, 1, 5, 2]
  tr := [1, 2, 1, 5, 2, 4, 2, 1, 5]
  suf := [2, 4, 2, 1, 5]
  b := 0
  M := 19

theorem pat1_ok : PatOK pat1 := by decide +kernel
theorem pat2_ok : PatOK pat2 := by decide +kernel
theorem pat3_ok : PatOK pat3 := by decide +kernel
theorem pat4_ok : PatOK pat4 := by decide +kernel

end OddNine

/-- **Odd orders `3m`, `m` odd and prime to five**, from the four patterns. -/
theorem colorable_oddNine {m : ℕ} (h : OddNineHyp m) :
    (queenGraph (3 * m)).Colorable (3 * m) := by
  obtain ⟨h2, h5, h24, h3, h2'⟩ := h
  have hm : Nat.Coprime m 10 := OddNine.coprime_ten_iff.2 ⟨by omega, by omega⟩
  rcases (by omega : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with r | r | r | r
  · exact OddNine.colorable_of_pat OddNine.pat1_ok hm (by show m % 5 = 21 % 5; omega)
      (by show 9 + 8 ≤ m; omega) (by show 5 * 0 + 6 ≤ m / 4; omega)
  · exact OddNine.colorable_of_pat OddNine.pat2_ok hm (by show m % 5 = 37 % 5; omega)
      (by show 25 + 8 ≤ m; omega) (by show 5 * 4 + 6 ≤ m / 4; omega)
  · exact OddNine.colorable_of_pat OddNine.pat3_ok hm (by show m % 5 = 23 % 5; omega)
      (by show 13 + 8 ≤ m; omega) (by show 5 * 1 + 6 ≤ m / 4; omega)
  · exact OddNine.colorable_of_pat OddNine.pat4_ok hm (by show m % 5 = 19 % 5; omega)
      (by show 9 + 8 ≤ m; omega) (by show 5 * 0 + 6 ≤ m / 4; omega)

end QueensChromatic
