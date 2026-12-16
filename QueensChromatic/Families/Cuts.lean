module

public import QueensChromatic.Coverage
public import QueensChromatic.ModArith
public import QueensChromatic.PhaseTest

/-!
# Cut constructions for multiples of six

Let `n = 6m`. A `Cut.Template` gives a coefficient `A > 6`, a row multiplier `R`, offsets `q_p`
and levels `M_p` for the six row types `p`, a phase pattern `F(s, p)` of period `P` in `s`, and
the cut range `[β₀, m / 6 - c₁]`. Label row `r` by `(y, p)` with
`r ≡ 6y - R q_p - m M_p (mod 6m)`. Put `t = (A y + c) mod m` and choose a cut `β` in the range
with `(t - A β) mod m ∈ [m - A, m - 1]`. With `s = (y - β) mod m`, the color of `(r, c)` is
`(A (β + s) + c + m F(s, p)) mod 6m`.

`Cut.Template.colorable` shows that this is a proper coloring for every `m ≥ m_*` in the
template's residue class with `gcd(m, A (A - 6) (A + 6)) = 1`, given the finite check
`Cut.Template.Valid`. The check does not depend on `m`. The seven parameter rows are checked by
`decide`.
-/

@[expose] public section

namespace QueensChromatic

namespace Cut

/-- A parameter row of the cut construction. -/
structure Template where
  /-- The coefficient `A`. -/
  A : ℕ
  /-- The row multiplier `R`. -/
  R : ℕ
  /-- `R / (A + 6)`. -/
  Dp : ℕ
  /-- `R / (A - 6)`. -/
  Dm : ℕ
  /-- The offsets `q_p`. -/
  q : ℕ → ℤ
  /-- The levels `M_p`. -/
  M : ℕ → ℤ
  /-- The period of the phase pattern. -/
  P : ℕ
  /-- The phase pattern, `F (s mod P) p`. -/
  F : ℕ → ℕ → ℤ
  /-- The row type of a row `r`, as a function of `r mod 6`. -/
  pinv : ℕ → ℕ
  /-- The least cut. -/
  β0 : ℕ
  /-- The greatest cut is `m / 6 - c1`. -/
  c1 : ℕ
  /-- The least `m`. -/
  mstar : ℕ
  /-- The residue of `m` modulo `6`. -/
  ρ6 : ℕ
  /-- The residue of `m` modulo `P`. -/
  ρP : ℕ

namespace Template

variable (T : Template)

/-- The phase `F(s, p)`. -/
def phase (s : ℤ) (p : ℕ) : ℤ := T.F (s % T.P).toNat p

/-- `D_h = h R / (A + 6 h)`. -/
def D (h : ℤ) : ℤ := if h = 1 then (T.Dp : ℤ) else -(T.Dm : ℤ)

/-- The index offset `δ = D_h (q_{p'} - q_p)` of a diagonal attack. -/
def delta (h : ℤ) (p p' : ℕ) : ℤ := T.D h * (T.q p' - T.q p)

/-- The diagonal check away from the cut: equal colors never occur without a wrap. -/
def NoWrapCheck (h : ℤ) (p p' : ℕ) : Prop :=
  ∀ s < T.P, (T.phase ((s : ℤ) + T.delta h p p') p' - T.phase s p - h * (T.M p' - T.M p)) % 6 ≠ 0

/-- The diagonal check at the cut: a collision across the cut has its source and target off the
board. -/
def WrapCheck (h : ℤ) (p p' : ℕ) : Prop :=
  ∀ u < (T.delta h p p').toNat,
    (T.phase (T.delta h p p' - ((u : ℤ) + 1)) p' - T.phase ((T.ρP : ℤ) - ((u : ℤ) + 1)) p -
        T.A - h * (T.M p' - T.M p)) % 6 = 0 →
      (if h = 1 then T.M p = 1 ∧ T.M p' = 0 else T.M p = 0 ∧ T.M p' = 1) ∧ u + 1 ≤ T.β0 ∧
      (if h = 1 then (T.A : ℤ) * T.delta h p p' else 0) ≤
        6 * ((T.β0 : ℤ) - ((u : ℤ) + 1)) - T.R * T.q p ∧
      1 + (if h = 1 then 0 else (T.A : ℤ) * T.delta h p p') ≤
        T.ρ6 + 6 * ((T.c1 : ℤ) + ((u : ℤ) + 1)) + T.R * T.q p

instance (h : ℤ) (p p' : ℕ) : Decidable (T.NoWrapCheck h p p') := by
  unfold NoWrapCheck
  infer_instance

instance (h : ℤ) (p p' : ℕ) : Decidable (T.WrapCheck h p p') := by
  unfold WrapCheck
  infer_instance

/-- The diagonal checks for slope `h`, for each pair of distinct row types with `δ ≥ 0`. -/
def DiagCheck (h : ℤ) : Prop :=
  ∀ p < 6, ∀ p' < 6, p ≠ p' → 0 ≤ T.delta h p p' → T.NoWrapCheck h p p' ∧ T.WrapCheck h p p'

instance (h : ℤ) : Decidable (T.DiagCheck h) := by
  unfold DiagCheck
  infer_instance

/-- The finite check for a template. -/
def Valid : Prop :=
  6 < T.A ∧ 0 < T.P ∧ T.ρP < T.P ∧ 0 < T.mstar ∧
  ((T.A : ℤ) + 6) * T.Dp = T.R ∧ ((T.A : ℤ) - 6) * T.Dm = T.R ∧
  (∀ x < 6, T.pinv x < 6 ∧ ((x : ℤ) + T.R * T.q (T.pinv x) + T.ρ6 * T.M (T.pinv x)) % 6 = 0) ∧
  (∀ s < T.P, ∀ p < 6, 0 ≤ T.F s p ∧ T.F s p < 6) ∧
  (∀ s < T.P, ∀ p < 6, ∀ p' < 6, T.F s p = T.F s p' → p = p') ∧
  (∀ p < 6, ∀ p' < 6,
    (T.A : ℤ) * T.delta 1 p p' < T.mstar ∧ (T.A : ℤ) * T.delta (-1) p p' < T.mstar) ∧
  T.DiagCheck 1 ∧ T.DiagCheck (-1)

instance : Decidable T.Valid := by
  unfold Valid
  infer_instance

theorem phase_congr {x x' : ℤ} {p : ℕ} (h : (T.P : ℤ) ∣ x - x') : T.phase x p = T.phase x' p := by
  unfold phase
  rw [emod_congr h]

theorem delta_swap (h : ℤ) (p p' : ℕ) : T.delta h p' p = -T.delta h p p' := by
  unfold delta
  ring

theorem delta_mul (hDp : ((T.A : ℤ) + 6) * T.Dp = T.R) (hDm : ((T.A : ℤ) - 6) * T.Dm = T.R)
    {h : ℤ} (hh : h = 1 ∨ h = -1) (p p' : ℕ) :
    ((T.A : ℤ) + 6 * h) * T.delta h p p' = h * T.R * (T.q p' - T.q p) := by
  unfold delta D
  rcases hh with rfl | rfl
  · rw [ite_eq_left rfl]
    linear_combination (T.q p' - T.q p) * hDp
  · rw [ite_eq_right (by decide)]
    linear_combination (-(T.q p' - T.q p)) * hDm

/-! ### Row labels -/

/-- The row type of row `r`. -/
def pOf (r : ℕ) : ℕ := T.pinv (r % 6)

/-- The index `y` of row `r`. -/
def yOf (m r : ℕ) : ℤ := (((r : ℤ) + T.R * T.q (T.pOf r) + m * T.M (T.pOf r)) % (6 * m)) / 6

theorem row_spec (hT : T.Valid) {m : ℕ} (r : ℕ) (hm : 0 < m) (hρ : m % 6 = T.ρ6) :
    T.pOf r < 6 ∧ 0 ≤ T.yOf m r ∧ T.yOf m r < m ∧
      6 * (m : ℤ) ∣ r + T.R * T.q (T.pOf r) + m * T.M (T.pOf r) - 6 * T.yOf m r := by
  obtain ⟨-, -, -, -, -, -, hlab, -⟩ := hT
  have hl := hlab (r % 6) (Nat.mod_lt _ (by norm_num))
  change T.pOf r < 6 ∧
    (((r % 6 : ℕ) : ℤ) + T.R * T.q (T.pOf r) + T.ρ6 * T.M (T.pOf r)) % 6 = 0 at hl
  obtain ⟨hp, h6⟩ := hl
  refine ⟨hp, ?_⟩
  unfold yOf
  have h6X : (6 : ℤ) ∣ (r : ℤ) + T.R * T.q (T.pOf r) + m * T.M (T.pOf r) := by
    have hr : (r : ℤ) = 6 * (r / 6 : ℕ) + (r % 6 : ℕ) := by omega
    have hm' : (m : ℤ) = 6 * (m / 6 : ℕ) + T.ρ6 := by omega
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h6
    exact ⟨w + (r / 6 : ℕ) + (m / 6 : ℕ) * T.M (T.pOf r), by
      linear_combination hr + T.M (T.pOf r) * hm' + hw⟩
  have h6m : (0 : ℤ) < 6 * m := by positivity
  generalize (r : ℤ) + T.R * T.q (T.pOf r) + m * T.M (T.pOf r) = X at h6X ⊢
  obtain ⟨w0, w1⟩ := emod_bounds h6m X
  have hd := dvd_sub_emod X (6 * m)
  have h6w : (6 : ℤ) ∣ X % (6 * m) := by
    have : (6 : ℤ) ∣ X - X % (6 * m) := (dvd_mul_right 6 (m : ℤ)).trans hd
    convert dvd_sub h6X this using 1
    ring
  obtain ⟨y, hy⟩ := h6w
  have hy6 : 6 * y / 6 = y := by omega
  rw [hy, hy6]
  refine ⟨by omega, by omega, ?_⟩
  rw [← hy]
  exact hd

/-! ### The cut -/

/-- The cut for the lower digit `t`. -/
def cut (m : ℕ) (t : ℤ) : ℤ :=
  ((t - (T.A * T.β0 - T.A)) % m + (T.A * T.β0 - T.A)) / T.A + 1

theorem cut_spec {m : ℕ} (t : ℤ) (hA : 0 < T.A) (hm : 0 < m)
    (hcut : (m : ℤ) ≤ T.A * (((m / 6 : ℕ) : ℤ) - T.c1 - T.β0 + 1)) :
    (T.β0 : ℤ) ≤ T.cut m t ∧ T.cut m t ≤ ((m / 6 : ℕ) : ℤ) - T.c1 ∧
      ∃ e : ℤ, 1 ≤ e ∧ e ≤ T.A ∧ (m : ℤ) ∣ t - T.A * T.cut m t + e := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hA0 : (0 : ℤ) < T.A := by exact_mod_cast hA
  obtain ⟨hw0, hw1⟩ := emod_bounds hm0 (t - (T.A * T.β0 - T.A))
  have hd := dvd_sub_emod (t - (T.A * T.β0 - T.A)) m
  unfold cut
  generalize (t - (T.A * T.β0 - T.A)) % m = w at hw0 hw1 hd
  have hQ : (w + (T.A * T.β0 - T.A)) % T.A + T.A * ((w + (T.A * T.β0 - T.A)) / T.A) =
      w + (T.A * T.β0 - T.A) := by
    linarith [Int.emod_add_ediv_mul (w + (T.A * T.β0 - T.A)) T.A]
  obtain ⟨hρ0, hρ1⟩ := emod_bounds hA0 (w + (T.A * T.β0 - T.A))
  generalize (w + (T.A * T.β0 - T.A)) / T.A = Q at hQ ⊢
  generalize (w + (T.A * T.β0 - T.A)) % T.A = ρ at hQ hρ0 hρ1
  generalize ((m / 6 : ℕ) : ℤ) = k at hcut ⊢
  refine ⟨?_, ?_, T.A - ρ, by omega, by omega, ?_⟩
  · by_contra hcon
    have : (T.A : ℤ) * Q ≤ T.A * (T.β0 - 2) := mul_le_mul_of_nonneg_left (by omega) hA0.le
    linarith
  · by_contra hcon
    have : (T.A : ℤ) * (k - T.c1) ≤ T.A * Q := mul_le_mul_of_nonneg_left (by omega) hA0.le
    linarith
  · convert hd using 1
    linear_combination (-1 : ℤ) * hQ

/-! ### The coloring -/

/-- The color of the square in column `c` of the row with type `p` and index `y`. -/
def colorOf (m p : ℕ) (y : ℤ) (c : ℕ) : ℤ :=
  (T.A * (T.cut m ((T.A * y + c) % m) + (y - T.cut m ((T.A * y + c) % m)) % m) + c +
    m * T.phase ((y - T.cut m ((T.A * y + c) % m)) % m) p) % (6 * m)

/-- The color of `(r, c)`. -/
def color (m r c : ℕ) : ℤ := T.colorOf m (T.pOf r) (T.yOf m r) c

theorem colorOf_emod (m p : ℕ) (y : ℤ) (c : ℕ) :
    T.colorOf m p y c % m = (T.A * y + c) % m := by
  unfold colorOf
  rw [Int.emod_emod_of_dvd _ (dvd_mul_left (m : ℤ) 6)]
  apply emod_congr
  obtain ⟨b, hb⟩ := dvd_sub_emod (y - T.cut m ((T.A * y + c) % m)) m
  exact ⟨T.phase ((y - T.cut m ((T.A * y + c) % m)) % m) p - T.A * b, by
    linear_combination (-(T.A : ℤ)) * hb⟩

theorem color_bounds {m : ℕ} (hm : 0 < m) (r c : ℕ) :
    0 ≤ T.color m r c ∧ T.color m r c < 6 * m := by
  unfold color colorOf
  exact emod_bounds (by omega) _

/-- The main case: a diagonal attack between distinct row types with `δ ≥ 0`. -/
theorem key (hT : T.Valid) {m : ℤ} (hm : (T.mstar : ℤ) ≤ m) (hρ6 : m % 6 = T.ρ6)
    (hρP : m % T.P = T.ρP) {h : ℤ} (hh : h = 1 ∨ h = -1) {p p' : ℕ} (hp : p < 6)
    (hp' : p' < 6) (hpp : p ≠ p') {y y' r r' c c' β e : ℤ}
    (hy0 : 0 ≤ y) (hy1 : y < m) (hy0' : 0 ≤ y') (hy1' : y' < m)
    (hrow : 6 * m ∣ r + T.R * T.q p + m * T.M p - 6 * y)
    (hrow' : 6 * m ∣ r' + T.R * T.q p' + m * T.M p' - 6 * y')
    (hr0 : 0 ≤ r) (hr1 : r < 6 * m) (hr0' : 0 ≤ r') (hr1' : r' < 6 * m)
    (hc0 : 0 ≤ c) (hc1 : c < 6 * m) (hc0' : 0 ≤ c') (_hc1' : c' < 6 * m)
    (hslope : c' - c = h * (r' - r))
    (hβ0 : (T.β0 : ℤ) ≤ β) (hβ1 : β ≤ m / 6 - T.c1)
    (he1 : 1 ≤ e) (he : e ≤ T.A) (hce : m ∣ T.A * y + c - T.A * β + e)
    (hyy : m ∣ y' - y - T.delta h p p') (hδ : 0 ≤ T.delta h p p')
    (hcol : 6 * m ∣ (T.A * (β + (y' - β) % m) + c' + m * T.phase ((y' - β) % m) p') -
      (T.A * (β + (y - β) % m) + c + m * T.phase ((y - β) % m) p)) : False := by
  obtain ⟨hA7, hP, hρP', hstar, hDp, hDm, -, -, -, hbound, hd1, hd2⟩ := hT
  have hm0 : 0 < m := by omega
  have hA0 : (0 : ℤ) ≤ T.A := by positivity
  have hAδ : (T.A : ℤ) * T.delta h p p' < m := by
    rcases hh with rfl | rfl
    · linarith [(hbound p hp p' hp').1]
    · linarith [(hbound p hp p' hp').2]
  have h7δ : 7 * T.delta h p p' ≤ T.A * T.delta h p p' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hA7) hδ
  have hDq := T.delta_mul hDp hDm hh p p'
  have hD : T.DiagCheck h := by
    rcases hh with rfl | rfl
    exacts [hd1, hd2]
  obtain ⟨hD0, hD1⟩ := hD p hp p' hp' hpp hδ
  unfold NoWrapCheck at hD0
  unfold WrapCheck at hD1
  obtain ⟨a, ha⟩ := hrow
  obtain ⟨a', ha'⟩ := hrow'
  obtain ⟨hs0, hs1⟩ := emod_bounds hm0 (y - β)
  obtain ⟨hs0', hs1'⟩ := emod_bounds hm0 (y' - β)
  obtain ⟨b, hb⟩ := dvd_sub_emod (y - β) m
  obtain ⟨b', hb'⟩ := dvd_sub_emod (y' - β) m
  generalize (y - β) % m = s at *
  generalize (y' - β) % m = s' at *
  generalize hδd : T.delta h p p' = δ at *
  -- The cyclic offset: `s' - s - δ = m v` with `v ∈ {0, -1}`.
  obtain ⟨v, hv⟩ : m ∣ s' - s - δ := by
    obtain ⟨w, hw⟩ := hyy
    exact ⟨w - b' + b, by linear_combination hw - hb' + hb⟩
  have hv1 : v < 1 := by
    by_contra hcon
    have : m * 1 ≤ m * v := mul_le_mul_of_nonneg_left (by omega) hm0.le
    linarith
  have hv2 : -2 < v := by
    by_contra hcon
    have : m * v ≤ m * (-2) := mul_le_mul_of_nonneg_left (by omega) hm0.le
    linarith
  -- Equal colors force a phase relation.
  have h6 : (6 : ℤ) ∣ T.phase s' p' - T.phase s p + T.A * v - h * (T.M p' - T.M p) := by
    have h6m : 6 * m ∣ m * (T.phase s' p' - T.phase s p + T.A * v - h * (T.M p' - T.M p)) := by
      have : 6 * m ∣ 6 * m * (h * v + h * (b' - b + a' - a)) := dvd_mul_right _ _
      convert dvd_sub hcol this using 1
      linear_combination (-1 : ℤ) * hslope - h * ha' + h * ha - 6 * h * hb' + 6 * h * hb -
        (T.A + 6 * h) * hv - hDq
    rwa [show 6 * m = m * 6 by ring, mul_dvd_mul_iff_left hm0.ne'] at h6m
  have hPd : (T.P : ℤ) ∣ m - T.ρP := by
    have := dvd_sub_emod m T.P
    rwa [hρP] at this
  obtain rfl | rfl : v = 0 ∨ v = -1 := by omega
  · -- No wrap: the check away from the cut.
    have hσ := emod_bounds (show (0 : ℤ) < T.P by exact_mod_cast hP) s
    have hcheck := hD0 (s % T.P).toNat (by omega)
    have hσs := dvd_sub_emod s T.P
    rw [T.phase_congr (x := (((s % T.P).toNat : ℕ) : ℤ) + δ) (x' := s') (by
        rw [Int.toNat_of_nonneg hσ.1]
        convert dvd_neg.2 hσs using 1
        linear_combination (-1 : ℤ) * hv),
      T.phase_congr (x := (((s % T.P).toNat : ℕ) : ℤ)) (x' := s) (by
        rw [Int.toNat_of_nonneg hσ.1]
        convert dvd_neg.2 hσs using 1
        ring)] at hcheck
    omega
  · -- A wrap at the cut: the source is `y = β - u` with `u = m - s`.
    obtain ⟨u, rfl⟩ : ∃ u, s = m - u := ⟨m - s, by ring⟩
    have hu1 : 1 ≤ u := by omega
    have hu2 : u ≤ δ := by linarith
    have hcheck := hD1 (u - 1).toNat (by omega)
    have hu : ((((u - 1).toNat : ℕ) : ℤ) + 1) = u := by omega
    rw [hu, T.phase_congr (x := δ - u) (x' := s') ⟨0, by linear_combination (-1 : ℤ) * hv⟩,
      T.phase_congr (x := (T.ρP : ℤ) - u) (x' := m - u) (by
        convert dvd_neg.2 hPd using 1
        ring)] at hcheck
    obtain ⟨hlev, hβu, hZ0, hZ1⟩ := hcheck (by omega)
    have hβu' : u ≤ T.β0 := by omega
    have hy : y = β - u := eq_of_dvd_of_bounds hy0 hy1 (by omega) (by omega)
      ⟨b + 1, by linear_combination hb⟩
    subst hy
    have hy' : y' = β - u + δ := eq_of_dvd_of_bounds hy0' hy1' (by omega) (by omega)
      (by convert hyy using 1; ring)
    subst hy'
    -- The source column is at most `5m + A δ - 1`.
    obtain ⟨w, hw⟩ := hce
    have hAu : (T.A : ℤ) * 1 ≤ T.A * u := mul_le_mul_of_nonneg_left hu1 hA0
    have hAu' : (T.A : ℤ) * u ≤ T.A * δ := mul_le_mul_of_nonneg_left hu2 hA0
    have hw6 : w ≤ 5 := by
      by_contra hcon
      have : m * 6 ≤ m * w := mul_le_mul_of_nonneg_left (by omega) hm0.le
      linarith
    have hc5 : c ≤ 5 * m + T.A * δ - 1 := by
      have : m * w ≤ m * 5 := mul_le_mul_of_nonneg_left hw6 hm0.le
      linarith
    have h6k : 6 * (m / 6) = m - T.ρ6 := by omega
    rcases hh with rfl | rfl
    · rw [ite_eq_left rfl] at hlev hZ0 hZ1
      obtain ⟨hM, hM'⟩ := hlev
      rw [hM] at ha
      rw [hM'] at ha'
      have hr : r = 6 * (β - u) - T.R * T.q p + 5 * m :=
        eq_of_dvd_of_bounds hr0 hr1 (by omega) (by omega)
          ⟨a - 1, by linear_combination ha⟩
      have hr' : r' = 6 * (β - u) - T.R * T.q p - T.A * δ :=
        eq_of_dvd_of_bounds hr0' hr1' (by omega) (by omega)
          ⟨a', by linear_combination ha' + hDq⟩
      linarith
    · rw [ite_eq_right (by decide)] at hlev hZ0 hZ1
      obtain ⟨hM, hM'⟩ := hlev
      rw [hM] at ha
      rw [hM'] at ha'
      have hr : r = 6 * (β - u) - T.R * T.q p :=
        eq_of_dvd_of_bounds hr0 hr1 (by omega) (by omega) ⟨a, by linear_combination ha⟩
      have hr' : r' = 6 * (β - u) - T.R * T.q p + T.A * δ + 5 * m :=
        eq_of_dvd_of_bounds hr0' hr1' (by omega) (by omega)
          ⟨a' - 1, by linear_combination ha' - hDq⟩
      linarith

theorem isProper_color (hT : T.Valid) {m : ℕ} (hm : T.mstar ≤ m) (hρ6 : m % 6 = T.ρ6)
    (hρP : m % T.P = T.ρP)
    (hcut : (m : ℤ) ≤ T.A * (((m / 6 : ℕ) : ℤ) - T.c1 - T.β0 + 1))
    (hA : IsCoprime (m : ℤ) T.A) (hAp : IsCoprime (m : ℤ) (T.A + 6))
    (hAm : IsCoprime (m : ℤ) (T.A - 6)) : IsProper (6 * m) (T.color m) := by
  have hT' := hT
  obtain ⟨hA7, hP, -, hstar, hDp, hDm, -, hF, hFinj, -, -, -⟩ := hT'
  have hm0' : 0 < m := by omega
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm0'
  intro r c r' c' hr hc hr' hc' hatt heq
  obtain ⟨hp, hy0, hy1, hrow⟩ := T.row_spec hT r hm0' hρ6
  obtain ⟨hp', hy0', hy1', hrow'⟩ := T.row_spec hT r' hm0' hρ6
  have hr1 : (r : ℤ) < 6 * m := by exact_mod_cast hr
  have hr1' : (r' : ℤ) < 6 * m := by exact_mod_cast hr'
  have hc1 : (c : ℤ) < 6 * m := by exact_mod_cast hc
  have hc1' : (c' : ℤ) < 6 * m := by exact_mod_cast hc'
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg _
  have hr0' : (0 : ℤ) ≤ r' := Nat.cast_nonneg _
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have hc0' : (0 : ℤ) ≤ c' := Nat.cast_nonneg _
  unfold color at heq
  generalize hpd : T.pOf r = p at hp hrow heq
  generalize hpd' : T.pOf r' = p' at hp' hrow' heq
  generalize hyd : T.yOf m r = y at hy0 hy1 hrow heq
  generalize hyd' : T.yOf m r' = y' at hy0' hy1' hrow' heq
  -- Equal colors have equal lower digits, hence the same cut.
  have ht : (T.A * y + c) % m = (T.A * y' + c') % m := by
    have := congrArg (· % (m : ℤ)) heq
    simp only [colorOf_emod] at this
    exact this
  unfold colorOf at heq
  rw [← ht] at heq
  have hcol := Int.ModEq.dvd heq
  have hlow : (m : ℤ) ∣ (T.A * y' + c') - (T.A * y + c) := Int.ModEq.dvd ht
  have hNt := dvd_sub_emod (T.A * y + c) m
  have hNt' := dvd_sub_emod (T.A * y' + c') m
  rw [← ht] at hNt'
  obtain ⟨hβ0, hβ1, e, he1, he, hce⟩ := T.cut_spec ((T.A * y + c) % m) (by omega) hm0' hcut
  have hce1 : (m : ℤ) ∣ T.A * y + c - T.A * T.cut m ((T.A * y + c) % m) + e := by
    convert dvd_add hNt hce using 1
    ring
  have hce2 : (m : ℤ) ∣ T.A * y' + c' - T.A * T.cut m ((T.A * y + c) % m) + e := by
    convert dvd_add hNt' hce using 1
    ring
  generalize T.cut m ((T.A * y + c) % m) = β at hcol hβ0 hβ1 hce1 hce2
  -- Squares in one row.
  by_cases hrr : r = r'
  · subst hrr
    have := hpd.symm.trans hpd'
    subst this
    have := hyd.symm.trans hyd'
    subst this
    refine ⟨rfl, ?_⟩
    have : (c' : ℤ) = c := eq_of_dvd_of_bounds hc0' hc1' hc0 hc1
      (by convert hcol using 1; ring)
    exact_mod_cast this.symm
  exfalso
  -- Equal row labels give equal rows.
  have rows : p = p' → y = y' → False := by
    rintro rfl rfl
    apply hrr
    have : (r : ℤ) = r' := eq_of_dvd_of_bounds hr0 hr1 hr0' hr1'
      (by convert dvd_sub hrow hrow' using 1; ring)
    exact_mod_cast this
  have cop : ∀ {a z : ℤ}, IsCoprime (m : ℤ) a → (m : ℤ) ∣ a * z → (m : ℤ) ∣ z :=
    fun ha hz => dvd_of_dvd_mul_left_coprime ha hz
  obtain ⟨h, hh, hslope⟩ := hatt.exists_slope hrr
  obtain ⟨a, ha⟩ := id hrow
  obtain ⟨a', ha'⟩ := id hrow'
  rcases hh with rfl | hh
  · -- A column: the phase pattern separates the row types.
    have hcc : (c' : ℤ) = c := by linarith
    have hyy : y = y' := eq_of_dvd_of_bounds hy0 hy1 hy0' hy1'
      (dvd_sub_comm.1 (cop hA (by convert hlow using 1; rw [hcc]; ring)))
    subst hyy
    apply rows _ rfl
    obtain ⟨hσ0, hσ1⟩ := emod_bounds (show (0 : ℤ) < T.P by exact_mod_cast hP) ((y - β) % m)
    have hσ : ((y - β) % m % T.P).toNat < T.P := by omega
    have h6 : (6 : ℤ) ∣ T.phase ((y - β) % m) p' - T.phase ((y - β) % m) p := by
      have h6m : 6 * (m : ℤ) ∣ m * (T.phase ((y - β) % m) p' - T.phase ((y - β) % m) p) := by
        convert hcol using 1
        rw [hcc]
        ring
      rwa [show 6 * (m : ℤ) = m * 6 by ring, mul_dvd_mul_iff_left hm0.ne'] at h6m
    unfold phase at h6
    have := hF _ hσ p hp
    have := hF _ hσ p' hp'
    exact (hFinj _ hσ p hp p' hp' (by omega)).symm ▸ rfl
  -- A diagonal: the lower digits fix `y'` relative to `y`.
  have hcop : IsCoprime (m : ℤ) (T.A + 6 * h) := by
    rcases hh with rfl | rfl
    · simpa using hAp
    · convert hAm using 2
      ring
  have hmodm : (m : ℤ) ∣ (T.A + 6 * h) * (y' - y) - h * T.R * (T.q p' - T.q p) := by
    have : (m : ℤ) ∣ m * (h * (T.M p' - T.M p) - 6 * h * (a' - a)) := dvd_mul_right _ _
    convert dvd_add hlow this using 1
    linear_combination (-1 : ℤ) * hslope - h * ha' + h * ha
  by_cases hpp : p = p'
  · subst hpp
    apply rows rfl
    exact eq_of_dvd_of_bounds hy0 hy1 hy0' hy1'
      (dvd_sub_comm.1 (cop hcop (by convert hmodm using 1; ring)))
  have hDq := T.delta_mul hDp hDm hh p p'
  have hyy : (m : ℤ) ∣ y' - y - T.delta h p p' :=
    cop hcop (by convert hmodm using 1; linear_combination (-1 : ℤ) * hDq)
  have hmT : (T.mstar : ℤ) ≤ m := by exact_mod_cast hm
  have hρ6' : (m : ℤ) % 6 = T.ρ6 := by omega
  have hρP' : (m : ℤ) % T.P = T.ρP := by exact_mod_cast hρP
  have hβ1' : β ≤ (m : ℤ) / 6 - T.c1 := by omega
  rcases le_or_gt 0 (T.delta h p p') with hδ | hδ
  · exact T.key hT hmT hρ6' hρP' hh hp hp' hpp hy0 hy1 hy0' hy1' hrow hrow' hr0 hr1 hr0' hr1'
      hc0 hc1 hc0' hc1' hslope hβ0 hβ1' he1 he hce1 hyy hδ hcol
  · refine T.key hT hmT hρ6' hρP' hh hp' hp (Ne.symm hpp) hy0' hy1' hy0 hy1 hrow' hrow hr0'
      hr1' hr0 hr1 hc0' hc1' hc0 hc1 (by linarith) hβ0 hβ1' he1 he hce2 ?_ ?_
      (dvd_sub_comm.1 hcol)
    · rw [T.delta_swap]
      convert dvd_neg.2 hyy using 1
      ring
    · rw [T.delta_swap]
      linarith

/-- **Cut constructions.** -/
theorem colorable (hT : T.Valid) {m : ℕ} (hm : T.mstar ≤ m) (hρ6 : m % 6 = T.ρ6)
    (hρP : m % T.P = T.ρP)
    (hcut : (m : ℤ) ≤ T.A * (((m / 6 : ℕ) : ℤ) - T.c1 - T.β0 + 1))
    (hcop : Nat.Coprime m (T.A * (T.A - 6) * (T.A + 6))) :
    (queenGraph (6 * m)).Colorable (6 * m) := by
  have hA7 := hT.1
  have hm0 : 0 < m := by have := hT.2.2.2.1; omega
  have c1 : Nat.Coprime m T.A :=
    Nat.Coprime.coprime_dvd_right ⟨(T.A - 6) * (T.A + 6), by ring⟩ hcop
  have c2 : Nat.Coprime m (T.A - 6) :=
    Nat.Coprime.coprime_dvd_right ⟨T.A * (T.A + 6), by ring⟩ hcop
  have c3 : Nat.Coprime m (T.A + 6) :=
    Nat.Coprime.coprime_dvd_right ⟨T.A * (T.A - 6), by ring⟩ hcop
  have hA : IsCoprime (m : ℤ) T.A := Nat.isCoprime_iff_coprime.2 c1
  have hAm : IsCoprime (m : ℤ) (T.A - 6) := by
    have := Nat.isCoprime_iff_coprime.2 c2
    rwa [Nat.cast_sub (by omega)] at this
  have hAp : IsCoprime (m : ℤ) (T.A + 6) := by exact_mod_cast Nat.isCoprime_iff_coprime.2 c3
  have hP := T.isProper_color hT hm hρ6 hρP hcut hA hAp hAm
  refine (hP.isQueenColoring Int.toNat ?_ ?_).colorable
  · intro r c r' c' _ _ _ _ he
    have h1 := T.color_bounds hm0 r c
    have h2 := T.color_bounds hm0 r' c'
    generalize T.color m r c = x at he h1
    generalize T.color m r' c' = x' at he h2
    omega
  · intro r c _ _
    have h1 := T.color_bounds hm0 r c
    generalize T.color m r c = x at h1 ⊢
    omega

end Template

/-! ### The seven parameter rows -/

/-- The linear phase pattern `F(s, p) = (λ s + κ p) mod 6`. -/
def linear (lam κ : ℕ) (s p : ℕ) : ℤ := ((lam * s + κ * p) % 6 : ℕ)

/-- The four-row phase pattern. -/
def fourRow (s p : ℕ) : ℤ :=
  ([[0, 3, 4, 1, 2, 5], [5, 2, 1, 0, 3, 4], [0, 1, 4, 3, 2, 5], [5, 2, 3, 0, 1, 4]].getD s
    []).getD p 0

/-- `A = 12`, `m ≡ 1 (mod 6)`. -/
def t1 : Template where
  A := 12
  R := 18
  Dp := 1
  Dm := 3
  q p := [3, 1, 2, 0, 1, 2].getD p 0
  M p := [0, 2, 5, 1, 4, 3].getD p 0
  P := 6
  F := linear 1 1
  pinv x := [0, 2, 4, 5, 1, 3].getD x 0
  β0 := 18
  c1 := 8
  mstar := 307
  ρ6 := 1
  ρP := 1

/-- `A = 9`, `m ≡ 5 (mod 6)`. -/
def t2 : Template where
  A := 9
  R := 15
  Dp := 1
  Dm := 5
  q p := [-1, 0, -2, -1, -3, -2].getD p 0
  M p := [0, 0, 2, 2, 1, 1].getD p 0
  P := 6
  F := linear 2 1
  pinv x := [1, 5, 2, 0, 4, 3].getD x 0
  β0 := 10
  c1 := 16
  mstar := 467
  ρ6 := 5
  ρP := 5

/-- `A = 9`, `m ≡ 2 (mod 6)`. -/
def t3 : Template where
  A := 9
  R := 15
  Dp := 1
  Dm := 5
  q p := [0, 1, -1, 0, -2, -1].getD p 0
  M p := [0, 0, 2, 2, 1, 1].getD p 0
  P := 6
  F := linear 2 1
  pinv x := [0, 5, 3, 1, 4, 2].getD x 0
  β0 := 13
  c1 := 14
  mstar := 476
  ρ6 := 2
  ρP := 2

/-- `A = 9`, `m ≡ 4 (mod 6)`. -/
def t4 : Template where
  A := 9
  R := 15
  Dp := 1
  Dm := 5
  q p := [0, -1, -2, -3, -1, -2].getD p 0
  M p := [0, 0, 1, 1, 2, 2].getD p 0
  P := 6
  F := linear 4 1
  pinv x := [0, 4, 2, 1, 5, 3].getD x 0
  β0 := 10
  c1 := 16
  mstar := 466
  ρ6 := 4
  ρP := 4

/-- `A = 11`, `m ≡ 0 (mod 6)`. -/
def t5 : Template where
  A := 11
  R := 85
  Dp := 5
  Dm := 17
  q p := [6, 7, 4, 5, 2, 3].getD p 0
  M p := [0, 0, 0, 1, 1, 1].getD p 0
  P := 6
  F := linear 3 5
  pinv x := [0, 3, 2, 5, 4, 1].getD x 0
  β0 := 136
  c1 := 8
  mstar := 1890
  ρ6 := 0
  ρP := 0

/-- `A = 8`, `m ≡ 3 (mod 6)`. -/
def t6 : Template where
  A := 8
  R := 14
  Dp := 1
  Dm := 7
  q p := [0, 1, 2, -1, 0, 1].getD p 0
  M p := [0, 0, 0, 1, 1, 1].getD p 0
  P := 6
  F := linear 3 5
  pinv x := [0, 5, 2, 4, 1, 3].getD x 0
  β0 := 19
  c1 := 15
  mstar := 807
  ρ6 := 3
  ρP := 3

/-- `A = 8`, `m ≡ 9 (mod 12)`, four-row phases. -/
def t7 : Template where
  A := 8
  R := 14
  Dp := 1
  Dm := 7
  q p := [0, 1, 2, -1, 0, 1].getD p 0
  M p := [0, 0, 0, 1, 1, 1].getD p 0
  P := 4
  F := fourRow
  pinv x := [0, 5, 2, 4, 1, 3].getD x 0
  β0 := 17
  c1 := 12
  mstar := 693
  ρ6 := 3
  ρP := 1

theorem t1_valid : t1.Valid := by decide +kernel
theorem t2_valid : t2.Valid := by decide +kernel
theorem t3_valid : t3.Valid := by decide +kernel
theorem t4_valid : t4.Valid := by decide +kernel
theorem t5_valid : t5.Valid := by decide +kernel
theorem t6_valid : t6.Valid := by decide +kernel
theorem t7_valid : t7.Valid := by decide +kernel

end Cut

/-- **Cut constructions for multiples of six.** -/
theorem colorable_cuts {m : ℕ} (h : CutHyp m) :
    (queenGraph (6 * m)).Colorable (6 * m) := by
  rcases h with ⟨h6, hm, hc⟩ | ⟨h6, hm, hc⟩ | ⟨h6, hm, hc⟩ | ⟨h6, hm, hc⟩ | ⟨h6, hm, hc⟩ |
    ⟨h6, hm, hc⟩ | ⟨h6, hm, hc⟩
  · exact Cut.t1.colorable Cut.t1_valid hm h6 h6 (by simp only [Cut.t1]; push_cast; omega) hc
  · exact Cut.t2.colorable Cut.t2_valid hm h6 h6 (by simp only [Cut.t2]; push_cast; omega) hc
  · exact Cut.t3.colorable Cut.t3_valid hm h6 h6 (by simp only [Cut.t3]; push_cast; omega) hc
  · exact Cut.t4.colorable Cut.t4_valid hm h6 h6 (by simp only [Cut.t4]; push_cast; omega) hc
  · exact Cut.t5.colorable Cut.t5_valid hm h6 h6 (by simp only [Cut.t5]; push_cast; omega) hc
  · exact Cut.t6.colorable Cut.t6_valid hm h6 h6 (by simp only [Cut.t6]; push_cast; omega) hc
  · exact Cut.t7.colorable Cut.t7_valid hm (by show m % 6 = 3; omega)
      (by show m % 4 = 1; omega) (by simp only [Cut.t7]; push_cast; omega) hc

end QueensChromatic
