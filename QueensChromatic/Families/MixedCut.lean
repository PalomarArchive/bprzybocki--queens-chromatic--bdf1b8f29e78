module

public import QueensChromatic.ModArith
public import QueensChromatic.PhaseTest
public import QueensChromatic.Witness.Lift

/-!
# Mixed cut records

Let `n = 6m`. Each of the `m` palettes is a record (a word of 16-bit fields) with a digit `t`, a
cut `β`, a slope `λ`, row offsets `H_p ≡ p (mod 6)` and a permutation `π` of `0, …, 5`, for
`p < 6`; all palettes share the coefficient `A`. Row `r` has the type `p ≡ -r (mod 6)` (`pOf`)
and, in each palette, the index `y = (r + H_p) / 6 mod m` (`yOf`). Palette `e` takes the columns
`c ≡ t - A y (mod m)` of row `r` (`jOf`), and with `ζ = β + (y - β) mod m` the local color of the
square is the quotient of `((A + λ m) ζ + c + m π_p) mod n` by `m` (`phi`). This is the layout of
the phase test (`isQueenColoring_phase`) with six high digits.

The palettes partition each row when the residues `t - A ⌊H_p / 6⌋ mod m` are distinct for each
`p` (`idx`). Column attacks are excluded by `π`. A diagonal attack between the row types `p < q`
with slope `h` changes the index by `δ ≡ h (H_q - H_p) (A + 6h)⁻¹ (mod m)` (`delta`), and `ζ` by
`δ` or `δ - m`. When the colors can agree for such a change (`Cong`), each index `u` of the
interval is checked to put the attack off the board (`Edge`). These are the finite checks of
`verify.py` (`RecOK`).
-/

@[expose] public section

namespace QueensChromatic.MixedCut

/-- Field `k` of a record: `t`, `β`, `λ`, `H_0, …, H_5`, `π_0, …, π_5`. -/
def fld (w k : ℕ) : ℕ := fldw 16 w k

/-- The offset `H_p`. -/
def off (w p : ℕ) : ℕ := fld w (3 + p)

/-- The phase `π_p`. -/
def ph (w p : ℕ) : ℕ := fld w (9 + p)

/-- The row type of row `r`. -/
def pOf (r : ℕ) : ℕ := (6 - r % 6) % 6

/-- The index of row `r`. -/
def yOf (m w r : ℕ) : ℕ := (r + off w (pOf r)) / 6 % m

/-- The column residue at index `y`. -/
def jZ (m A w y : ℕ) : ℤ := ((fld w 0 : ℤ) - A * y) % m

/-- The column residue of row `r`. -/
def jOf (m A w r : ℕ) : ℕ := (jZ m A w (yOf m w r)).toNat

/-- `ζ = β + (y - β) mod m`. -/
def zeta (m w y : ℕ) : ℤ := (fld w 1 : ℤ) + ((y : ℤ) - fld w 1) % m

/-- The phase of row `r`. -/
def phi (m A w r : ℕ) : ℤ :=
  (((A : ℤ) + fld w 2 * m) * zeta m w (yOf m w r) + jOf m A w r) / m + ph w (pOf r)

/-- The column residue of row type `p` at `(r + p) / 6 = 0`. -/
def idx (m A p w : ℕ) : ℕ := (((fld w 0 : ℤ) - A * (off w p / 6)) % m).toNat

/-- The index change `δ` of a diagonal from row type `p` to `q`. -/
def delta (m : ℕ) (inv h : ℤ) (w p q : ℕ) : ℕ :=
  ((h * ((off w q : ℤ) - off w p) * inv) % m).toNat

/-- The colors agree along a diagonal with index change `δ` and change `ℓ` of `ζ`. -/
def Cong (m A w : ℕ) (h : ℤ) (p q δ : ℕ) (ℓ : ℤ) : Prop :=
  (((A : ℤ) + fld w 2 * m) * ℓ + h * (6 * δ - off w q + off w p) +
    m * ((ph w q : ℤ) - ph w p)) % (6 * m) = 0

/-- The diagonal from index `β + u` leaves the board. -/
def Edge (m A w : ℕ) (h : ℤ) (p q δ u : ℕ) : Prop :=
  (0 < h * ((((6 * (((fld w 1 + u) % m + δ) % m) : ℕ) : ℤ) - off w q) % (6 * m) -
      (((6 * ((fld w 1 + u) % m) : ℕ) : ℤ) - off w p) % (6 * m)) ∧
    6 * (m : ℤ) ≤ ((fld w 0 : ℤ) - A * ((fld w 1 + u) % m : ℕ)) % m +
      h * ((((6 * (((fld w 1 + u) % m + δ) % m) : ℕ) : ℤ) - off w q) % (6 * m) -
        (((6 * ((fld w 1 + u) % m) : ℕ) : ℤ) - off w p) % (6 * m))) ∨
  (h * ((((6 * (((fld w 1 + u) % m + δ) % m) : ℕ) : ℤ) - off w q) % (6 * m) -
      (((6 * ((fld w 1 + u) % m) : ℕ) : ℤ) - off w p) % (6 * m)) < 0 ∧
    ((fld w 0 : ℤ) - A * ((fld w 1 + u) % m : ℕ)) % m + 5 * m +
      h * ((((6 * (((fld w 1 + u) % m + δ) % m) : ℕ) : ℤ) - off w q) % (6 * m) -
        (((6 * ((fld w 1 + u) % m) : ℕ) : ℤ) - off w p) % (6 * m)) < 0)

/-- The diagonal checks of row types `p < q` for slope `h`. -/
def PairOK (m A w : ℕ) (inv h : ℤ) (p q : ℕ) : Prop :=
  (Cong m A w h p q (delta m inv h w p q) (delta m inv h w p q) →
    ∀ u < m - delta m inv h w p q, Edge m A w h p q (delta m inv h w p q) u) ∧
  (Cong m A w h p q (delta m inv h w p q) ((delta m inv h w p q : ℤ) - m) →
    ∀ v < delta m inv h w p q,
      Edge m A w h p q (delta m inv h w p q) (m - delta m inv h w p q + v))

/-- The finite checks of a record. -/
def RecOK (m A : ℕ) (ip im : ℤ) (w : ℕ) : Prop :=
  fld w 0 < m ∧ fld w 1 < m ∧
  (∀ p < 6, off w p < 6 * m ∧ off w p % 6 = p ∧ ph w p < 6) ∧
  (∀ p < 6, ∀ q < 6, ph w p = ph w q → p = q) ∧
  (∀ p < 6, ∀ q < 6, p < q → PairOK m A w ip 1 p q ∧ PairOK m A w im (-1) p q)

instance (m A w : ℕ) (h : ℤ) (p q δ : ℕ) (ℓ : ℤ) : Decidable (Cong m A w h p q δ ℓ) := by
  unfold Cong
  infer_instance

instance (m A w : ℕ) (h : ℤ) (p q δ u : ℕ) : Decidable (Edge m A w h p q δ u) := by
  unfold Edge
  infer_instance

instance (m A w : ℕ) (inv h : ℤ) (p q : ℕ) : Decidable (PairOK m A w inv h p q) := by
  unfold PairOK
  infer_instance

instance (m A : ℕ) (ip im : ℤ) (w : ℕ) : Decidable (RecOK m A ip im w) := by
  unfold RecOK
  infer_instance

/-! ### Rows -/

theorem pOf_lt (r : ℕ) : pOf r < 6 := Nat.mod_lt _ (by decide)

theorem pOf_add (r : ℕ) : (r + pOf r) % 6 = 0 := by unfold pOf; omega

theorem yOf_lt {m : ℕ} (hm : 0 < m) (w r : ℕ) : yOf m w r < m := Nat.mod_lt _ hm

/-- Row `r` is `6 y - H_p` modulo `n`. -/
theorem row_eq {m w r : ℕ} (hoff : off w (pOf r) % 6 = pOf r) :
    ∃ k : ℤ, (r : ℤ) = 6 * (yOf m w r : ℤ) - off w (pOf r) + 6 * m * k := by
  have h6 := pOf_add r
  have e1 : r + off w (pOf r) = 6 * ((r + off w (pOf r)) / 6) := by omega
  have e2 := (Nat.div_add_mod ((r + off w (pOf r)) / 6) m).symm
  refine ⟨((r + off w (pOf r)) / 6 / m : ℕ), ?_⟩
  have e1' : (r : ℤ) + off w (pOf r) = 6 * (((r + off w (pOf r)) / 6 : ℕ) : ℤ) := by
    exact_mod_cast e1
  have e2' : (((r + off w (pOf r)) / 6 : ℕ) : ℤ) =
      m * (((r + off w (pOf r)) / 6 / m : ℕ) : ℤ) + (yOf m w r : ℤ) := by
    exact_mod_cast e2
  linear_combination e1' + 6 * e2'

/-- The row of index `y` and type `p`. -/
theorem row_emod {m w r : ℕ} (hr : r < 6 * m) (hoff : off w (pOf r) % 6 = pOf r) :
    ((6 * yOf m w r : ℕ) - (off w (pOf r) : ℤ)) % (6 * m) = r := by
  obtain ⟨k, hk⟩ := row_eq (m := m) hoff
  refine emod_eq_of_dvd (by omega) (by exact_mod_cast hr) ⟨-k, ?_⟩
  push_cast
  linear_combination -hk

theorem jZ_bounds {m : ℕ} (hm : 0 < m) (A w y : ℕ) : 0 ≤ jZ m A w y ∧ jZ m A w y < m :=
  emod_bounds (by exact_mod_cast hm) _

theorem jZ_dvd (m A w y : ℕ) : (m : ℤ) ∣ jZ m A w y - ((fld w 0 : ℤ) - A * y) := by
  have := dvd_sub_emod ((fld w 0 : ℤ) - A * y) m
  unfold jZ
  rw [← dvd_neg]
  convert this using 1
  ring

theorem jOf_eq {m : ℕ} (hm : 0 < m) (A w r : ℕ) : (jOf m A w r : ℤ) = jZ m A w (yOf m w r) :=
  Int.toNat_of_nonneg (jZ_bounds hm _ _ _).1

theorem zeta_dvd (m w y : ℕ) : (m : ℤ) ∣ zeta m w y - y := by
  have := dvd_sub_emod ((y : ℤ) - fld w 1) m
  unfold zeta
  rw [← dvd_neg]
  convert this using 1
  ring

/-- `m φ = (A + λ m) ζ + j - t + m π_p`. -/
theorem m_mul_phi {m A w r : ℕ} (hm : 0 < m) (ht : fld w 0 < m) :
    (m : ℤ) * phi m A w r = ((A : ℤ) + fld w 2 * m) * zeta m w (yOf m w r) + jOf m A w r -
      fld w 0 + m * ph w (pOf r) := by
  obtain ⟨k1, hk1⟩ := zeta_dvd m w (yOf m w r)
  obtain ⟨k2, hk2⟩ := jZ_dvd m A w (yOf m w r)
  have hj := jOf_eq hm A w r
  have hX : (((A : ℤ) + fld w 2 * m) * zeta m w (yOf m w r) + jOf m A w r) % m = fld w 0 :=
    emod_eq_of_dvd (by omega) (by exact_mod_cast ht)
      ⟨A * k1 + fld w 2 * zeta m w (yOf m w r) + k2, by rw [hj]; linear_combination A * hk1 + hk2⟩
  have e := Int.emod_def (((A : ℤ) + fld w 2 * m) * zeta m w (yOf m w r) + jOf m A w r) m
  rw [hX] at e
  unfold phi
  linear_combination e

/-! ### Attacks -/

section

variable {m A : ℕ} {w : ℕ} {ip im : ℤ}

/-- The index of a diagonal attack: `(A + 6 h) (y' - y) ≡ h (H_q - H_p) (mod m)`. -/
theorem diag_dvd (hm : 0 < m) (hoff : ∀ p < 6, off w p % 6 = p) {r r' : ℕ} {h ω : ℤ}
    (hyp : (jOf m A w r : ℤ) + h * ((r' : ℤ) - r) - jOf m A w r' = m * ω) :
    (m : ℤ) ∣ ((A : ℤ) + 6 * h) * ((yOf m w r' : ℤ) - yOf m w r) -
      h * ((off w (pOf r') : ℤ) - off w (pOf r)) := by
  obtain ⟨k3, hr3⟩ := row_eq (m := m) (hoff _ (pOf_lt r))
  obtain ⟨k4, hr4⟩ := row_eq (m := m) (hoff _ (pOf_lt r'))
  obtain ⟨k1, hk1⟩ := jZ_dvd m A w (yOf m w r)
  obtain ⟨k2, hk2⟩ := jZ_dvd m A w (yOf m w r')
  rw [jOf_eq hm, jOf_eq hm] at hyp
  exact ⟨ω - k1 + k2 - 6 * h * (k4 - k3), by
    linear_combination hyp - hk1 + hk2 - h * hr4 + h * hr3⟩

/-- Rows with the same index and type are equal. -/
theorem row_inj (hoff : ∀ p < 6, off w p % 6 = p) {r r' : ℕ} (hr : r < 6 * m)
    (hr' : r' < 6 * m) (hy : yOf m w r = yOf m w r') (hp : pOf r = pOf r') : r = r' := by
  have e := row_emod (m := m) (w := w) hr (hoff _ (pOf_lt r))
  have e' := row_emod (m := m) (w := w) hr' (hoff _ (pOf_lt r'))
  rw [hy, hp] at e
  exact_mod_cast e.symm.trans e'

/-- Indices that are congruent modulo `m` are equal. -/
theorem yOf_eq (hm : 0 < m) {r r' : ℕ} (h : (m : ℤ) ∣ (yOf m w r' : ℤ) - yOf m w r) :
    yOf m w r = yOf m w r' := by
  have := yOf_lt hm w r
  have := yOf_lt hm w r'
  have := eq_of_dvd_of_bounds (x := (yOf m w r' : ℤ)) (y := (yOf m w r : ℤ))
    (m := m) (by omega) (by omega) (by omega) (by omega) h
  omega

/-- Cancel a unit modulo `m`. -/
theorem dvd_of_unit {a inv z : ℤ} {m : ℤ} (hinv : m ∣ a * inv - 1) (h : m ∣ a * z) : m ∣ z := by
  obtain ⟨k1, hk1⟩ := hinv
  obtain ⟨k2, hk2⟩ := h
  exact ⟨k2 * inv - k1 * z, by linear_combination (-z) * hk1 + inv * hk2⟩

/-- `|ω| < 6` bounds `m ω`. -/
theorem mul_bounds {m : ℕ} {ω : ℤ} (hω : |ω| < 6) : -(5 * m : ℤ) ≤ m * ω ∧ (m * ω : ℤ) ≤ 5 * m := by
  rw [abs_lt] at hω
  have h1 : -5 ≤ ω := by omega
  have h2 : ω ≤ 5 := by omega
  have hm : (0 : ℤ) ≤ m := by omega
  constructor <;> nlinarith

/-- **Diagonals** between the row types `p < q`. -/
theorem diag (hm : 0 < m) (hw : RecOK m A ip im w) {h inv : ℤ}
    (hinv : (m : ℤ) ∣ ((A : ℤ) + 6 * h) * inv - 1)
    (hpair : ∀ p < 6, ∀ q < 6, p < q → PairOK m A w inv h p q)
    {r r' : ℕ} (hr : r < 6 * m) (hr' : r' < 6 * m) (hpq : pOf r < pOf r') {ω : ℤ} (hω : |ω| < 6)
    (hyp : (jOf m A w r : ℤ) + h * ((r' : ℤ) - r) - jOf m A w r' = m * ω) :
    ¬(6 : ℤ) ∣ phi m A w r' - phi m A w r + ω := by
  obtain ⟨ht, hβ, hoffs, -, -⟩ := hw
  have hoff : ∀ p < 6, off w p % 6 = p := fun p hp => (hoffs p hp).2.1
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hy := yOf_lt hm w r
  have hy' := yOf_lt hm w r'
  obtain ⟨k3, hr3⟩ := row_eq (m := m) (hoff _ (pOf_lt r))
  obtain ⟨k4, hr4⟩ := row_eq (m := m) (hoff _ (pOf_lt r'))
  have er := row_emod (m := m) (w := w) hr (hoff _ (pOf_lt r))
  have er' := row_emod (m := m) (w := w) hr' (hoff _ (pOf_lt r'))
  have hj := jOf_eq hm A w r
  have hj' := jOf_eq hm A w r'
  have hjb := jZ_bounds hm A w (yOf m w r')
  have hD := diag_dvd (A := A) hm hoff hyp
  have hphi := m_mul_phi (A := A) (r := r) hm ht
  have hphi' := m_mul_phi (A := A) (r := r') hm ht
  have hz' := zeta_dvd m w (yOf m w r')
  have hzb := emod_bounds hmz ((yOf m w r' : ℤ) - fld w 1)
  have hpq' := hpair _ (pOf_lt r) _ (pOf_lt r') hpq
  unfold PairOK at hpq'
  unfold jZ at hj hj' hjb
  unfold zeta at hz'
  have hδb := emod_bounds hmz (h * ((off w (pOf r') : ℤ) - off w (pOf r)) * inv)
  have hδ : ((delta m inv h w (pOf r) (pOf r') : ℕ) : ℤ) =
      (h * ((off w (pOf r') : ℤ) - off w (pOf r)) * inv) % m := Int.toNat_of_nonneg hδb.1
  have hdm := dvd_sub_emod (h * ((off w (pOf r') : ℤ) - off w (pOf r)) * inv) m
  rw [← hδ] at hdm hδb
  generalize delta m inv h w (pOf r) (pOf r') = δ at hdm hδb hpq'
  generalize phi m A w r = Φ at hphi ⊢
  generalize phi m A w r' = Φ' at hphi' ⊢
  generalize jOf m A w r = J at hyp hj hphi
  generalize jOf m A w r' = J' at hyp hj' hphi'
  unfold zeta at hphi hphi'
  generalize yOf m w r = y at hy hr3 er hj hD hphi
  generalize yOf m w r' = y' at hy' hr4 er' hj' hjb hD hphi' hz' hzb
  generalize pOf r = p at hr3 er hD hphi hdm hpq'
  generalize pOf r' = q at hr4 er' hD hphi' hdm hpq'
  have hδm : δ < m := by have := hδb.2; omega
  -- `y' ≡ y + δ`
  have hyδ : (m : ℤ) ∣ (y' : ℤ) - y - δ := by
    obtain ⟨k1, hk1⟩ := hinv
    obtain ⟨k2, hk2⟩ := hD
    obtain ⟨k5, hk5⟩ := hdm
    exact ⟨-k1 * ((y' : ℤ) - y) + inv * k2 + k5, by
      linear_combination (-((y' : ℤ) - y)) * hk1 + inv * hk2 + hk5⟩
  -- `u = (y - β) mod m`
  obtain ⟨u, hu_def⟩ : ∃ u, u = (y + (m - fld w 1)) % m := ⟨_, rfl⟩
  have hu : u < m := hu_def ▸ Nat.mod_lt _ hm
  have hyu : (fld w 1 + u) % m = y := by
    rw [hu_def, Nat.add_mod_mod, show fld w 1 + (y + (m - fld w 1)) = y + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, ((fld w 1 : ℕ) : ℤ) + u = m * Q + y := by
    have e := (Nat.div_add_mod (fld w 1 + u) m).symm
    rw [hyu] at e
    exact ⟨((fld w 1 + u) / m : ℕ), by exact_mod_cast e⟩
  have hζ : ((y : ℤ) - fld w 1) % m = u :=
    emod_eq_of_dvd (by omega) (by exact_mod_cast hu) ⟨-Q, by linear_combination -hQ⟩
  have hy'δ : (y + δ) % m = y' := by
    have e := (Nat.div_add_mod (y + δ) m).symm
    have e' : (y : ℤ) + δ = m * (((y + δ) / m : ℕ) : ℤ) + (((y + δ) % m : ℕ) : ℤ) := by
      exact_mod_cast e
    obtain ⟨k, hk⟩ := hyδ
    have := eq_of_dvd_of_bounds (x := (((y + δ) % m : ℕ) : ℤ)) (y := (y' : ℤ)) (m := m)
      (by omega) (by exact_mod_cast Nat.mod_lt _ hm) (by omega) (by exact_mod_cast hy')
      ⟨-(((y + δ) / m : ℕ) : ℤ) - k, by linear_combination -e' - hk⟩
    exact_mod_cast this
  -- The change `ℓ` of `ζ`.
  obtain ⟨k, hk⟩ := hz'
  obtain ⟨k', hk'⟩ := hyδ
  obtain ⟨ℓ, hℓ, hcase⟩ : ∃ ℓ : ℤ, ((y' : ℤ) - fld w 1) % m - ((y : ℤ) - fld w 1) % m = ℓ ∧
      ((u < m - δ ∧ ℓ = δ) ∨ (m - δ ≤ u ∧ ℓ = (δ : ℤ) - m)) := by
    refine ⟨_, rfl, ?_⟩
    rw [hζ]
    rcases Nat.lt_or_ge u (m - δ) with hlt | hge
    · left
      refine ⟨hlt, ?_⟩
      have := eq_of_dvd_of_bounds (x := ((y' : ℤ) - fld w 1) % m) (y := (u : ℤ) + δ) (m := m)
        hzb.1 hzb.2 (by omega) (by omega) ⟨k + k' - Q, by linear_combination hk + hk' - hQ⟩
      linarith
    · right
      refine ⟨hge, ?_⟩
      have := eq_of_dvd_of_bounds (x := ((y' : ℤ) - fld w 1) % m) (y := (u : ℤ) + δ - m)
        (m := m) hzb.1 hzb.2 (by omega) (by omega)
        ⟨k + k' - Q + 1, by linear_combination hk + hk' - hQ⟩
      linarith
  intro h6
  -- Equal colors give the congruence.
  have hcong : Cong m A w h p q δ ℓ := by
    unfold Cong
    obtain ⟨k6, hk6⟩ := h6
    refine Int.emod_eq_zero_of_dvd ⟨k6 - h * (k4 - k3) - h * k', ?_⟩
    rw [← hℓ]
    linear_combination (m : ℤ) * hk6 - hphi' + hphi + hyp - h * hr4 + h * hr3 - 6 * h * hk'
  -- The attack at `u` is on the board.
  have hedge : Edge m A w h p q δ u := by
    rcases hcase with ⟨hlt, rfl⟩ | ⟨hge, rfl⟩
    · exact hpq'.1 hcong u hlt
    · have := hpq'.2 hcong (u - (m - δ)) (by omega)
      rwa [show m - δ + (u - (m - δ)) = u by omega] at this
  unfold Edge at hedge
  rw [hyu, hy'δ, er, er'] at hedge
  have hb := mul_bounds (m := m) hω
  rcases hedge with ⟨_, h2⟩ | ⟨_, h2⟩
  · linarith [hjb.2]
  · linarith [hjb.1]

/-- **The attack test** for one palette. -/
theorem test (hm : 0 < m) (hw : RecOK m A ip im w) {ia : ℤ}
    (hia : (m : ℤ) ∣ (A : ℤ) * ia - 1) (hip : (m : ℤ) ∣ ((A : ℤ) + 6 * 1) * ip - 1)
    (him : (m : ℤ) ∣ ((A : ℤ) + 6 * -1) * im - 1)
    {r r' : ℕ} (hr : r < 6 * m) (hr' : r' < 6 * m) (hne : r ≠ r') {s : ℤ}
    (hs : s = 0 ∨ s = 1 ∨ s = -1) {ω : ℤ} (hω : |ω| < 6)
    (hyp : (jOf m A w r : ℤ) + s * ((r' : ℤ) - r) - jOf m A w r' = m * ω) :
    ¬(6 : ℤ) ∣ phi m A w r' - phi m A w r + ω := by
  have hoff : ∀ p < 6, off w p % 6 = p := fun p hp => (hw.2.2.1 p hp).2.1
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  -- Equal indices and types give equal rows.
  have same : ∀ {a : ℤ} {inv : ℤ}, (m : ℤ) ∣ a * inv - 1 →
      (m : ℤ) ∣ a * ((yOf m w r' : ℤ) - yOf m w r) → pOf r = pOf r' → False := by
    intro a inv hinv hd hp
    exact hne (row_inj hoff hr hr' (yOf_eq hm (dvd_of_unit hinv hd)) hp)
  have hD : ∀ {h : ℤ}, (jOf m A w r : ℤ) + h * ((r' : ℤ) - r) - jOf m A w r' = m * ω →
      pOf r = pOf r' → (m : ℤ) ∣ ((A : ℤ) + 6 * h) * ((yOf m w r' : ℤ) - yOf m w r) := by
    intro h hyp' hp
    have := diag_dvd (A := A) hm hoff hyp'
    rwa [hp, sub_self, mul_zero, sub_zero] at this
  rcases hs with rfl | rfl | rfl
  · -- Columns.
    have hj := jOf_eq hm A w r
    have hj' := jOf_eq hm A w r'
    have hjb := jZ_bounds hm A w (yOf m w r)
    have hjb' := jZ_bounds hm A w (yOf m w r')
    have hω0 : ω = 0 := by
      have : (m : ℤ) * ω < m * 1 := by nlinarith
      have : (m : ℤ) * (-1) < m * ω := by nlinarith
      have h1 : ω < 1 := lt_of_mul_lt_mul_left (by linarith) hmz.le
      have h2 : -1 < ω := lt_of_mul_lt_mul_left (by linarith) hmz.le
      omega
    subst hω0
    have hjj : (jOf m A w r : ℤ) = jOf m A w r' := by linarith
    have hyy : (m : ℤ) ∣ (A : ℤ) * ((yOf m w r' : ℤ) - yOf m w r) := by
      obtain ⟨k1, hk1⟩ := jZ_dvd m A w (yOf m w r)
      obtain ⟨k2, hk2⟩ := jZ_dvd m A w (yOf m w r')
      exact ⟨k2 - k1, by linear_combination hk2 - hk1 + hj' - hj + hjj⟩
    have hy := yOf_eq hm (dvd_of_unit hia hyy)
    have hpq : pOf r ≠ pOf r' := fun hp => same hia hyy hp
    obtain ⟨ht, -, hoffs, hπ, -⟩ := hw
    have hphi := m_mul_phi (A := A) (r := r) hm ht
    have hphi' := m_mul_phi (A := A) (r := r') hm ht
    rw [hy] at hphi
    have e : (m : ℤ) * (phi m A w r' - phi m A w r + 0) = m * ((ph w (pOf r') : ℤ) - ph w (pOf r)) := by
      linear_combination hphi' - hphi - hjj
    have e' := mul_left_cancel₀ hmz.ne' e
    rw [e']
    have h1 := (hoffs _ (pOf_lt r)).2.2
    have h2 := (hoffs _ (pOf_lt r')).2.2
    intro ⟨k, hk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact hpq (hπ _ (pOf_lt r) _ (pOf_lt r') (by omega))
  · -- Slope `1`.
    rcases lt_trichotomy (pOf r) (pOf r') with hlt | heq | hgt
    · exact diag hm hw hip (fun p hp q hq hpq => (hw.2.2.2.2 p hp q hq hpq).1) hr hr' hlt hω hyp
    · exact (same hip (hD hyp heq) heq).elim
    · have := diag hm hw hip (fun p hp q hq hpq => (hw.2.2.2.2 p hp q hq hpq).1) hr' hr hgt
        (ω := -ω) (by rwa [abs_neg]) (by linarith)
      intro h6
      exact this (by have := dvd_neg.2 h6; convert this using 1; ring)
  · -- Slope `-1`.
    rcases lt_trichotomy (pOf r) (pOf r') with hlt | heq | hgt
    · exact diag hm hw him (fun p hp q hq hpq => (hw.2.2.2.2 p hp q hq hpq).2) hr hr' hlt hω hyp
    · exact (same him (hD hyp heq) heq).elim
    · have := diag hm hw him (fun p hp q hq hpq => (hw.2.2.2.2 p hp q hq hpq).2) hr' hr hgt
        (ω := -ω) (by rwa [abs_neg]) (by linarith)
      intro h6
      exact this (by have := dvd_neg.2 h6; convert this using 1; ring)

/-- The column residue of row `r` from `idx`. -/
theorem jOf_idx (hm : 0 < m) {r : ℕ} (hoff : off w (pOf r) % 6 = pOf r) :
    (jOf m A w r : ℤ) = ((idx m A (pOf r) w : ℤ) - A * (((r + pOf r) / 6 : ℕ) : ℤ)) % m := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [jOf_eq hm]
  unfold jZ
  apply emod_congr
  have h6 := pOf_add r
  have e1 : (r + off w (pOf r)) / 6 = (r + pOf r) / 6 + off w (pOf r) / 6 := by omega
  have e2 := (Nat.div_add_mod ((r + off w (pOf r)) / 6) m).symm
  rw [e1] at e2
  have e2' : (((r + pOf r) / 6 : ℕ) : ℤ) + ((off w (pOf r) / 6 : ℕ) : ℤ) =
      m * ((((r + pOf r) / 6 + off w (pOf r) / 6) / m : ℕ) : ℤ) + (yOf m w r : ℤ) := by
    have : yOf m w r = ((r + pOf r) / 6 + off w (pOf r) / 6) % m := by unfold yOf; rw [e1]
    rw [this]; exact_mod_cast e2
  have hi := emod_bounds hmz ((fld w 0 : ℤ) - A * ((off w (pOf r) / 6 : ℕ) : ℤ))
  have hidx : (idx m A (pOf r) w : ℤ) = ((fld w 0 : ℤ) - A * ((off w (pOf r) / 6 : ℕ) : ℤ)) % m := by
    unfold idx; push_cast; exact Int.toNat_of_nonneg hi.1
  obtain ⟨k, hk⟩ := dvd_sub_emod ((fld w 0 : ℤ) - A * ((off w (pOf r) / 6 : ℕ) : ℤ)) m
  rw [hidx]
  exact ⟨A * ((((r + pOf r) / 6 + off w (pOf r) / 6) / m : ℕ) : ℤ) + k, by
    linear_combination (A : ℤ) * e2' + hk⟩

end

/-- **Mixed cuts**: records that pass the checks give an `n`-coloring of order `n = 6m`. -/
theorem colorable {m A : ℕ} {ia ip im : ℤ} {recs : List ℕ} (hm : 0 < m) (hl : recs.length = m)
    (hia : ((A : ℤ) * ia - 1) % m = 0) (hip : (((A : ℤ) + 6 * 1) * ip - 1) % m = 0)
    (him : (((A : ℤ) + 6 * -1) * im - 1) % m = 0)
    (hpart : ∀ p < 6, lowDistinctBy (idx m A p) m recs 0 = true)
    (hrec : ∀ w ∈ recs, RecOK m A ip im w) :
    (queenGraph (6 * m)).Colorable (6 * m) := by
  classical
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hW : ∀ e < m, RecOK m A ip im (recs.getD e 0) := fun e he => hrec _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ he), Option.getD_some]
    exact List.getElem_mem _)
  have hoff : ∀ e < m, ∀ p < 6, off (recs.getD e 0) p % 6 = p :=
    fun e he p hp => ((hW e he).2.2.1 p hp).2.1
  have hlt : ∀ e r, jOf m A (recs.getD e 0) r < m := fun e r => by
    have := jZ_bounds hm A (recs.getD e 0) (yOf m (recs.getD e 0) r)
    unfold jOf; omega
  -- Each row is partitioned by the palettes.
  have hinj : ∀ r e e', e < m → e' < m →
      jOf m A (recs.getD e 0) r = jOf m A (recs.getD e' 0) r → e = e' := by
    intro r e e' he he' h
    have h1 := jOf_idx (A := A) hm (hoff e he _ (pOf_lt r))
    have h2 := jOf_idx (A := A) hm (hoff e' he' _ (pOf_lt r))
    have h3 : ((idx m A (pOf r) (recs.getD e 0) : ℤ) - A * (((r + pOf r) / 6 : ℕ) : ℤ)) % m =
        ((idx m A (pOf r) (recs.getD e' 0) : ℤ) - A * (((r + pOf r) / 6 : ℕ) : ℤ)) % m := by
      rw [← h1, ← h2, h]
    have spec := lowDistinctBy_spec (hpart _ (pOf_lt r))
    rw [hl] at spec
    have b1 := spec.1 e he
    have b2 := spec.1 e' he'
    obtain ⟨k, hk⟩ := Int.ModEq.dvd h3
    have : (idx m A (pOf r) (recs.getD e 0) : ℤ) = idx m A (pOf r) (recs.getD e' 0) :=
      eq_of_dvd_of_bounds (m := (m : ℤ)) (by omega) (by exact_mod_cast b1) (by omega)
        (by exact_mod_cast b2)
        ⟨-k, by linear_combination -hk⟩
    exact spec.2 e e' he he' (by exact_mod_cast this)
  have hsurj : ∀ r c, ∃ e, e < m ∧ jOf m A (recs.getD e 0) r = c % m := by
    intro r c
    obtain ⟨e, he, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range m)
      (t := Finset.range m) (fun e _ => jOf m A (recs.getD e 0) r)
      (fun e _ => Finset.mem_range.2 (hlt e r))
      (fun e e' he he' h => hinj r e e' (Finset.mem_range.1 he) (Finset.mem_range.1 he') h) le_rfl
      (c % m) (Finset.mem_range.2 (Nat.mod_lt _ hm))
    exact ⟨e, Finset.mem_range.1 he, h.symm⟩
  let T : ℕ → ℕ → ℕ := fun r c => Classical.choose (hsurj r c)
  have hT : ∀ r c, T r c < m ∧ jOf m A (recs.getD (T r c) 0) r = c % m :=
    fun r c => Classical.choose_spec (hsurj r c)
  have hdvd : ∀ {x : ℤ}, x % m = 0 → (m : ℤ) ∣ x := fun h => Int.dvd_of_emod_eq_zero h
  refine isQueenColoring_phase (B := 6) (by norm_num) hm T
    (fun r e => jOf m A (recs.getD e 0) r) (fun e r => phi m A (recs.getD e 0) r)
    (fun r c _ _ => (hT r c).1) (fun r c _ _ => (hT r c).2) ?_
  intro r r' e hr hr' hne he s hs ω hω hyp h6
  exact test hm (hW e he) (hdvd hia) (hdvd hip) (hdvd him) hr hr' hne hs
    (by exact_mod_cast hω) hyp (by exact_mod_cast h6)

end QueensChromatic.MixedCut
