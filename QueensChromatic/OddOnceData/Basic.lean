module

public import QueensChromatic.Families.OddOnce
public import QueensChromatic.Witness.Classes

/-!
# Data for the base certificates

A certificate at a base pair `(m₀, u₀)` stores the phase rows `φ(y, ·)` for `y < m₀` as digits
`0, …, 5` in 3-bit fields of one `Nat`, with digit `d` standing for the `d`-th permutation of
`0, 1, 2` in lexicographic order, and the starts of the two windows. `CertOK` is decidable and
is checked by the kernel for each certificate.
-/

@[expose] public section

namespace QueensChromatic

namespace OddOnce

/-- The `d`-th permutation of `0, 1, 2` in lexicographic order, at `a`. -/
def perm6 (d a : ℕ) : ℕ :=
  (([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List ℕ)).getD d
    []).getD a 0

/-- The table with phase digits in 3-bit fields of `D`. -/
def tableOf (D : ℕ) (y : ℤ) (a : ℕ) : ℤ := perm6 (Nat.shiftRight D (3 * y.toNat) % 8) a

set_option synthInstance.maxSize 1024 in
instance (m : ℕ) (u : ℤ) (φ : ℤ → ℕ → ℤ) : Decidable (Valid m u φ) := by
  unfold Valid
  infer_instance

set_option synthInstance.maxSize 1024 in
instance (m0 u0 : ℕ) (φ : ℤ → ℕ → ℤ) (sL sR : ℤ) : Decidable (CertOK m0 u0 φ sL sR) := by
  unfold CertOK
  infer_instance

/-- The certificates at one `m₀`. -/
def CertsAt (m0 : ℕ) : Prop :=
  ∀ u0, u0 < m0 → IsBase m0 u0 → ∃ φ sL sR, CertOK m0 u0 φ sL sR

theorem certsAt_of_none {m0 : ℕ} (h : ∀ u0, u0 < m0 → ¬IsBase m0 u0) : CertsAt m0 :=
  fun u0 hu hb => absurd hb (h u0 hu)

theorem baseCerts_of (h : ∀ m0, m0 < 144 → CertsAt m0) : BaseCerts := by
  intro m0 u0 hb
  have hb' := hb
  unfold IsBase thr at hb'
  refine h m0 ?_ u0 (by omega) hb
  split_ifs at hb' <;> omega

end OddOnce

end QueensChromatic
