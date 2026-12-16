module

public import QueensChromatic.Coloring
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
# The phase attack test

At order `n = B m`, suppose each row `r` assigns to every lower digit `t < m` a column residue
`j r t` modulo `m`, and that `T r c` is the lower digit of the square `(r, c)`, so that
`j r (T r c) = c mod m`. Give the square at column `j r t + k m` the color
`(t, (k + φ t r) mod B)`. For distinct rows `r, r'` and `h ∈ {0, 1, -1}`, put
`ω = (j r t + h (r' - r) - j r' t) / m`. The coloring is proper when
`φ t r' - φ t r ≢ -ω (mod B)` whenever `ω` is an integer with `|ω| < B`.
-/

@[expose] public section

namespace QueensChromatic

/-- Two distinct squares that attack each other in distinct rows satisfy
`c' - c = h (r' - r)` with `h ∈ {0, 1, -1}`. -/
theorem Attack.exists_slope {r c r' c' : ℕ} (h : Attack r c r' c') (hr : r ≠ r') :
    ∃ s : ℤ, (s = 0 ∨ s = 1 ∨ s = -1) ∧ (c' : ℤ) - c = s * ((r' : ℤ) - r) := by
  unfold Attack at h
  rcases h with h | h | h | h
  · exact absurd h hr
  · exact ⟨0, Or.inl rfl, by rw [h]; ring⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by linarith⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by linarith⟩

/-- The phase layout of Lemma 2 gives a proper coloring with colors in `ℕ × ℤ`. -/
theorem isProper_phase {B m : ℕ} (hm : 0 < m) (T j : ℕ → ℕ → ℕ) (φ : ℕ → ℕ → ℤ)
    (hT : ∀ r c, r < B * m → c < B * m → T r c < m)
    (hj : ∀ r c, r < B * m → c < B * m → j r (T r c) = c % m)
    (htest : ∀ r r' t, r < B * m → r' < B * m → r ≠ r' → t < m →
      ∀ s : ℤ, (s = 0 ∨ s = 1 ∨ s = -1) → ∀ ω : ℤ, |ω| < B →
        (j r t : ℤ) + s * ((r' : ℤ) - r) - j r' t = m * ω → ¬(B : ℤ) ∣ φ t r' - φ t r + ω) :
    IsProper (B * m) fun r c => (T r c, (((c / m : ℕ) : ℤ) + φ (T r c) r) % B) := by
  intro r c r' c' hr hc hr' hc' hatt heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hTeq, hH⟩ := heq
  have hcm : c / m < B := (Nat.div_lt_iff_lt_mul hm).2 hc
  have hcm' : c' / m < B := (Nat.div_lt_iff_lt_mul hm).2 hc'
  have hdiv : (B : ℤ) ∣ (((c' / m : ℕ) : ℤ) + φ (T r' c') r') -
      (((c / m : ℕ) : ℤ) + φ (T r c) r) := Int.ModEq.dvd hH
  have ec : (c : ℤ) = m * (c / m : ℕ) + (c % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod c m).symm
  have ec' : (c' : ℤ) = m * (c' / m : ℕ) + (c' % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod c' m).symm
  have hω : |((c' / m : ℕ) : ℤ) - (c / m : ℕ)| < B := by
    have h1 : ((c / m : ℕ) : ℤ) < B := by exact_mod_cast hcm
    have h2 : ((c' / m : ℕ) : ℤ) < B := by exact_mod_cast hcm'
    have h3 : (0 : ℤ) ≤ ((c / m : ℕ) : ℤ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ ((c' / m : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [abs_lt]; constructor <;> linarith
  have hjr := hj r c hr hc
  have hjr' := hj r' c' hr' hc'
  rw [← hTeq] at hjr' hdiv
  by_cases hrr : r = r'
  · subst hrr
    have hmod : c % m = c' % m := by rw [← hjr, ← hjr']
    have hq : ((c' / m : ℕ) : ℤ) - (c / m : ℕ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd (by convert hdiv using 1; ring) hω
    refine ⟨rfl, ?_⟩
    rw [← Nat.div_add_mod c m, ← Nat.div_add_mod c' m, hmod]
    congr 2
    omega
  · exfalso
    obtain ⟨s, hs, hslope⟩ := hatt.exists_slope hrr
    refine htest r r' (T r c) hr hr' hrr (hT r c hr hc) s hs
      (((c' / m : ℕ) : ℤ) - (c / m : ℕ)) hω ?_ ?_
    · rw [hjr, hjr', ← hslope]
      linarith
    · convert hdiv using 1; ring

/-- Encode colors `(t, k)` with `t < m` and `0 ≤ k < B` as `t B + k`. -/
theorem IsProper.isQueenColoring_pair {B m : ℕ} {C : ℕ → ℕ → ℕ × ℤ}
    (h : IsProper (B * m) C) (hlt : ∀ r c, r < B * m → c < B * m → (C r c).1 < m)
    (hk : ∀ r c, r < B * m → c < B * m → 0 ≤ (C r c).2 ∧ (C r c).2 < B) :
    IsQueenColoring (B * m) fun r c => (C r c).1 * B + (C r c).2.toNat where
  lt r c hr hc := by
    have h1 := hlt r c hr hc
    have h2 := hk r c hr hc
    have : (C r c).2.toNat < B := by omega
    nlinarith
  proper r c r' c' hr hc hr' hc' hatt heq := by
    simp only at heq
    refine h r c r' c' hr hc hr' hc' hatt ?_
    have h1 := hlt r c hr hc
    have h1' := hlt r' c' hr' hc'
    have h2 := hk r c hr hc
    have h2' := hk r' c' hr' hc'
    have hB : 0 < B := by omega
    have e1 : (C r c).1 = (C r' c').1 := by
      have := congrArg (· / B) heq
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (by omega), zero_add] at this
    have e2 : (C r c).2 = (C r' c').2 := by
      rw [e1] at heq
      have : (C r c).2.toNat = (C r' c').2.toNat := by omega
      omega
    exact Prod.ext e1 e2

/-- **Phase attack test**, as a queen coloring with `n = B m` colors. -/
theorem isQueenColoring_phase {B m : ℕ} (hB : 0 < B) (hm : 0 < m) (T j : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ → ℤ)
    (hT : ∀ r c, r < B * m → c < B * m → T r c < m)
    (hj : ∀ r c, r < B * m → c < B * m → j r (T r c) = c % m)
    (htest : ∀ r r' t, r < B * m → r' < B * m → r ≠ r' → t < m →
      ∀ s : ℤ, (s = 0 ∨ s = 1 ∨ s = -1) → ∀ ω : ℤ, |ω| < B →
        (j r t : ℤ) + s * ((r' : ℤ) - r) - j r' t = m * ω → ¬(B : ℤ) ∣ φ t r' - φ t r + ω) :
    (queenGraph (B * m)).Colorable (B * m) :=
  ((isProper_phase hm T j φ hT hj htest).isQueenColoring_pair hT fun r c _ _ =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩).colorable

end QueensChromatic
