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
# The product lemma

If `Q_s` has a proper `s`-coloring and `gcd(k, 6) = 1`, then `Q_{sk}` has a proper
`sk`-coloring. Write `(r, c) = (k i + x, k j + y)` with `0 ≤ x, y < k`, and give the square
the pair of the color of `(i, j)` and `(2x + y) mod k`. Taking `s = 1` gives the affine
coloring for `gcd(n, 6) = 1`.
-/

@[expose] public section

namespace QueensChromatic

open SimpleGraph

/-- Two residues below `k` that are congruent modulo `k` are equal. -/
theorem eq_of_dvd_sub {k x x' : ℕ} (hx : x < k) (hx' : x' < k)
    (h : (k : ℤ) ∣ (x : ℤ) - x') : x = x' := by
  have h' : (x' : ℤ) ≡ x [ZMOD k] := Int.modEq_iff_dvd.2 h
  unfold Int.ModEq at h'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
  omega

/-- Cancel a factor coprime to `k` from a divisibility by `k`. -/
theorem dvd_of_dvd_mul_coprime {k a : ℕ} {z : ℤ} (ha : Nat.Coprime k a)
    (h : (k : ℤ) ∣ a * z) : (k : ℤ) ∣ z :=
  (Nat.isCoprime_iff_coprime.2 ha).dvd_of_dvd_mul_left h

/-- The color of the product coloring. -/
def productColor (k : ℕ) (C : ℕ → ℕ → ℕ) (r c : ℕ) : ℕ :=
  C (r / k) (c / k) * k + (2 * (r % k) + c % k) % k

/-- The core of the product lemma, with squares written as `(k i + x, k j + y)`. -/
theorem product_core {s k : ℕ} {C : ℕ → ℕ → ℕ} (hC : IsProper s C) (hk : Nat.Coprime k 6)
    {i j i' j' x y x' y' : ℕ} (hi : i < s) (hj : j < s) (hi' : i' < s) (hj' : j' < s)
    (hx : x < k) (hy : y < k) (hx' : x' < k) (hy' : y' < k)
    (hatt : Attack (k * i + x) (k * j + y) (k * i' + x') (k * j' + y'))
    (houter : C i j = C i' j') (hinner : (k : ℤ) ∣ (2 * x' + y' : ℤ) - (2 * x + y)) :
    i = i' ∧ j = j' ∧ x = x' ∧ y = y' := by
  have hk0 : (k : ℤ) ≠ 0 := by
    rintro h
    have : k = 0 := by exact_mod_cast h
    subst this
    simp at hk
  have hk2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hk
  have hk3 : Nat.Coprime k 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hk
  have outer := fun h => hC i j i' j' hi hj hi' hj' h houter
  -- Equal block offsets and an equation `k a = k b` give `a = b`.
  have cancel : ∀ {a b : ℤ}, (k : ℤ) * a = k * b → a = b := fun h =>
    mul_left_cancel₀ hk0 h
  unfold Attack at hatt
  push_cast at hatt
  rcases hatt with h | h | h | h
  · -- Same row.
    have hxx : x = x' := eq_of_dvd_sub hx hx' ⟨i' - i, by linarith⟩
    subst hxx
    have hyy : y' = y := eq_of_dvd_sub hy' hy (by simpa using hinner)
    subst hyy
    have hii : i = i' := by exact_mod_cast cancel (a := i) (b := i') (by linarith)
    obtain ⟨-, hjj⟩ := outer (Or.inl hii)
    exact ⟨hii, hjj, rfl, rfl⟩
  · -- Same column.
    have hyy : y = y' := eq_of_dvd_sub hy hy' ⟨j' - j, by linarith⟩
    subst hyy
    have hxx : x' = x := eq_of_dvd_sub hx' hx
      (dvd_of_dvd_mul_coprime hk2 (by convert hinner using 1; ring))
    subst hxx
    have hjj : j = j' := by exact_mod_cast cancel (a := j) (b := j') (by linarith)
    obtain ⟨hii, -⟩ := outer (Or.inr (Or.inl hjj))
    exact ⟨hii, hjj, rfl, rfl⟩
  · -- Same difference `r - c`.
    have hd : (k : ℤ) ∣ ((x' : ℤ) - y') - (x - y) := ⟨i - j - (i' - j'), by linarith⟩
    have hxx : x' = x := eq_of_dvd_sub hx' hx
      (dvd_of_dvd_mul_coprime hk3 (by convert dvd_add hinner hd using 1; ring))
    subst hxx
    have hyy : y' = y := eq_of_dvd_sub hy' hy (by convert dvd_neg.2 hd using 1; ring)
    subst hyy
    have hij : (i : ℤ) - j = i' - j' := cancel (by linarith)
    obtain ⟨hii, hjj⟩ := outer (Or.inr (Or.inr (Or.inl hij)))
    exact ⟨hii, hjj, rfl, rfl⟩
  · -- Same sum `r + c`.
    have hd : (k : ℤ) ∣ ((x' : ℤ) + y') - (x + y) := ⟨i + j - (i' + j'), by linarith⟩
    have hxx : x' = x := eq_of_dvd_sub hx' hx (by convert dvd_sub hinner hd using 1; ring)
    subst hxx
    have hyy : y' = y := eq_of_dvd_sub hy' hy (by convert hd using 1; ring)
    subst hyy
    have hij : ((i + j : ℕ) : ℤ) = ((i' + j' : ℕ) : ℤ) := by push_cast; exact cancel (by linarith)
    obtain ⟨hii, hjj⟩ := outer (Or.inr (Or.inr (Or.inr (by exact_mod_cast hij))))
    exact ⟨hii, hjj, rfl, rfl⟩

/-- **Product lemma.** -/
theorem isQueenColoring_product {s k : ℕ} {C : ℕ → ℕ → ℕ} (hC : IsQueenColoring s C)
    (hk : Nat.Coprime k 6) : IsQueenColoring (s * k) (productColor k C) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  have hdiv : ∀ {r}, r < s * k → r / k < s := fun h => (Nat.div_lt_iff_lt_mul hk0).2 h
  constructor
  · intro r c hr hc
    have h1 := hC.lt _ _ (hdiv hr) (hdiv hc)
    have h2 := Nat.mod_lt (2 * (r % k) + c % k) hk0
    unfold productColor
    nlinarith
  · intro r c r' c' hr hc hr' hc' hatt heq
    unfold productColor at heq
    have hin := Nat.mod_lt (2 * (r % k) + c % k) hk0
    have hin' := Nat.mod_lt (2 * (r' % k) + c' % k) hk0
    have key : ∀ a b, b < k → (a * k + b) / k = a ∧ (a * k + b) % k = b := fun a b hb =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt hb, zero_add],
        by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩
    have houter : C (r / k) (c / k) = C (r' / k) (c' / k) := by
      have := congrArg (fun t => t / k) heq
      rwa [(key _ _ hin).1, (key _ _ hin').1] at this
    have hinner : (2 * (r % k) + c % k) % k = (2 * (r' % k) + c' % k) % k := by
      have := congrArg (fun t => t % k) heq
      rwa [(key _ _ hin).2, (key _ _ hin').2] at this
    have hinner' := Nat.modEq_iff_dvd.1 hinner
    push_cast at hinner'
    rw [← Nat.div_add_mod r k, ← Nat.div_add_mod c k, ← Nat.div_add_mod r' k,
      ← Nat.div_add_mod c' k] at hatt
    obtain ⟨hi, hj, hx, hy⟩ := product_core hC.proper hk (hdiv hr) (hdiv hc) (hdiv hr')
      (hdiv hc') (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0)
      hatt houter hinner'
    constructor
    · rw [← Nat.div_add_mod r k, ← Nat.div_add_mod r' k, hi, hx]
    · rw [← Nat.div_add_mod c k, ← Nat.div_add_mod c' k, hj, hy]

theorem colorable_mul {s k : ℕ} (hs : (queenGraph s).Colorable s) (hk : Nat.Coprime k 6) :
    (queenGraph (s * k)).Colorable (s * k) := by
  obtain ⟨C, hC⟩ := colorable_iff_exists.1 hs
  exact (isQueenColoring_product hC hk).colorable

theorem colorable_one : (queenGraph 1).Colorable 1 :=
  (colorable_iff_exists).2 ⟨fun _ _ => 0, ⟨fun _ _ _ _ => Nat.one_pos,
    fun r c r' c' hr hc hr' hc' _ _ => ⟨by omega, by omega⟩⟩⟩

/-- The affine coloring: `Q_n` is `n`-colorable whenever `gcd(n, 6) = 1`. -/
theorem colorable_of_coprime {n : ℕ} (hn : Nat.Coprime n 6) : (queenGraph n).Colorable n := by
  exact Nat.one_mul n ▸ colorable_mul colorable_one hn

end QueensChromatic
