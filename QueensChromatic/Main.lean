module

public import QueensChromatic.LowerBound
public import QueensChromatic.Product
public import QueensChromatic.Targets
public import QueensChromatic.OddOnceData
public import QueensChromatic.Families.OddNine
public import QueensChromatic.Families.EvenOdd
public import QueensChromatic.Families.EvenEven
public import QueensChromatic.Families.Cuts

/-!
# Main theorem

For every `n ≥ 11`, the `n × n` queen graph has chromatic number `n`.

The lower bound is `le_chromaticNumber_queenGraph`. For the upper bound, the representative
rule `exists_rep` and the product lemma reduce every order to a representative. Each
representative is covered by a general construction or is a target order (`rep_cases`).
-/

@[expose] public section

namespace QueensChromatic

open SimpleGraph

theorem colorable_of_eq {a b : ℕ} (h : a = b) (hc : (queenGraph a).Colorable a) :
    (queenGraph b).Colorable b :=
  h ▸ hc

/-- Every order covered by a general construction is colorable. -/
theorem colorable_of_formulaOrder {n : ℕ} (h : FormulaOrder n) :
    (queenGraph n).Colorable n := by
  rcases h with ⟨h3, h | h⟩ | ⟨h2, h | h⟩ | ⟨h6, h⟩
  · exact colorable_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)) (colorable_oddOnce h)
  · exact colorable_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)) (colorable_oddNine h)
  · exact colorable_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)) (colorable_evenOdd h)
  · exact colorable_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)) (colorable_evenEven h)
  · exact colorable_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h6)) (colorable_cuts h)

/-- Every representative order is colorable. -/
theorem colorable_of_isRep {s : ℕ} (hs : IsRep s) : (queenGraph s).Colorable s :=
  (rep_cases hs).elim colorable_of_formulaOrder colorable_target

/-- Every queen graph of order `n ≥ 11` has a proper coloring with `n` colors. -/
theorem colorable_queenGraph {n : ℕ} (hn : 11 ≤ n) : (queenGraph n).Colorable n := by
  rcases exists_rep hn with h | ⟨s, k, hs, rfl, hk⟩
  · exact colorable_of_coprime h
  · exact colorable_mul (colorable_of_isRep hs) hk

/-- **Main theorem.** For every `n ≥ 11`, `χ(Q_n) = n`. -/
theorem chromaticNumber_queenGraph {n : ℕ} (hn : 11 ≤ n) :
    (queenGraph n).chromaticNumber = n :=
  le_antisymm (colorable_queenGraph hn).chromaticNumber_le (le_chromaticNumber_queenGraph n)

end QueensChromatic
