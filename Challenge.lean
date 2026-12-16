module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The chromatic number of the queen graph

The `n × n` queen graph `Q_n` has one vertex for each square `(r, c)` of an `n × n` board,
with `0 ≤ r, c < n`. Two distinct squares are adjacent when a queen on one attacks the other,
that is, when they lie in the same row, the same column, the same diagonal (equal `r - c`) or
the same antidiagonal (equal `r + c`).

The theorem below states that `χ(Q_n) = n` for every `n ≥ 11`: the `n²` squares can be colored
with `n` colors so that no two attacking squares receive the same color, and no proper coloring
uses fewer colors. Equivalently, the board can be partitioned into `n` solutions of the
`n`-queens problem. The lower bound holds because the `n` squares of a row are pairwise
adjacent. For `n ≤ 10` the equality holds only for `n = 1, 5, 7`; these small cases are not part
of the statement.

`SimpleGraph.chromaticNumber` is Mathlib's chromatic number, which takes values in `ℕ∞`; the
right-hand side is `n` cast to `ℕ∞`.

The three definitions below are copied verbatim from `QueensChromatic/Basic.lean`, and Comparator
checks that they agree with the definitions used by the proof.
-/

@[expose] public section

namespace QueensChromatic

/-- The squares of an `n × n` board, as pairs `(row, column)`. -/
abbrev Square (n : ℕ) := Fin n × Fin n

/-- Two squares lie on a common row, column, diagonal or antidiagonal. -/
def OnCommonLine {n : ℕ} (p q : Square n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨
    (p.1 : ℤ) - (p.2 : ℤ) = (q.1 : ℤ) - (q.2 : ℤ) ∨
    (p.1 : ℕ) + (p.2 : ℕ) = (q.1 : ℕ) + (q.2 : ℕ)

theorem OnCommonLine.symm {n : ℕ} {p q : Square n} (h : OnCommonLine p q) :
    OnCommonLine q p :=
  Or.imp Eq.symm (Or.imp Eq.symm (Or.imp Eq.symm Eq.symm)) h

/-- The `n × n` queen graph: distinct squares are adjacent when they lie on a common
row, column, diagonal or antidiagonal. -/
def queenGraph (n : ℕ) : SimpleGraph (Square n) where
  Adj p q := p ≠ q ∧ OnCommonLine p q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Main theorem.** For every `n ≥ 11`, the `n × n` queen graph has chromatic number `n`. -/
theorem chromaticNumber_queenGraph {n : ℕ} (hn : 11 ≤ n) :
    (queenGraph n).chromaticNumber = n := by
  sorry

end QueensChromatic
