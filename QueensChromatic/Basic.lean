module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The queen graph

The `n × n` queen graph has one vertex for each square `(r, c)` of an `n × n` board,
with `0 ≤ r, c < n`. Two distinct squares are adjacent when a queen on one attacks the
other, that is, when they agree in the row `r`, the column `c`, the difference `r - c`,
or the sum `r + c`.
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

end QueensChromatic
