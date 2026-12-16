module

public import QueensChromatic.Basic

/-!
# Queen colorings as functions on natural coordinates

Most constructions are easier to state as functions `C : ℕ → ℕ → α` on the
quadrant, with only the squares `r, c < n` relevant. This file relates such
functions to colorings of `queenGraph n`.
-/

@[expose] public section

namespace QueensChromatic

open SimpleGraph

/-- Squares `(r, c)` and `(r', c')` share a row, column, diagonal or antidiagonal. -/
def Attack (r c r' c' : ℕ) : Prop :=
  r = r' ∨ c = c' ∨ (r : ℤ) - c = (r' : ℤ) - c' ∨ r + c = r' + c'

/-- `C` separates every pair of distinct attacking squares of the `n × n` board. -/
def IsProper {α : Type*} (n : ℕ) (C : ℕ → ℕ → α) : Prop :=
  ∀ r c r' c', r < n → c < n → r' < n → c' < n →
    Attack r c r' c' → C r c = C r' c' → r = r' ∧ c = c'

/-- `C` is a proper coloring of the `n × n` queen graph with colors `0, …, n - 1`. -/
structure IsQueenColoring (n : ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ r c, r < n → c < n → C r c < n
  proper : IsProper n C

theorem onCommonLine_iff_attack {n : ℕ} (p q : Square n) :
    OnCommonLine p q ↔ Attack p.1 p.2 q.1 q.2 := by
  unfold OnCommonLine Attack
  simp only [Fin.val_inj]

theorem IsQueenColoring.colorable {n : ℕ} {C : ℕ → ℕ → ℕ} (h : IsQueenColoring n C) :
    (queenGraph n).Colorable n :=
  ⟨Coloring.mk (fun p => ⟨C p.1 p.2, h.lt _ _ p.1.2 p.2.2⟩) fun {p q} hpq heq => by
    obtain ⟨hne, hline⟩ := hpq
    rw [onCommonLine_iff_attack] at hline
    have := h.proper _ _ _ _ p.1.2 p.2.2 q.1.2 q.2.2 hline (Fin.val_eq_of_eq heq)
    exact hne (Prod.ext (Fin.ext this.1) (Fin.ext this.2))⟩

/-- A coloring of `queenGraph n` as a function on natural coordinates. -/
noncomputable def coloringFun {n : ℕ} (f : (queenGraph n).Coloring (Fin n)) : ℕ → ℕ → ℕ :=
  fun r c => if h : r < n ∧ c < n then f (⟨r, h.1⟩, ⟨c, h.2⟩) else 0

theorem isQueenColoring_coloringFun {n : ℕ} (f : (queenGraph n).Coloring (Fin n)) :
    IsQueenColoring n (coloringFun f) where
  lt r c hr hc := by simp [coloringFun, hr, hc]
  proper r c r' c' hr hc hr' hc' hatt heq := by
    simp only [coloringFun, hr, hc, hr', hc', and_self, dite_true, Fin.val_inj] at heq
    by_contra hne
    refine f.valid ?_ heq
    refine ⟨fun h => hne ?_, (onCommonLine_iff_attack _ _).2 hatt⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact h

theorem colorable_iff_exists {n : ℕ} :
    (queenGraph n).Colorable n ↔ ∃ C, IsQueenColoring n C :=
  ⟨fun ⟨f⟩ => ⟨_, isQueenColoring_coloringFun f⟩, fun ⟨_, h⟩ => h.colorable⟩

/-- A proper coloring with values in any type that is injective into `[0, n)` on the board
gives a queen coloring. -/
theorem IsProper.isQueenColoring {α : Type*} {n : ℕ} {C : ℕ → ℕ → α} (h : IsProper n C)
    (e : α → ℕ) (he : ∀ r c r' c', r < n → c < n → r' < n → c' < n →
      e (C r c) = e (C r' c') → C r c = C r' c')
    (hlt : ∀ r c, r < n → c < n → e (C r c) < n) :
    IsQueenColoring n (fun r c => e (C r c)) where
  lt := hlt
  proper r c r' c' hr hc hr' hc' hatt heq :=
    h r c r' c' hr hc hr' hc' hatt (he r c r' c' hr hc hr' hc' heq)

end QueensChromatic
