module

public import QueensChromatic.Basic

/-!
# The lower bound `n ≤ χ(Q_n)`

Every row of the board is a clique of size `n`.
-/

@[expose] public section

namespace QueensChromatic

open SimpleGraph

/-- The squares of row `r`. -/
def row {n : ℕ} (r : Fin n) : Finset (Square n) :=
  Finset.univ.map ⟨fun c => (r, c), fun _ _ h => (Prod.ext_iff.1 h).2⟩

theorem card_row {n : ℕ} (r : Fin n) : (row r).card = n := by
  simp [row]

theorem isClique_row {n : ℕ} (r : Fin n) : (queenGraph n).IsClique (row r : Set (Square n)) := by
  intro p hp q hq hpq
  simp only [row, Finset.coe_map, Finset.coe_univ,
    Set.image_univ, Set.mem_range] at hp hq
  obtain ⟨c, rfl⟩ := hp
  obtain ⟨c', rfl⟩ := hq
  exact ⟨hpq, Or.inl rfl⟩

theorem le_chromaticNumber_queenGraph (n : ℕ) : (n : ℕ∞) ≤ (queenGraph n).chromaticNumber := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa [card_row] using (isClique_row (⟨0, hn⟩ : Fin n)).card_le_chromaticNumber

end QueensChromatic
