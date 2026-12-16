module

public import QueensChromatic.Coverage
public import QueensChromatic.Boards
public import QueensChromatic.Doublings
public import QueensChromatic.Lifts
public import QueensChromatic.MixedCuts

/-!
# Finite witnesses for the target orders

Each of the 154 target orders has a finite witness: an explicit board
(`QueensChromatic.Boards`), a one-axis doubling (`QueensChromatic.Doublings`), a chain of
reflection lifts (`QueensChromatic.Lifts`), or a set of mixed cut records
(`QueensChromatic.MixedCuts`). Checking these witnesses is the computational part of the proof.
-/

@[expose] public section

namespace QueensChromatic

/-- Every target order has a witness of one of the four kinds. -/
theorem targets_witnessed : ∀ n ∈ targets,
    n ∈ boardOrders ∨ n ∈ doublingOrders ∨ n ∈ liftOrders ∨ n ∈ mixedOrders := by
  decide +kernel

/-- Every target order has an `n`-coloring. -/
theorem colorable_target {n : ℕ} (h : n ∈ targets) : (queenGraph n).Colorable n := by
  rcases targets_witnessed n h with hb | hd | hl | hm
  · exact boards_witnessed n hb
  · exact doublings_witnessed n hd
  · exact lifts_witnessed n hl
  · exact mixed_witnessed n hm

end QueensChromatic
