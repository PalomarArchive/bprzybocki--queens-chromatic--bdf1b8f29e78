module

public import QueensChromatic.Witness.Classes

/-!
# Doublings

Let `n = 2m`. For each label `k < m` and `j < m`, two source classes give the columns
`A k j` and `B k j` in `[0, m)`. The palette `{2k, 2k + 1}` covers the squares `(x, 2 A k j)` and
`(x, 2 B k j + 1)` in the rows `x = 2j` and `x = n - 1 - 2j`. Class `2k` takes one of them in
each row, chosen by bit `j` of `bits k`, and class `2k + 1` is its reflection `x ↦ n - 1 - x`.

The rows partition when `A · j` and `B · j` are injective (`colorable_of_doubling`). A
reflection preserves queen attacks, so only class `2k` needs a check
(`Witness/SwarDbl.lean` checks it packed).

The doubling of `construct_doubling.py` is the transpose of this one, so the rows here are its
columns.
-/

@[expose] public section

namespace QueensChromatic

/-! ### One doubled class -/

/-- Two squares on different lines of all three kinds. -/
def Apart (n x c x' c' : ℕ) : Prop :=
  c ≠ c' ∧ n + x + c ≠ n + x' + c' ∧ 4 * n + x - c ≠ 4 * n + x' - c'

/-- Bit `j` of `bits`. -/
def dbit (bits j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight bits j) 1) 1

/-- The column in row `2j` (`s = false`) or in row `n - 1 - 2j` (`s = true`). -/
def dcol (A B : ℕ → ℕ) (bits j : ℕ) (s : Bool) : ℕ :=
  Bool.rec (Bool.rec (2 * A j) (2 * B j + 1) (dbit bits j))
    (Bool.rec (2 * B j + 1) (2 * A j) (dbit bits j)) s

/-- The row `2j` (`s = false`) or `n - 1 - 2j` (`s = true`). -/
def drow (n j : ℕ) (s : Bool) : ℕ := Bool.rec (2 * j) (n - 1 - 2 * j) s

/-! ### The doubling lemma -/

/-- The doubled class `2k` as a function of the row. -/
def dclass (n : ℕ) (A B : ℕ → ℕ) (bits x : ℕ) : ℕ :=
  if x % 2 = 0 then dcol A B bits (x / 2) false else dcol A B bits ((n - 1 - x) / 2) true

theorem dclass_drow {m : ℕ} {A B : ℕ → ℕ} {bits j : ℕ} (hj : j < m) (s : Bool) :
    dclass (2 * m) A B bits (drow (2 * m) j s) = dcol A B bits j s := by
  cases s
  · simp [dclass, drow]
  · have h1 : (2 * m - 1 - 2 * j) % 2 = 1 := by omega
    have h2 : (2 * m - 1 - (2 * m - 1 - 2 * j)) / 2 = j := by omega
    simp only [dclass, drow, h1, h2]
    rfl

/-- Every row is `drow j s` for some `j < m`. -/
theorem exists_drow {m x : ℕ} (hx : x < 2 * m) :
    ∃ j s, j < m ∧ drow (2 * m) j s = x ∧
      (x % 2 = 0 → j = x / 2 ∧ s = false) ∧ (x % 2 = 1 → j = (2 * m - 1 - x) / 2 ∧ s = true) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact ⟨x / 2, false, by omega, by simp [drow]; omega, fun _ => ⟨rfl, rfl⟩,
      fun h' => by omega⟩
  · exact ⟨(2 * m - 1 - x) / 2, true, by omega, by simp [drow]; omega, fun h' => by omega,
      fun _ => ⟨rfl, rfl⟩⟩

/-- The two columns of palette `k` in a row. -/
theorem dcol_cases (A B : ℕ → ℕ) (bits j : ℕ) (s : Bool) :
    (dcol A B bits j s = 2 * A j ∧ dcol A B bits j (!s) = 2 * B j + 1) ∨
      (dcol A B bits j s = 2 * B j + 1 ∧ dcol A B bits j (!s) = 2 * A j) := by
  unfold dcol
  cases dbit bits j <;> cases s <;> simp

theorem drow_not (m j : ℕ) (s : Bool) (hj : j < m) :
    drow (2 * m) j (!s) = 2 * m - 1 - drow (2 * m) j s := by
  cases s
  · simp only [drow, Bool.not_false]
  · simp only [drow, Bool.not_true]
    omega

/-- **Doublings**, from the columns in range and the squares of each doubled class apart. -/
theorem colorable_of_doubling {m : ℕ} {A B : ℕ → ℕ → ℕ} {bits : ℕ → ℕ}
    (hA : ∀ j k k', j < m → k < m → k' < m → A k j = A k' j → k = k')
    (hB : ∀ j k k', j < m → k < m → k' < m → B k j = B k' j → k = k')
    (hlt : ∀ k j s, k < m → j < m → dcol (A k) (B k) (bits k) j s < 2 * m)
    (hap : ∀ k j s j' s', k < m → j < m → j' < m → (j ≠ j' ∨ s ≠ s') →
      Apart (2 * m) (drow (2 * m) j s) (dcol (A k) (B k) (bits k) j s) (drow (2 * m) j' s')
        (dcol (A k) (B k) (bits k) j' s')) :
    (queenGraph (2 * m)).Colorable (2 * m) := by
  -- Label `k`, side `s` and step `j` give the square in row `drow j s` of class `2k`.
  let C : ℕ → ℕ → Bool → ℕ := fun k j s => dcol (A k) (B k) (bits k) j s
  have hlt : ∀ k j s, k < m → j < m → C k j s < 2 * m := hlt
  have hap : ∀ k j s j' s', k < m → j < m → j' < m → (j ≠ j' ∨ s ≠ s') →
      Apart (2 * m) (drow (2 * m) j s) (C k j s) (drow (2 * m) j' s') (C k j' s') := hap
  have hinj : ∀ j k k' s s', j < m → k < m → k' < m → C k j s = C k' j s' → k = k' ∧ s = s' := by
    intro j k k' s s' hj hk hk' e
    have h1 := dcol_cases (A k) (B k) (bits k) j s
    have h2 := dcol_cases (A k') (B k') (bits k') j s'
    simp only [C] at e
    have hkk : k = k' := by
      rcases h1 with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rcases h2 with ⟨a2, -⟩ | ⟨a2, -⟩
      · exact hA j k k' hj hk hk' (by omega)
      · omega
      · omega
      · exact hB j k k' hj hk hk' (by omega)
    subst hkk
    refine ⟨rfl, ?_⟩
    by_contra hne
    have : s' = !s := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hne
    subst this
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> omega
  -- Class `κ` is class `2 (κ / 2)`, reflected when `κ` is odd.
  let σ : ℕ → ℕ → ℕ := fun κ x =>
    if κ % 2 = 0 then dclass (2 * m) (A (κ / 2)) (B (κ / 2)) (bits (κ / 2)) x
    else dclass (2 * m) (A (κ / 2)) (B (κ / 2)) (bits (κ / 2)) (2 * m - 1 - x)
  let side : ℕ → Bool → Bool := fun κ s => if κ % 2 = 0 then s else !s
  have hσ : ∀ κ j s, j < m → σ κ (drow (2 * m) j s) = C (κ / 2) j (side κ s) := by
    intro κ j s hj
    simp only [σ, side, C]
    split_ifs
    · exact dclass_drow hj s
    · rw [← drow_not m j s hj, dclass_drow hj]
  have hrow : ∀ κ j s, j < m → drow (2 * m) j (side κ s) =
      if κ % 2 = 0 then drow (2 * m) j s else 2 * m - 1 - drow (2 * m) j s := by
    intro κ j s hj
    simp only [side]
    split_ifs
    · rfl
    · exact drow_not m j s hj
  have hside : ∀ κ s s', side κ s = side κ s' → s = s' := by
    intro κ s s' h
    simp only [side] at h
    split_ifs at h
    · exact h
    · cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)
  have hdr : ∀ j s, j < m → drow (2 * m) j s < 2 * m := fun j s hj => by
    cases s <;> simp only [drow] <;> omega
  -- Distinct rows of one class give distinct steps or sides.
  have hne : ∀ κ j s j' s', j < m → j' < m → drow (2 * m) j s ≠ drow (2 * m) j' s' →
      (j ≠ j' ∨ side κ s ≠ side κ s') := by
    intro κ j s j' s' hj hj' h
    by_contra hc
    push Not at hc
    obtain ⟨rfl, hs'⟩ := hc
    exact h (by rw [hside κ s s' hs'])
  refine ClassFamily.colorable (σ := σ) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro κ x hκ hx
    obtain ⟨j, s, hj, rfl, -⟩ := exists_drow hx
    rw [hσ κ j s hj]
    exact hlt _ _ _ (by omega) hj
  · intro x κ κ' hx hκ hκ' e
    obtain ⟨j, s, hj, rfl, -⟩ := exists_drow hx
    rw [hσ κ j s hj, hσ κ' j s hj] at e
    obtain ⟨h1, h2⟩ := hinj j _ _ _ _ hj (by omega) (by omega) e
    have : κ % 2 = κ' % 2 := by
      simp only [side] at h2
      split_ifs at h2 <;> first | omega | (cases s <;> simp at h2)
    omega
  all_goals intro κ x x' hκ hx hx' e
  all_goals
    obtain ⟨j, s, hj, rfl, -⟩ := exists_drow hx
    obtain ⟨j', s', hj', rfl, -⟩ := exists_drow hx'
    rw [hσ κ j s hj, hσ κ j' s' hj'] at e
    by_contra hxx
    have A0 := hap (κ / 2) j (side κ s) j' (side κ s') (by omega) hj hj' (hne κ j s j' s' hj hj' hxx)
    have r1 := hrow κ j s hj
    have r2 := hrow κ j' s' hj'
    have b1 := hdr j s hj
    have b2 := hdr j' s' hj'
    have c1 := hlt (κ / 2) j (side κ s) (by omega) hj
    have c2 := hlt (κ / 2) j' (side κ s') (by omega) hj'
    obtain ⟨A1, A2, A3⟩ := A0
    generalize C (κ / 2) j (side κ s) = c at *
    generalize C (κ / 2) j' (side κ s') = c' at *
    generalize drow (2 * m) j (side κ s) = y at *
    generalize drow (2 * m) j' (side κ s') = y' at *
    generalize drow (2 * m) j s = x at *
    generalize drow (2 * m) j' s' = x' at *
    split_ifs at r1 r2 <;> omega

end QueensChromatic
