module

public import QueensChromatic.Witness.SwarLift

/-!
# Packed checks of doublings

The doubled class `2k` of a doubling of order `n = 2m` (`Doubling.lean`) computed at once, in
fields of 16 bits: field `j` holds the square in row `2j` and field `m + j` the square in row
`n - 1 - 2j`. Sorting the columns, the sums and the differences shows the squares apart.

The sources are of order `m = 3m₁`. Color `t + m₁ s` lies at column
`((s + c j) mod 3) m₁ + (t + δ j) mod m₁` in row `j` (`scol`), reflected or not. Each row is a
permutation of the colors for any `δ j < m₁` and any `c`, so `δ` and `c` are data: one vector
`δ` and one vector `c` for each `t < m₁`.
-/

@[expose] public section

namespace QueensChromatic

/-! ### Comparisons -/

/-- `1` in the fields of `x` at least those of `C`, else `0`; `G` holds `2 ^ 15` in every
field. -/
def pge (G C x : ℕ) : ℕ := Nat.shiftRight (Nat.land (Nat.sub (Nat.add x G) C) G) 15

theorem pge_eq {n c : ℕ} {X : ℕ → ℕ} (hX : ∀ i, i < n → X i < 2 ^ 15) (hc : c ≤ 2 ^ 15) :
    pge (pkw 16 (fun _ => 2 ^ 15) n) (pkw 16 (fun _ => c) n) (pkw 16 X n) =
      pkw 16 (fun i => if c ≤ X i then 1 else 0) n := by
  have bG : Bnd 16 (fun _ => 2 ^ 15) n := fun _ _ => by norm_num
  let u : ℕ → ℕ := fun i => X i + 2 ^ 15 - c
  have hu : Bnd 16 u n := fun i h => by
    have := hX i h; show X i + 2 ^ 15 - c < 2 ^ 16; omega
  have e1 : Nat.sub (Nat.add (pkw 16 X n) (pkw 16 (fun _ => 2 ^ 15) n)) (pkw 16 (fun _ => c) n) =
      pkw 16 u n := by
    change pkw 16 X n + pkw 16 _ n - pkw 16 _ n = _
    rw [pkw_add]
    exact pkw_sub fun i h => by omega
  have e2 : Nat.land (pkw 16 u n) (pkw 16 (fun _ => 2 ^ 15) n) =
      2 ^ 15 * pkw 16 (fun i => ((u i).testBit 15).toNat) n := by
    change pkw 16 u n &&& _ = _
    rw [pkw_land hu bG, pkw_mul]
    exact pkw_congr fun i _ => by rw [Nat.and_comm, Nat.two_pow_and]
  unfold pge
  rw [e1, e2]
  change (2 ^ 15 * pkw 16 _ n) >>> 15 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 15)]
  refine pkw_congr fun i hi => ?_
  have := hX i hi
  have key : (X i + 2 ^ 15 - c) / 2 ^ 15 % 2 = if c ≤ X i then 1 else 0 := by
    rw [show (2 : ℕ) ^ 15 = 32768 from rfl] at *
    split_ifs <;> omega
  simp only [u]
  rw [Nat.testBit_eq_decide_div_mod_eq, key]
  split_ifs <;> rfl

/-! ### The sources -/

/-- The column of color `t + m₁ s` in row `j` of a source of order `3 m₁`, reflected when
`fr`. -/
def scol (m1 : ℕ) (fr : Bool) (δ c : ℕ → ℕ) (t s j : ℕ) : ℕ :=
  rf fr (3 * m1) ((s + c j) % 3 * m1 + (t + δ j) % m1)

theorem scol_lt {m1 : ℕ} (hm1 : 0 < m1) (fr : Bool) (δ c : ℕ → ℕ) (t s j : ℕ) :
    scol m1 fr δ c t s j < 3 * m1 := by
  refine rf_lt _ ?_
  have h1 : (s + c j) % 3 * m1 ≤ 2 * m1 :=
    Nat.mul_le_mul_right m1 (by have := Nat.mod_lt (s + c j) (show 0 < 3 by decide); omega)
  have h2 := Nat.mod_lt (t + δ j) hm1
  omega

/-- The source column of color `k`, with the vector `c` of `t` in the word `cw t`. -/
def scolK (m1 : ℕ) (fr : Bool) (δ : ℕ → ℕ) (cw : ℕ → ℕ) (k j : ℕ) : ℕ :=
  scol m1 fr δ (fw 2 (cw (k % m1))) (k % m1) (k / m1) j

theorem scolK_inj {m1 : ℕ} (hm1 : 0 < m1) (fr : Bool) (δ : ℕ → ℕ) (cw : ℕ → ℕ) {k k' j : ℕ}
    (hk : k < 3 * m1) (hk' : k' < 3 * m1) (h : scolK m1 fr δ cw k j = scolK m1 fr δ cw k' j) :
    k = k' := by
  unfold scolK scol at h
  have l1 : (k / m1 + fw 2 (cw (k % m1)) j) % 3 * m1 + (k % m1 + δ j) % m1 < 3 * m1 := by
    have := scol_lt hm1 false δ (fw 2 (cw (k % m1))) (k % m1) (k / m1) j; exact this
  have l2 : (k' / m1 + fw 2 (cw (k' % m1)) j) % 3 * m1 + (k' % m1 + δ j) % m1 < 3 * m1 := by
    have := scol_lt hm1 false δ (fw 2 (cw (k' % m1))) (k' % m1) (k' / m1) j; exact this
  rw [rf_eq, rf_eq] at h
  have h' : (k / m1 + fw 2 (cw (k % m1)) j) % 3 * m1 + (k % m1 + δ j) % m1 =
      (k' / m1 + fw 2 (cw (k' % m1)) j) % 3 * m1 + (k' % m1 + δ j) % m1 := by
    split_ifs at h <;> omega
  have hj := Nat.mod_lt (k % m1 + δ j) hm1
  have hj' := Nat.mod_lt (k' % m1 + δ j) hm1
  have e1 : (k % m1 + δ j) % m1 = (k' % m1 + δ j) % m1 := by
    have := congrArg (· % m1) h'
    simpa only [Nat.mul_add_mod_of_lt hj, Nat.mul_add_mod_of_lt hj'] using this
  have ht : k % m1 = k' % m1 := by
    have := Nat.ModEq.add_right_cancel' _ e1
    rwa [Nat.ModEq, Nat.mod_mod, Nat.mod_mod] at this
  rw [ht, Nat.add_right_cancel_iff] at h'
  have e2 := Nat.eq_of_mul_eq_mul_right hm1 h'
  have hs : k / m1 < 3 := (Nat.div_lt_iff_lt_mul hm1).2 (by omega)
  have hs' : k' / m1 < 3 := (Nat.div_lt_iff_lt_mul hm1).2 (by omega)
  have hss : k / m1 = k' / m1 := by
    generalize fw 2 (cw (k' % m1)) j = c at e2
    generalize k / m1 = a at e2 hs ⊢
    generalize k' / m1 = b at e2 hs' ⊢
    omega
  rw [← Nat.mod_add_div k m1, ← Nat.mod_add_div k' m1, ht, hss]

/-- The source columns of color `t + m₁ s` in the rows `j < m`; `DL` holds `δ`, `CW` holds `c`
in fields of two bits. -/
def svec (ones m1 m : ℕ) (fr : Bool) (DL CW : ℕ) (ms : List (ℕ × ℕ)) (t s : ℕ) : ℕ :=
  let G := pE ones m 32768
  let Y := Nat.add (pE ones m t) DL
  let JJ := Nat.sub Y (Nat.mul (pge G (pE ones m m1) Y) m1)
  let Z := Nat.add (pE ones m s) (cvec 2 m CW ms)
  let b := Nat.sub Z (Nat.mul (pge G (pE ones m 3) Z) 3)
  prf fr (pE ones m (Nat.sub m 1)) (Nat.add (Nat.mul b m1) JJ)

theorem pkw_mul_right (F : ℕ → ℕ) (n c : ℕ) : Nat.mul (pkw 16 F n) c = pkw 16 (fun i => c * F i) n := by
  change pkw 16 F n * c = _
  rw [Nat.mul_comm, pkw_mul]

theorem svec_eq {N m1 m d : ℕ} (hm : m = 3 * m1) (hm1 : 0 < m1) (hd : m ≤ 2 ^ d) (hN : m ≤ N)
    (h15 : 2 * m1 ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (fr : Bool)
    {δ : ℕ → ℕ} (hδ : ∀ j, j < m → δ j < m1) {DL : ℕ} (hDL : DL = pkw 16 δ m) (CW : ℕ) {t s : ℕ}
    (ht : t < m1) (hs : s < 3) :
    svec (pkw 16 (fun _ => 1) N) m1 m fr DL CW ms t s = pkw 16 (scol m1 fr δ (fw 2 CW) t s) m := by
  unfold svec
  simp only
  have hG : (32768 : ℕ) = 2 ^ 15 := rfl
  rw [pE_eq hN, pE_eq hN, pE_eq hN, pE_eq hN, pE_eq hN, pE_eq hN, hDL, cvec_eq (by decide) hd hms,
    hG, show Nat.sub m 1 = m - 1 from rfl,
    show Nat.add (pkw 16 (fun _ => t) m) (pkw 16 δ m) = pkw 16 (fun j => t + δ j) m
      from pkw_add _ _ _ _,
    show Nat.add (pkw 16 (fun _ => s) m) (pkw 16 (fw 2 CW) m) = pkw 16 (fun j => s + fw 2 CW j) m
      from pkw_add _ _ _ _,
    pge_eq (c := m1) (X := fun j => t + δ j) (fun j hj => by
      have := hδ j hj; show t + δ j < 2 ^ 15; omega) (by omega),
    pge_eq (c := 3) (X := fun j => s + fw 2 CW j) (fun j hj => by
      have := fw_lt 2 CW j; rw [show (2 : ℕ) ^ 2 = 4 from rfl] at this; show s + fw 2 CW j < 2 ^ 15
      omega) (by decide),
    pkw_mul_right, pkw_mul_right,
    show Nat.sub (pkw 16 (fun j => t + δ j) m) (pkw 16 (fun i => m1 * if m1 ≤ t + δ i then 1 else 0) m) =
      pkw 16 (fun j => t + δ j - m1 * if m1 ≤ t + δ j then 1 else 0) m
      from pkw_sub fun i _ => by split_ifs <;> omega,
    show Nat.sub (pkw 16 (fun j => s + fw 2 CW j) m) (pkw 16 (fun i => 3 * if 3 ≤ s + fw 2 CW i then 1 else 0) m) =
      pkw 16 (fun j => s + fw 2 CW j - 3 * if 3 ≤ s + fw 2 CW j then 1 else 0) m
      from pkw_sub fun i _ => by split_ifs <;> omega,
    pkw_mul_right,
    show Nat.add (pkw 16 (fun i => m1 * (s + fw 2 CW i - 3 * if 3 ≤ s + fw 2 CW i then 1 else 0)) m)
      (pkw 16 (fun j => t + δ j - m1 * if m1 ≤ t + δ j then 1 else 0) m) =
      pkw 16 (fun j => m1 * (s + fw 2 CW j - 3 * if 3 ≤ s + fw 2 CW j then 1 else 0) +
        (t + δ j - m1 * if m1 ≤ t + δ j then 1 else 0)) m from pkw_add _ _ _ _]
  have hval : ∀ j, j < m → m1 * (s + fw 2 CW j - 3 * if 3 ≤ s + fw 2 CW j then 1 else 0) +
      (t + δ j - m1 * if m1 ≤ t + δ j then 1 else 0) = (s + fw 2 CW j) % 3 * m1 + (t + δ j) % m1 := by
    intro j hj
    have hc := fw_lt 2 CW j
    rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hc
    have hδj := hδ j hj
    have e1 : (s + fw 2 CW j - 3 * if 3 ≤ s + fw 2 CW j then 1 else 0) = (s + fw 2 CW j) % 3 := by
      split_ifs <;> omega
    have e2 : (t + δ j - m1 * if m1 ≤ t + δ j then 1 else 0) = (t + δ j) % m1 := by
      split_ifs with h
      · rw [Nat.mul_one, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mul_zero, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2, Nat.mul_comm]
  rw [pkw_congr hval, prf_eq fr (N := m) (fun j _ => by
    have := scol_lt hm1 false δ (fw 2 CW) t s j; rw [← hm] at this; exact this)]
  refine pkw_congr fun j _ => ?_
  unfold scol
  rw [rf_eq, hm]

/-! ### Doubled classes -/

/-- The check of a doubled class: `VA`, `VB` hold the source columns `A j`, `B j`, `j < m`; `RW`
the rows of the fields and `W` the bits choosing the squares. -/
def dchk (ones : ℕ) (net : List (ℕ × ℕ)) (m RW VA VB W : ℕ) (ms : List (ℕ × ℕ)) : Bool :=
  let o := pOnes ones m
  let D := dvec 1 0 m W ms o
  let a := Nat.mul 2 VA
  let b := Nat.add (Nat.mul 2 VB) o
  let C := joinL m [psel D a b, psel D b a]
  let n := Nat.mul 2 m
  sortOK n ones net C && sortOK n ones net (Nat.add RW C) &&
    sortOK n ones net (Nat.sub (Nat.add RW (pE ones n (Nat.sub n 1))) C)

/-- The row of field `p`. -/
def drowF (m p : ℕ) : ℕ := drow (2 * m) (p % m) (decide (m ≤ p))

theorem drowF_lt {m p : ℕ} (hp : p < 2 * m) : drowF m p < 2 * m := by
  have hm : 0 < m := by omega
  have := Nat.mod_lt p hm
  unfold drowF drow
  cases decide (m ≤ p) <;> simp only <;> omega

theorem dchk_spec {N0 m d : ℕ} (hm : 0 < m) (hd : m ≤ 2 ^ d) (h2 : 2 * m ≤ N0)
    (h15 : 4 * m ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 1 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) {A B : ℕ → ℕ}
    (hA : ∀ j, j < m → A j < m) (hB : ∀ j, j < m → B j < m) {RW VA VB : ℕ}
    (hRW : RW = pkw 16 (drowF m) (2 * m)) (hVA : VA = pkw 16 A m) (hVB : VB = pkw 16 B m) (W : ℕ)
    (h : dchk (pkw 16 (fun _ => 1) N0) net m RW VA VB W ms = true) :
    ∀ j s j' s', j < m → j' < m → (j ≠ j' ∨ s ≠ s') →
      Apart (2 * m) (drow (2 * m) j s) (dcol A B W j s) (drow (2 * m) j' s') (dcol A B W j' s') := by
  -- The squares of the fields.
  let col : ℕ → ℕ := fun p => dcol A B W (p % m) (decide (m ≤ p))
  have hcol : ∀ p, p < 2 * m → col p < 2 * m := fun p hp => by
    have := hA (p % m) (Nat.mod_lt p hm)
    have := hB (p % m) (Nat.mod_lt p hm)
    simp only [col]
    rcases dcol_cases A B W (p % m) (decide (m ≤ p)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have hD : dvec 1 0 m W ms (pOnes (pkw 16 (fun _ => 1) N0) m) =
      pkw 16 (fun i => (dbit W i).toNat) m := by
    rw [pOnes_eq (by omega), dvec_eq (by decide) (by decide) hd hms]
    exact pkw_congr fun i _ => by rw [dbit_toNat]; simp
  have bA2 : ∀ j, j < m → 2 * A j < 2 * m := fun j hj => by have := hA j hj; omega
  have bB2 : ∀ j, j < m → 2 * B j + 1 < 2 * m := fun j hj => by have := hB j hj; omega
  have ha : Nat.mul 2 VA = pkw 16 (fun j => 2 * A j) m := by rw [hVA]; exact pkw_mul _ _ _ _
  have hb : Nat.add (Nat.mul 2 VB) (pOnes (pkw 16 (fun _ => 1) N0) m) =
      pkw 16 (fun j => 2 * B j + 1) m := by
    rw [hVB, pOnes_eq (by omega)]
    change 2 * pkw 16 B m + _ = _
    rw [pkw_mul, pkw_add]
  have b16 : ∀ {F : ℕ → ℕ}, (∀ j, j < m → F j < 2 * m) → Bnd 16 F m := fun h =>
    bnd_lt (by omega) h
  have hlo : psel (pkw 16 (fun i => (dbit W i).toNat) m) (pkw 16 (fun j => 2 * A j) m)
      (pkw 16 (fun j => 2 * B j + 1) m) = pkw 16 (fun j => dcol A B W j false) m := by
    rw [psel_eq (fun i _ => Bool.toNat_lt _) (b16 bA2) (b16 bB2)]
    refine pkw_congr fun j _ => ?_
    unfold dcol
    cases dbit W j <;> rfl
  have hhi : psel (pkw 16 (fun i => (dbit W i).toNat) m) (pkw 16 (fun j => 2 * B j + 1) m)
      (pkw 16 (fun j => 2 * A j) m) = pkw 16 (fun j => dcol A B W j true) m := by
    rw [psel_eq (fun i _ => Bool.toNat_lt _) (b16 bB2) (b16 bA2)]
    refine pkw_congr fun j _ => ?_
    unfold dcol
    cases dbit W j <;> rfl
  have hC : joinL m [pkw 16 (fun j => dcol A B W j false) m, pkw 16 (fun j => dcol A B W j true) m] =
      pkw 16 col (2 * m) := by
    rw [joinL_eq2 hm (fun s j => dcol A B W j (decide (s = 1)))
      (a := pkw 16 (fun j => dcol A B W j false) m) (b := pkw 16 (fun j => dcol A B W j true) m)
      (by simp) (by simp) (fun s _ => b16 fun j hj => by
      rcases dcol_cases A B W j (decide (s = 1)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact bA2 j hj
      · exact bB2 j hj)]
    refine pkw_congr fun p hp => ?_
    simp only [col]
    have h1 : p / m < 2 := slot_lt hm hp
    have h2 : 1 ≤ p / m ↔ m ≤ p := by rw [Nat.le_div_iff_mul_le hm, Nat.one_mul]
    congr 1
    by_cases hmp : m ≤ p
    · have := h2.2 hmp
      simp only [hmp, decide_true, decide_eq_true_eq]
      omega
    · have : ¬ 1 ≤ p / m := fun h => hmp (h2.1 h)
      simp only [hmp, decide_false, decide_eq_false_iff_not]
      omega
  unfold dchk at h
  simp only at h
  rw [hD, ha, hb, hlo, hhi, hC, hRW, show Nat.mul 2 m = 2 * m from rfl, pE_eq h2,
    show Nat.sub (2 * m) 1 = 2 * m - 1 from rfl,
    show Nat.add (pkw 16 (drowF m) (2 * m)) (pkw 16 col (2 * m)) =
      pkw 16 (fun p => drowF m p + col p) (2 * m) from pkw_add _ _ _ _,
    show Nat.add (pkw 16 (drowF m) (2 * m)) (pkw 16 (fun _ => 2 * m - 1) (2 * m)) =
      pkw 16 (fun p => drowF m p + (2 * m - 1)) (2 * m) from pkw_add _ _ _ _,
    show Nat.sub (pkw 16 (fun p => drowF m p + (2 * m - 1)) (2 * m)) (pkw 16 col (2 * m)) =
      pkw 16 (fun p => drowF m p + (2 * m - 1) - col p) (2 * m)
      from pkw_sub fun p hp => by have := hcol p hp; omega] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2'⟩, h3⟩ := h
  have i1 := sortOK_spec h2 hnet (fun p hp => by have := hcol p hp; omega) h1
  have i2 := sortOK_spec h2 hnet (fun p hp => by
    have := hcol p hp; have := drowF_lt hp; omega) h2'
  have i3 := sortOK_spec h2 hnet (fun p hp => by
    have := hcol p hp; have := drowF_lt hp; omega) h3
  -- Back to steps and sides.
  intro j s j' s' hj hj' hne
  let p := j + m * s.toNat
  let p' := j' + m * s'.toNat
  have hp : p < 2 * m := by cases s <;> simp [p] <;> omega
  have hp' : p' < 2 * m := by cases s' <;> simp [p'] <;> omega
  have k1 : p % m = j ∧ decide (m ≤ p) = s := by
    cases s <;> simp [p, Nat.mod_eq_of_lt hj]; omega
  have k2 : p' % m = j' ∧ decide (m ≤ p') = s' := by
    cases s' <;> simp [p', Nat.mod_eq_of_lt hj']; omega
  have hpp : p ≠ p' := fun e => by
    rcases hne with hne | hne
    · exact hne (k1.1 ▸ k2.1 ▸ congrArg (· % m) e)
    · exact hne (k1.2 ▸ k2.2 ▸ congrArg (fun q => decide (m ≤ q)) e)
  have r1 : drowF m p = drow (2 * m) j s := by unfold drowF; rw [k1.1, k1.2]
  have r2 : drowF m p' = drow (2 * m) j' s' := by unfold drowF; rw [k2.1, k2.2]
  have c1 : col p = dcol A B W j s := by simp only [col]; rw [k1.1, k1.2]
  have c2 : col p' = dcol A B W j' s' := by simp only [col]; rw [k2.1, k2.2]
  have l1 := hcol p hp
  have l2 := hcol p' hp'
  have g1 : col p ≠ col p' := fun e => hpp (i1 p p' hp hp' e)
  have g2 : drowF m p + col p ≠ drowF m p' + col p' := fun e => hpp (i2 p p' hp hp' e)
  have g3 : drowF m p + (2 * m - 1) - col p ≠ drowF m p' + (2 * m - 1) - col p' :=
    fun e => hpp (i3 p p' hp hp' e)
  rw [r1, r2, c1, c2] at *
  refine ⟨g1, fun e => g2 (by omega), fun e => g3 (by omega)⟩

/-! ### Doublings -/

/-- Entry `i` of an array of words of `w` bits in chunks of `c` words: the word in the low
bits. -/
def arr (L : List ℕ) (w c i : ℕ) : ℕ := Nat.shiftRight (L.getD (Nat.div i c) 0) (Nat.mul w (Nat.mod i c))

/-- The check of the doubled class `2k`: the first source is `scolK` with `δ` in `DA` and the
words `c` in `CA`, the second the same for the matched label `fw 16 PM k`; the bits of `k` are
in `BT`. -/
def dclsChk (ones : ℕ) (net : List (ℕ × ℕ)) (m m1 RW : ℕ) (frA frB : Bool) (DA DB : ℕ)
    (CA CB : List ℕ) (cc PM : ℕ) (BT : List ℕ) (bc : ℕ) (ms1 ms2 : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  let k' := Nat.mod (Nat.shiftRight PM (Nat.mul 16 k)) 65536
  dchk ones net m RW
    (svec ones m1 m frA DA (arr CA (Nat.mul 2 m) cc (Nat.mod k m1)) ms2 (Nat.mod k m1) (Nat.div k m1))
    (svec ones m1 m frB DB (arr CB (Nat.mul 2 m) cc (Nat.mod k' m1)) ms2 (Nat.mod k' m1) (Nat.div k' m1))
    (arr BT m bc k) ms1

theorem fw16_eq (x k : ℕ) : Nat.mod (Nat.shiftRight x (Nat.mul 16 k)) 65536 = fw 16 x k := by
  change (x >>> (16 * k)) % 65536 = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

/-- **Doublings of sources of order `3 m₁`**, from packed checks of `nb` blocks of `B`
labels. -/
theorem colorable_of_pkDoubling {N0 n m m1 d B nb : ℕ} (hn : n = 2 * m) (hm : m = 3 * m1)
    (hm1 : 0 < m1) (hd : m ≤ 2 ^ d) (h2 : 2 * m ≤ N0) (h15 : 4 * m ≤ 2 ^ 15)
    {ms1 ms2 : List (ℕ × ℕ)} (hms1 : sprChk 1 d 0 ms1 = true) (hms2 : sprChk 2 d 0 ms2 = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) {ones : ℕ}
    (hones : ones = pkw 16 (fun _ => 1) N0) {RW : ℕ}
    (hRW : RW = pkw 16 (drowF m) (2 * m)) (frA frB : Bool) {DA DB : ℕ} {δA δB : ℕ → ℕ}
    (hDA : DA = pkw 16 δA m) (hDB : DB = pkw 16 δB m) (hδA : ∀ j, j < m → δA j < m1)
    (hδB : ∀ j, j < m → δB j < m1) (CA CB : List ℕ) (cc : ℕ) {PM : ℕ} (hPM : PM < 2 ^ (16 * m))
    (hpl : ∀ k, k < m → fw 16 PM k < m) (hpi : sortOK m ones net PM = true) (BT : List ℕ) (bc : ℕ)
    (hcover : m ≤ nb * B)
    (hc : ∀ i, i < nb → blk 1 (fun k _ => dclsChk ones net m m1 RW frA frB DA DB CA CB cc PM BT bc
      ms1 ms2 k) (i * B) (min B (m - i * B)) = true) :
    (queenGraph n).Colorable n := by
  subst hn hones
  have hm0 : 0 < m := by omega
  have g2 : ∀ k k', k < m → k' < m → fw 16 PM k = fw 16 PM k' → k = k' := by
    rw [eq_pkw hPM] at hpi
    exact sortOK_spec (by omega) hnet (fun k hk => by have := hpl k hk; omega) hpi
  let A : ℕ → ℕ → ℕ := fun k j => scolK m1 frA δA (arr CA (2 * m) cc) k j
  let Bf : ℕ → ℕ → ℕ := fun k j => scolK m1 frB δB (arr CB (2 * m) cc) (fw 16 PM k) j
  have hAl : ∀ k j, A k j < m := fun k j => by
    rw [hm]; exact scol_lt hm1 _ _ _ _ _ _
  have hBl : ∀ k j, Bf k j < m := fun k j => by
    rw [hm]; exact scol_lt hm1 _ _ _ _ _ _
  have hAi : ∀ j k k', j < m → k < m → k' < m → A k j = A k' j → k = k' :=
    fun j k k' _ hk hk' h => scolK_inj hm1 frA δA _ (by omega) (by omega) h
  have hBi : ∀ j k k', j < m → k < m → k' < m → Bf k j = Bf k' j → k = k' :=
    fun j k k' _ hk hk' h => g2 k k' hk hk'
      (scolK_inj hm1 frB δB _ (by have := hpl k hk; omega) (by have := hpl k' hk'; omega) h)
  refine colorable_of_doubling (A := A) (B := Bf) (bits := arr BT m bc) hAi hBi
    (fun k j s _ hj => ?_) (fun k j s j' s' hk hj hj' hne => ?_)
  · have := hAl k j
    have := hBl k j
    rcases dcol_cases (A k) (Bf k) (arr BT m bc k) j s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  · have hB0 : 0 < B := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hcover; omega
    have e := Nat.div_add_mod' k B
    have hi : k / B < nb := (Nat.div_lt_iff_lt_mul hB0).2 (by omega)
    have hkB := Nat.mod_lt k hB0
    have hh := blk_spec (hc (k / B) hi) (k % B) 0 (by
      have : k / B * B + k % B < m := by omega
      omega) (by decide)
    rw [e] at hh
    unfold dclsChk at hh
    simp only [fw16_eq] at hh
    have hk1 : k % m1 < m1 := Nat.mod_lt k hm1
    have hk2 : k / m1 < 3 := (Nat.div_lt_iff_lt_mul hm1).2 (by omega)
    have hp1 : fw 16 PM k % m1 < m1 := Nat.mod_lt _ hm1
    have hp2 : fw 16 PM k / m1 < 3 := (Nat.div_lt_iff_lt_mul hm1).2 (by have := hpl k hk; omega)
    exact dchk_spec hm0 hd h2 h15 hms1 hnet (A := A k) (B := Bf k) (fun j _ => hAl k j)
      (fun j _ => hBl k j) hRW
      (svec_eq hm hm1 hd (by omega) (by omega) hms2 frA hδA hDA _ hk1 hk2)
      (svec_eq hm hm1 hd (by omega) (by omega) hms2 frB hδB hDB _ hp1 hp2) _ hh j s j' s' hj hj' hne

end QueensChromatic
