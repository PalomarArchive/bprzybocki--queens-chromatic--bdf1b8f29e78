module

public import QueensChromatic.Coloring

/-!
# Colorings from color classes

A coloring of the `n × n` board with `n` colors can be given by its color classes. Class `k`
places one square `(r, σ k r)` in each row `r`. `ClassFamily n σ` says that each class is a
set of nonattacking queens and that the classes are disjoint, and `ClassFamily.colorable`
turns it into an `n`-coloring.

## Explicit classes

An explicit class is a `Nat` holding its columns as 16-bit fields, row `0` lowest (`fld`).
`scan` reads the fields of one class in a single pass, with bitmasks for the columns, sums
`r + c` and differences `r + n - c` seen so far. `rowsOK` adds the classes in order to one
bitmask per row, which checks that the classes are disjoint. The checks are written with
`Nat.rec`, `List.rec` and the `Nat` functions that the kernel evaluates directly.

`colorable_of_blocks` assembles a board from checks of blocks of classes and blocks of rows, so
that each kernel check can be a separate declaration.
-/

@[expose] public section

namespace QueensChromatic

/-- `n` classes, class `k` placing the square `(r, σ k r)` in row `r`: the columns are in range,
the classes are disjoint, and no two squares of one class share a column or a diagonal. The
difference condition `r + σ k r' = r' + σ k r` says `r - σ k r = r' - σ k r'`. -/
structure ClassFamily (n : ℕ) (σ : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ k r, k < n → r < n → σ k r < n
  row : ∀ r k k', r < n → k < n → k' < n → σ k r = σ k' r → k = k'
  col : ∀ k r r', k < n → r < n → r' < n → σ k r = σ k r' → r = r'
  sum : ∀ k r r', k < n → r < n → r' < n → r + σ k r = r' + σ k r' → r = r'
  dif : ∀ k r r', k < n → r < n → r' < n → r + σ k r' = r' + σ k r → r = r'

/-- The classes cover every square. -/
theorem ClassFamily.surj {n : ℕ} {σ : ℕ → ℕ → ℕ} (h : ClassFamily n σ) {r c : ℕ} (hr : r < n)
    (hc : c < n) : ∃ k, k < n ∧ σ k r = c := by
  let f : Fin n → Fin n := fun k => ⟨σ k r, h.lt k r k.2 hr⟩
  have hf : Function.Injective f := fun k k' e =>
    Fin.ext (h.row r k k' hr k.2 k'.2 (congrArg Fin.val e))
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 hf) ⟨c, hc⟩
  exact ⟨k, k.2, congrArg Fin.val hk⟩

/-- **Colorings from classes.** -/
theorem ClassFamily.colorable {n : ℕ} {σ : ℕ → ℕ → ℕ} (h : ClassFamily n σ) :
    (queenGraph n).Colorable n := by
  choose! C hC using fun r c (hr : r < n) (hc : c < n) => h.surj hr hc
  refine IsQueenColoring.colorable ⟨fun r c hr hc => (hC r c hr hc).1, ?_⟩
  intro r c r' c' hr hc hr' hc' hatt heq
  obtain ⟨hk, e⟩ := hC r c hr hc
  obtain ⟨hk', e'⟩ := hC r' c' hr' hc'
  rw [heq] at e hk
  generalize C r' c' = k at e e' hk hk'
  unfold Attack at hatt
  rcases hatt with rfl | rfl | hd | hs
  · exact ⟨rfl, e.symm.trans e'⟩
  · exact ⟨h.col k r r' hk hr hr' (e.trans e'.symm), rfl⟩
  · have := h.dif k r r' hk hr hr' (by omega)
    subst this
    exact ⟨rfl, by omega⟩
  · have := h.sum k r r' hk hr hr' (by omega)
    subst this
    exact ⟨rfl, by omega⟩

/-! ### Bitmasks and packed fields -/

/-- Bit `k` of `s` is clear. -/
def clr (s k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s k) 1) 0

/-- Set bit `k` of `s`. -/
def ins (s k : ℕ) : ℕ := Nat.lor s (Nat.shiftLeft 1 k)

theorem clr_eq (s k : ℕ) : clr s k = !Nat.testBit s k := by
  have h1 : Nat.land (Nat.shiftRight s k) 1 = s / 2 ^ k % 2 := by
    rw [show Nat.land (Nat.shiftRight s k) 1 = (s >>> k) &&& 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [clr, h1, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h <;> rw [h] <;> rfl

theorem testBit_ins (s k j : ℕ) :
    Nat.testBit (ins s k) j = (Nat.testBit s j || decide (j = k)) := by
  rw [show ins s k = s ||| 1 <<< k from rfl, Nat.testBit_or, Nat.one_shiftLeft,
    Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem testBit_ins_false {s k j : ℕ} (h : Nat.testBit (ins s k) j = false) :
    Nat.testBit s j = false ∧ j ≠ k := by
  rw [testBit_ins, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h

/-- Field `i` of `w`: bits `16 i` to `16 i + 15`. -/
def fld (w i : ℕ) : ℕ := w / 65536 ^ i % 65536

theorem fld_zero (w : ℕ) : fld w 0 = Nat.mod w 65536 := by
  simp [fld]
  rfl

theorem fld_succ (w i : ℕ) : fld (Nat.div w 65536) i = fld w (i + 1) := by
  unfold fld
  rw [show Nat.div w 65536 = w / 65536 from rfl, Nat.div_div_eq_div_mul, pow_succ']

theorem fld_shift (w a i : ℕ) : fld (Nat.shiftRight w (16 * a)) i = fld w (a + i) := by
  unfold fld
  rw [show Nat.shiftRight w (16 * a) = w >>> (16 * a) from rfl, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, pow_mul, pow_add]
  rfl

/-! ### One class -/

/-- Check one column `c` in row `r` against the masks, then continue with the updated masks. -/
def stepC (n r c cm sm dm : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  Nat.blt c n && clr cm c && clr sm (Nat.add r c) && clr dm (Nat.sub (Nat.add r n) c) &&
    k (ins cm c) (ins sm (Nat.add r c)) (ins dm (Nat.sub (Nat.add r n) c))

/-- Scan `f` fields of `w`, the first in row `r`, with masks `cm, sm, dm` for the columns,
sums and differences. -/
def scan (n f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih r w cm sm dm =>
      stepC n r (Nat.mod w 65536) cm sm dm (ih (Nat.succ r) (Nat.div w 65536))) f

theorem scan_succ (n f r w cm sm dm : ℕ) :
    scan n (f + 1) r w cm sm dm =
      stepC n r (Nat.mod w 65536) cm sm dm (scan n f (r + 1) (Nat.div w 65536)) :=
  rfl

theorem scan_spec {n f r w cm sm dm : ℕ} (h : scan n f r w cm sm dm = true) {i : ℕ}
    (hi : i < f) :
    fld w i < n ∧ Nat.testBit cm (fld w i) = false ∧
      Nat.testBit sm (r + i + fld w i) = false ∧ Nat.testBit dm (r + i + n - fld w i) = false ∧
      ∀ j, i < j → j < f → fld w i ≠ fld w j ∧ r + i + fld w i ≠ r + j + fld w j ∧
        r + i + n - fld w i ≠ r + j + n - fld w j := by
  induction f generalizing r w cm sm dm i with
  | zero => omega
  | succ f ih =>
    rw [scan_succ] at h
    simp only [stepC, Bool.and_eq_true, clr_eq, Bool.not_eq_true', Nat.blt_eq, Nat.add_eq,
      Nat.sub_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [← fld_zero] at h1 h2 h3 h4 h5
    have ih' : ∀ i, i < f → _ := fun i hi => ih h5 hi
    simp only [fld_succ] at ih'
    rcases i with _ | i
    · refine ⟨h1, h2, by simpa using h3, by simpa using h4, fun j hj0 hj => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨-, g2, g3, g4, -⟩ := ih' j (by omega)
      have := (testBit_ins_false g2).2
      have := (testBit_ins_false g3).2
      have := (testBit_ins_false g4).2
      omega
    · obtain ⟨g1, g2, g3, g4, g5⟩ := ih' i (by omega)
      refine ⟨g1, (testBit_ins_false g2).1, ?_, ?_, fun j hj0 hj => ?_⟩
      · have := (testBit_ins_false g3).1
        rwa [show r + 1 + i = r + (i + 1) by omega] at this
      · have := (testBit_ins_false g4).1
        rwa [show r + 1 + i = r + (i + 1) by omega] at this
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have := g5 j (by omega) (by omega)
        omega

/-- Every class of the list passes `scan`. -/
def classesOK (n : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun w _ ih => scan n n 0 w 0 0 0 && ih) ws

theorem classesOK_spec {n : ℕ} {ws : List ℕ} (h : classesOK n ws = true) {k : ℕ}
    (hk : k < ws.length) : scan n n 0 (ws.getD k 0) 0 0 0 = true := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    have h' : scan n n 0 w 0 0 0 = true ∧ classesOK n ws = true := by
      simpa only [Bool.and_eq_true] using (show (scan n n 0 w 0 0 0 && classesOK n ws) = true from h)
    rcases k with _ | k
    · simpa using h'.1
    · simpa using ih h'.2 (by simpa using hk)

/-! ### Rows -/

/-- Every row mask has the class's column clear. -/
def rowsClear (ss : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun s _ ih w => clr s (Nat.mod w 65536) && ih (Nat.div w 65536)) ss

/-- Add the class's columns to the row masks. -/
def rowsAdd (ss : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun s _ ih w => ins s (Nat.mod w 65536) :: ih (Nat.div w 65536)) ss

/-- Add the classes to the row masks in order, checking that each column is new. -/
def rowsOK (ws : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun w _ ih ss => rowsClear ss w && ih (rowsAdd ss w)) ws

theorem rowsClear_spec {ss : List ℕ} {w : ℕ} (h : rowsClear ss w = true) {r : ℕ}
    (hr : r < ss.length) : Nat.testBit (ss.getD r 0) (fld w r) = false := by
  induction ss generalizing w r with
  | nil => simp at hr
  | cons s ss ih =>
    have h' : clr s (Nat.mod w 65536) = true ∧ rowsClear ss (Nat.div w 65536) = true := by
      simpa only [Bool.and_eq_true] using
        (show (clr s (Nat.mod w 65536) && rowsClear ss (Nat.div w 65536)) = true from h)
    rcases r with _ | r
    · simpa [clr_eq, ← fld_zero] using h'.1
    · simpa [← fld_succ] using ih h'.2 (r := r) (by simpa using hr)

theorem rowsAdd_spec (ss : List ℕ) (w : ℕ) :
    (rowsAdd ss w).length = ss.length ∧
      ∀ r, r < ss.length → (rowsAdd ss w).getD r 0 = ins (ss.getD r 0) (fld w r) := by
  induction ss generalizing w with
  | nil => simp [rowsAdd]
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.div w 65536)
    refine ⟨by simpa [rowsAdd] using h1, fun r hr => ?_⟩
    rcases r with _ | r
    · simp [rowsAdd, fld_zero]
    · simpa [rowsAdd, fld_succ] using h2 r (by simpa using hr)

theorem rowsOK_spec {ws ss : List ℕ} (h : rowsOK ws ss = true) {k r : ℕ} (hk : k < ws.length)
    (hr : r < ss.length) :
    Nat.testBit (ss.getD r 0) (fld (ws.getD k 0) r) = false ∧
      ∀ k', k' < k → fld (ws.getD k' 0) r ≠ fld (ws.getD k 0) r := by
  induction ws generalizing ss k with
  | nil => simp at hk
  | cons w ws ih =>
    have h' : rowsClear ss w = true ∧ rowsOK ws (rowsAdd ss w) = true := by
      simpa only [Bool.and_eq_true] using
        (show (rowsClear ss w && rowsOK ws (rowsAdd ss w)) = true from h)
    obtain ⟨hl, hg⟩ := rowsAdd_spec ss w
    rcases k with _ | k
    · exact ⟨by simpa using rowsClear_spec h'.1 hr, fun k' hk' => absurd hk' (by omega)⟩
    · obtain ⟨g1, g2⟩ := ih h'.2 (k := k) (by simpa using hk) (by rw [hl]; exact hr)
      rw [hg r hr] at g1
      obtain ⟨g3, g4⟩ := testBit_ins_false g1
      refine ⟨by simpa using g3, fun k' hk' => ?_⟩
      rcases k' with _ | k'
      · simpa using Ne.symm g4
      · simpa using g2 k' (by omega)

/-! ### Boards -/

theorem classFamily_of_checks {n : ℕ} {ws : List ℕ}
    (hcls : ∀ k, k < n → scan n n 0 (ws.getD k 0) 0 0 0 = true)
    (hrows : ∀ r, r < n → ∀ k k', k < n → k' < k → fld (ws.getD k' 0) r ≠ fld (ws.getD k 0) r) :
    ClassFamily n (fun k r => fld (ws.getD k 0) r) where
  lt k r hk hr := (scan_spec (hcls k hk) hr).1
  row r k k' hr hk hk' e := by
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd e (hrows r hr k' k hk' h)
    · exact h
    · exact absurd e.symm (hrows r hr k k' hk h)
  col k r r' hk hr hr' e := by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd e ((scan_spec (hcls k hk) hr).2.2.2.2 r' h hr').1
    · exact h
    · exact absurd e.symm ((scan_spec (hcls k hk) hr').2.2.2.2 r h hr).1
  sum k r r' hk hr hr' e := by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd (by simpa using e) ((scan_spec (hcls k hk) hr).2.2.2.2 r' h hr').2.1
    · exact h
    · exact absurd (by simpa using e.symm) ((scan_spec (hcls k hk) hr').2.2.2.2 r h hr).2.1
  dif k r r' hk hr hr' e := by
    have b := (scan_spec (hcls k hk) hr).1
    have b' := (scan_spec (hcls k hk) hr').1
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd (by simp only [zero_add]; omega)
        ((scan_spec (hcls k hk) hr).2.2.2.2 r' h hr').2.2
    · exact h
    · exact absurd (by simp only [zero_add]; omega)
        ((scan_spec (hcls k hk) hr').2.2.2.2 r h hr).2.2

/-- The rows `[a, a + R)` from a check of the shifted classes. -/
theorem rows_of_block {R a : ℕ} {ws : List ℕ}
    (h : rowsOK (ws.map fun w => Nat.shiftRight w (16 * a)) (List.replicate R 0) = true)
    {r : ℕ} (hr0 : a ≤ r) (hr1 : r < a + R) {k k' : ℕ} (hk : k < ws.length) (hk' : k' < k) :
    fld (ws.getD k' 0) r ≠ fld (ws.getD k 0) r := by
  have := (rowsOK_spec h (k := k) (r := r - a) (by simpa using hk) (by simpa using by omega)).2
    k' hk'
  have e : ∀ j, (ws.map fun w => Nat.shiftRight w (16 * a)).getD j 0 =
      Nat.shiftRight (ws.getD j 0) (16 * a) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[j]? with
    | none => exact (Nat.zero_shiftRight _).symm
    | some x => rfl
  rw [e, e, fld_shift, fld_shift, show a + (r - a) = r by omega] at this
  exact this

theorem forall_lt_zero {P : ℕ → Prop} : ∀ i, i < 0 → P i :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- Assemble `∀ i < n + 1, P i` from separate declarations. -/
theorem forall_lt_succ {P : ℕ → Prop} {n : ℕ} (h : ∀ i, i < n → P i) (hn : P n) :
    ∀ i, i < n + 1 → P i :=
  fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) fun e => e ▸ hn

theorem scan_of_block {n B a : ℕ} {ws : List ℕ} (h : classesOK n ((ws.drop a).take B) = true)
    {j : ℕ} (hj : j < B) (hl : a + j < ws.length) :
    scan n n 0 (ws.getD (a + j) 0) 0 0 0 = true := by
  have := classesOK_spec h (k := j) (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD] at this

/-- **Explicit boards** from checks of `nb` blocks of `B` classes and `nb` blocks of at most `B`
rows. -/
theorem colorable_of_blocks {n B nb : ℕ} (ws : List ℕ) (hlen : ws.length = n)
    (hcover : n ≤ nb * B)
    (hc : ∀ i, i < nb → classesOK n ((ws.drop (i * B)).take B) = true)
    (hr : ∀ i, i < nb → rowsOK (ws.map fun w => Nat.shiftRight w (16 * (i * B)))
      (List.replicate (min B (n - i * B)) 0) = true) :
    (queenGraph n).Colorable n := by
  refine (classFamily_of_checks (ws := ws) (fun k hk => ?_) (fun r hr' k k' hk hk' => ?_)).colorable
  · have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hcover; omega
    have e := Nat.div_add_mod' k B
    have hi : k / B < nb := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
    have := scan_of_block (hc (k / B) hi) (Nat.mod_lt k hB) (by rw [e, hlen]; exact hk)
    rwa [e] at this
  · have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hcover; omega
    have e := Nat.div_add_mod' r B
    have hi : r / B < nb := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
    have hm := Nat.mod_lt r hB
    exact rows_of_block (hr (r / B) hi) (Nat.div_mul_le_self r B)
      (by generalize r / B * B = a at e ⊢; omega) (by rw [hlen]; exact hk) hk'

/-! ### Lists of witnessed orders -/

/-- Every order in the list has an -coloring. -/
def Witnessed (ns : List ℕ) : Prop := ∀ n ∈ ns, (queenGraph n).Colorable n

theorem witnessed_nil : Witnessed [] := fun _ h => absurd h List.not_mem_nil

theorem witnessed_cons {n : ℕ} {ns : List ℕ} (h : (queenGraph n).Colorable n)
    (hs : Witnessed ns) : Witnessed (n :: ns) := fun m hm =>
  (List.mem_cons.1 hm).elim (fun e => e ▸ h) (hs m)

end QueensChromatic
