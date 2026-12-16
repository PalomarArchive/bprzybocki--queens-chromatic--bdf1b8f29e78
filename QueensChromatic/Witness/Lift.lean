module

public import QueensChromatic.Witness.Doubling

/-!
# Fourfold lifts

Let `N` be even. The reflections `x ↦ N - 1 - x` of the rows and the columns split the board
into orbits of four squares, indexed by `(fold N r, fold N c)`. A family of `N / 4` classes of
`N` squares that meets every orbit once, each class a set of nonattacking queens, gives an
`N`-coloring: each class and its three reflections are four colors (`colorable_of_orbits`).

The families are built in levels from sources of order `m`, where label `ℓ` of subboard `s`
lies in column `g s ℓ i` of row `i` (`row1`, `col1`). Record `t` of the first level puts the labels `L t s`
(`s = 2a + b < 4`) on the squares `(4i + 2a, 4 g + 2b)` of order `4m`, each reflected in the
rows and the columns as its digits say. Each later level takes the four reflections of a class
of order `M`: a doubling (`rowD`, `colD`) puts two of them on `(2r, 2c)`, and a fourfold lift
(`rowM`, `colM`) puts four of them on `(4r + 2a, 4c + 2b)`. The reflections never change the
orbit of a square, so every level meets each orbit once for any digits (`Orb`, `orb1`, `orbD`,
`orbM`). Only the classes of the last level are checked (`Witness/SwarLift.lean` checks them
packed).
-/

@[expose] public section

namespace QueensChromatic

/-! ### Reflections and orbits -/

/-- `x` reflected in `[0, N)` when `b`. -/
def rf (b : Bool) (N x : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) x (Nat.sub (Nat.sub N 1) x) b

/-- The orbit coordinate of `x` under `x ↦ N - 1 - x`. -/
def fold (N x : ℕ) : ℕ := min x (N - 1 - x)

theorem rf_eq (b : Bool) (N x : ℕ) : rf b N x = if b then N - 1 - x else x := by
  cases b <;> rfl

theorem rf_lt (b : Bool) {N x : ℕ} (h : x < N) : rf b N x < N := by
  rw [rf_eq]; split <;> omega

theorem fold_rf (b : Bool) {N x : ℕ} (h : x < N) : fold N (rf b N x) = fold N x := by
  rw [rf_eq]; unfold fold; split <;> omega

/-- Even squares lie in distinct orbits. -/
theorem fold_even {N x y : ℕ} (hN : N % 2 = 0) (hx : x < N) (hy : y < N) (hx2 : x % 2 = 0)
    (hy2 : y % 2 = 0) (h : fold N x = fold N y) : x = y := by
  unfold fold at h; omega

/-- The reflection of a point of an even interval determines the reflection. -/
theorem rf_bit {M x : ℕ} {b b' : Bool} (hM : M % 2 = 0) (hx : x < M) (h : rf b M x = rf b' M x) :
    b = b' := by
  rw [rf_eq, rf_eq] at h
  cases b <;> cases b' <;> simp at h ⊢ <;> omega

/-- `n` classes of `N` squares, `n = N / 4` at the last level: the squares are in range and the
squares of all classes lie in distinct orbits. -/
structure Orb (N T : ℕ) (row col : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ t i, t < T → i < N → row t i < N ∧ col t i < N
  inj : ∀ t t' i i', t < T → t' < T → i < N → i' < N → fold N (row t i) = fold N (row t' i') →
    fold N (col t i) = fold N (col t' i') → t = t' ∧ i = i'

/-! ### Colorings from orbits -/

theorem of_fold {N x r : ℕ} (hx : x < N) (hr : r < N) (h : fold N x = fold N r) :
    r = rf (decide (x ≠ r)) N x := by
  unfold fold at h
  by_cases e : x = r
  · simp [e, rf_eq]
  · simp only [ne_eq, e, not_false_eq_true, decide_true, rf_eq, ite_true]
    omega

theorem bits_eq {t t' : ℕ} {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p']
    [Decidable q']
    (h : 4 * t + ((if p then 0 else 2) + if q then 0 else 1) =
      4 * t' + ((if p' then 0 else 2) + if q' then 0 else 1)) :
    t = t' ∧ decide (¬p) = decide (¬p') ∧ decide (¬q) = decide (¬q') := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hp' : p' <;> by_cases hq' : q' <;>
    simp only [hp, hq, hp', hq', ite_true, ite_false] at h <;> simp [hp, hq, hp', hq'] <;> omega

/-- Squares reflected alike attack only if the squares do. -/
theorem refl_attack {N x y x' y' r c r' c' : ℕ} {b1 b2 : Bool} (hx : x < N) (hy : y < N)
    (hx' : x' < N) (hy' : y' < N) (h1 : r = rf b1 N x) (h2 : c = rf b2 N y)
    (h3 : r' = rf b1 N x') (h4 : c' = rf b2 N y') (h : Attack r c r' c') :
    x = x' ∨ y = y' ∨ x + y = x' + y' ∨ x + y' = x' + y := by
  unfold Attack at h
  subst h1 h2 h3 h4
  cases b1 <;> cases b2 <;> simp only [rf_eq, ite_true, ite_false, Bool.false_eq_true] at h <;>
    omega

/-- **Colorings from orbit families.** -/
theorem colorable_of_orbits {N T : ℕ} {row col : ℕ → ℕ → ℕ} (hN : N = 4 * T)
    (h : Orb N T row col)
    (hap : ∀ t i i', t < T → i < N → i' < N → i ≠ i' →
      row t i ≠ row t i' ∧ col t i ≠ col t i' ∧ row t i + col t i ≠ row t i' + col t i' ∧
        row t i + col t i' ≠ row t i' + col t i) :
    (queenGraph N).Colorable N := by
  -- Every orbit holds a square of the family.
  have hsurj : ∀ u v, u < 2 * T → v < 2 * T →
      ∃ t i, t < T ∧ i < N ∧ fold N (row t i) = u ∧ fold N (col t i) = v := by
    let f : Fin T × Fin N → Fin (2 * T) × Fin (2 * T) := fun p =>
      (⟨fold N (row p.1 p.2), by
          have := (h.lt p.1 p.2 p.1.2 p.2.2).1; unfold fold; omega⟩,
        ⟨fold N (col p.1 p.2), by
          have := (h.lt p.1 p.2 p.1.2 p.2.2).2; unfold fold; omega⟩)
    have hf : Function.Injective f := by
      rintro ⟨t, i⟩ ⟨t', i'⟩ e
      simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
      obtain ⟨e1, e2⟩ := h.inj t t' i i' t.2 t'.2 i.2 i'.2 e.1 e.2
      rw [Fin.ext e1, Fin.ext e2]
    have hb := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
      simp only [Fintype.card_prod, Fintype.card_fin, hN]
      rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm]⟩
    intro u v hu hv
    obtain ⟨⟨t, i⟩, e⟩ := hb.2 (⟨u, hu⟩, ⟨v, hv⟩)
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    exact ⟨t, i, t.2, i.2, e.1, e.2⟩
  choose! tt ii htt using fun r c (hr : r < N) (hc : c < N) =>
    hsurj (fold N r) (fold N c) (by unfold fold; omega) (by unfold fold; omega)
  -- Square `(r, c)` gets the class of its orbit and the reflection that carries it there.
  refine IsQueenColoring.colorable (C := fun r c => 4 * tt r c +
    ((if row (tt r c) (ii r c) = r then 0 else 2) + if col (tt r c) (ii r c) = c then 0 else 1))
    ⟨fun r c hr hc => ?_, ?_⟩
  · have := (htt r c hr hc).1
    split_ifs <;> omega
  intro r c r' c' hr hc hr' hc' hatt heq
  beta_reduce at heq
  obtain ⟨ht, hi, e1, e2⟩ := htt r c hr hc
  obtain ⟨ht', hi', e1', e2'⟩ := htt r' c' hr' hc'
  generalize tt r c = t at *
  generalize tt r' c' = t' at *
  generalize ii r c = i at *
  generalize ii r' c' = i' at *
  obtain ⟨rfl, hb1, hb2⟩ := bits_eq heq
  obtain ⟨a1, a2⟩ := h.lt t i ht hi
  obtain ⟨b1, b2⟩ := h.lt t i' ht hi'
  have q1 := of_fold a1 hr e1
  have q2 := of_fold a2 hc e2
  have q3 := of_fold b1 hr' e1'
  have q4 := of_fold b2 hc' e2'
  rw [hb1] at q1
  rw [hb2] at q2
  by_cases hii : i = i'
  · subst hii
    exact ⟨q1.trans q3.symm, q2.trans q4.symm⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hap t i i' ht hi hi' hii
    rcases refl_attack a1 a2 b1 b2 q1 q2 q3 q4 hatt with e | e | e | e
    · exact absurd e c1
    · exact absurd e c2
    · exact absurd e c3
    · exact absurd e c4

/-! ### Levels -/

/-- The first level: slot `s = 2a + b` of record `t` puts label `L t s` of the source on the
squares `(4i + 2a, 4 g + 2b)`. -/
def row1 (m : ℕ) (dr : ℕ → ℕ → ℕ → Bool) (t s i : ℕ) : ℕ :=
  rf (dr t s i) (Nat.mul 4 m) (Nat.add (Nat.mul 4 i) (Nat.mul 2 (Nat.div s 2)))

def col1 (m : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → Bool) (t s i : ℕ) : ℕ :=
  rf (dc t s i) (Nat.mul 4 m) (Nat.add (Nat.mul 4 (g s (L t s) i)) (Nat.mul 2 (Nat.mod s 2)))

/-- Copy `k` of a class reflects the rows when `k ≥ 2` and the columns when `k` is odd. -/
def cr (k : ℕ) : Bool := Nat.ble 2 k

def cc (k : ℕ) : Bool := Nat.beq (Nat.mod k 2) 1

/-- A doubling: copy `kap t h h'` of class `t` on `(2r, 2c)`, in step `h'` of class `2t + h`. -/
def rowD (M : ℕ) (Pr : ℕ → ℕ → ℕ) (kap : ℕ → ℕ → ℕ → ℕ) (dr : ℕ → ℕ → ℕ → ℕ → Bool)
    (t h h' i : ℕ) : ℕ :=
  rf (dr t h h' i) (Nat.mul 2 M) (Nat.mul 2 (rf (cr (kap t h h')) M (Pr t i)))

def colD (M : ℕ) (Pc : ℕ → ℕ → ℕ) (kap : ℕ → ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → ℕ → Bool)
    (t h h' i : ℕ) : ℕ :=
  rf (dc t h h' i) (Nat.mul 2 M) (Nat.mul 2 (rf (cc (kap t h h')) M (Pc t i)))

/-- A fourfold lift: copy `lam t q s` of class `t` on `(4r + 2a, 4c + 2b)`, `s = 2a + b`, in
class `4t + q`. -/
def rowM (M : ℕ) (Pr : ℕ → ℕ → ℕ) (lam : ℕ → ℕ → ℕ → ℕ) (dr : ℕ → ℕ → ℕ → ℕ → Bool)
    (t q s i : ℕ) : ℕ :=
  rf (dr t q s i) (Nat.mul 4 M)
    (Nat.add (Nat.mul 4 (rf (cr (lam t q s)) M (Pr t i))) (Nat.mul 2 (Nat.div s 2)))

def colM (M : ℕ) (Pc : ℕ → ℕ → ℕ) (lam : ℕ → ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → ℕ → Bool)
    (t q s i : ℕ) : ℕ :=
  rf (dc t q s i) (Nat.mul 4 M)
    (Nat.add (Nat.mul 4 (rf (cc (lam t q s)) M (Pc t i))) (Nat.mul 2 (Nat.mod s 2)))

theorem row1_eq (m : ℕ) (dr : ℕ → ℕ → ℕ → Bool) (t s i : ℕ) :
    row1 m dr t s i = rf (dr t s i) (4 * m) (4 * i + 2 * (s / 2)) := rfl

theorem col1_eq (m : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → Bool)
    (t s i : ℕ) : col1 m g L dc t s i = rf (dc t s i) (4 * m) (4 * g s (L t s) i + 2 * (s % 2)) :=
  rfl

theorem rowD_eq (M : ℕ) (Pr : ℕ → ℕ → ℕ) (kap : ℕ → ℕ → ℕ → ℕ) (dr : ℕ → ℕ → ℕ → ℕ → Bool)
    (t h h' i : ℕ) :
    rowD M Pr kap dr t h h' i = rf (dr t h h' i) (2 * M) (2 * rf (cr (kap t h h')) M (Pr t i)) :=
  rfl

theorem colD_eq (M : ℕ) (Pc : ℕ → ℕ → ℕ) (kap : ℕ → ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → ℕ → Bool)
    (t h h' i : ℕ) :
    colD M Pc kap dc t h h' i = rf (dc t h h' i) (2 * M) (2 * rf (cc (kap t h h')) M (Pc t i)) :=
  rfl

theorem rowM_eq (M : ℕ) (Pr : ℕ → ℕ → ℕ) (lam : ℕ → ℕ → ℕ → ℕ) (dr : ℕ → ℕ → ℕ → ℕ → Bool)
    (t q s i : ℕ) :
    rowM M Pr lam dr t q s i =
      rf (dr t q s i) (4 * M) (4 * rf (cr (lam t q s)) M (Pr t i) + 2 * (s / 2)) := rfl

theorem colM_eq (M : ℕ) (Pc : ℕ → ℕ → ℕ) (lam : ℕ → ℕ → ℕ → ℕ) (dc : ℕ → ℕ → ℕ → ℕ → Bool)
    (t q s i : ℕ) :
    colM M Pc lam dc t q s i =
      rf (dc t q s i) (4 * M) (4 * rf (cc (lam t q s)) M (Pc t i) + 2 * (s % 2)) := rfl

theorem copy_eq {k k' : ℕ} (hk : k < 4) (hk' : k' < 4) (h1 : cr k = cr k') (h2 : cc k = cc k') :
    k = k' := by
  have : ∀ k, k < 4 → ∀ k', k' < 4 → cr k = cr k' → cc k = cc k' → k = k' := by decide
  exact this k hk k' hk' h1 h2

theorem decode {M j : ℕ} : j / M * M + j % M = j := Nat.div_add_mod' j M

/-- **The first level** meets each orbit once. -/
theorem orb1 {m : ℕ} (hm : 0 < m) {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ}
    (hg_lt : ∀ s l i, s < 4 → l < m → i < m → g s l i < m)
    (hg_inj : ∀ s i l l', s < 4 → i < m → l < m → l' < m → g s l i = g s l' i → l = l')
    (hL_lt : ∀ t s, t < m → s < 4 → L t s < m)
    (hL_inj : ∀ s t t', s < 4 → t < m → t' < m → L t s = L t' s → t = t')
    (dr dc : ℕ → ℕ → ℕ → Bool) :
    Orb (4 * m) m (fun t j => row1 m dr t (j / m) (j % m))
      (fun t j => col1 m g L dc t (j / m) (j % m)) := by
  have hs : ∀ j, j < 4 * m → j / m < 4 := fun j hj => (Nat.div_lt_iff_lt_mul hm).2 (by omega)
  have hi : ∀ j, j % m < m := fun j => Nat.mod_lt j hm
  have pr : ∀ j, j < 4 * m → 4 * (j % m) + 2 * (j / m / 2) < 4 * m := fun j hj => by
    have := hs j hj; have := hi j; omega
  have pc : ∀ t j, t < m → j < 4 * m →
      4 * g (j / m) (L t (j / m)) (j % m) + 2 * (j / m % 2) < 4 * m :=
    fun t j ht hj => by
      have := hg_lt _ _ _ (hs j hj) (hL_lt t _ ht (hs j hj)) (hi j); omega
  refine ⟨fun t j ht hj => ⟨by rw [row1_eq]; exact rf_lt _ (pr j hj),
    by rw [col1_eq]; exact rf_lt _ (pc t j ht hj)⟩, ?_⟩
  intro t t' j j' ht ht' hj hj' e1 e2
  simp only [row1_eq, col1_eq] at e1 e2
  rw [fold_rf _ (pr j hj), fold_rf _ (pr j' hj')] at e1
  rw [fold_rf _ (pc t j ht hj), fold_rf _ (pc t' j' ht' hj')] at e2
  have f1 := fold_even (by omega) (pr j hj) (pr j' hj') (by omega) (by omega) e1
  have f2 := fold_even (by omega) (pc t j ht hj) (pc t' j' ht' hj') (by omega) (by omega) e2
  have hss : j / m = j' / m := by have := hs j hj; have := hs j' hj'; omega
  have hii : j % m = j' % m := by omega
  have hgg : g (j / m) (L t (j / m)) (j % m) = g (j / m) (L t' (j / m)) (j % m) := by
    rw [hss, hii] at f2 ⊢; omega
  have hL := hg_inj _ _ _ _ (hs j hj) (hi j) (hL_lt t _ ht (hs j hj)) (hL_lt t' _ ht' (hs j hj))
    hgg
  refine ⟨hL_inj _ t t' (hs j hj) ht ht' hL, ?_⟩
  rw [← decode (M := m) (j := j), ← decode (M := m) (j := j'), hss, hii]

/-- Two copies of squares of a family in distinct orbits are the same copy of one square. -/
theorem copy_inj {M T : ℕ} (hM : M % 2 = 0) {Pr Pc : ℕ → ℕ → ℕ} (hP : Orb M T Pr Pc)
    {t t' i i' k k' : ℕ} (ht : t < T) (ht' : t' < T) (hi : i < M) (hi' : i' < M) (hk : k < 4)
    (hk' : k' < 4) (e1 : rf (cr k) M (Pr t i) = rf (cr k') M (Pr t' i'))
    (e2 : rf (cc k) M (Pc t i) = rf (cc k') M (Pc t' i')) : t = t' ∧ i = i' ∧ k = k' := by
  obtain ⟨a1, a2⟩ := hP.lt t i ht hi
  obtain ⟨b1, b2⟩ := hP.lt t' i' ht' hi'
  have f1 := congrArg (fold M) e1
  have f2 := congrArg (fold M) e2
  rw [fold_rf _ a1, fold_rf _ b1] at f1
  rw [fold_rf _ a2, fold_rf _ b2] at f2
  obtain ⟨rfl, rfl⟩ := hP.inj t t' i i' ht ht' hi hi' f1 f2
  exact ⟨rfl, rfl, copy_eq hk hk' (rf_bit hM a1 e1) (rf_bit hM a2 e2)⟩

/-- **Doublings** meet each orbit once. -/
theorem orbD {M T : ℕ} (hM0 : 0 < M) (hM : M % 2 = 0) {Pr Pc : ℕ → ℕ → ℕ}
    (hP : Orb M T Pr Pc) {kap : ℕ → ℕ → ℕ → ℕ}
    (hk : ∀ t h h' h₂ h₂', t < T → h < 2 → h' < 2 → h₂ < 2 → h₂' < 2 →
      kap t h h' < 4 ∧ (kap t h h' = kap t h₂ h₂' → h = h₂ ∧ h' = h₂'))
    (dr dc : ℕ → ℕ → ℕ → ℕ → Bool) :
    Orb (2 * M) (2 * T) (fun t j => rowD M Pr kap dr (t / 2) (t % 2) (j / M) (j % M))
      (fun t j => colD M Pc kap dc (t / 2) (t % 2) (j / M) (j % M)) := by
  have hj : ∀ j, j < 2 * M → j / M < 2 := fun j h => (Nat.div_lt_iff_lt_mul hM0).2 (by omega)
  have hi : ∀ j, j % M < M := fun j => Nat.mod_lt j hM0
  have hlt : ∀ t j, t < 2 * T → j < 2 * M →
      2 * rf (cr (kap (t / 2) (t % 2) (j / M))) M (Pr (t / 2) (j % M)) < 2 * M ∧
        2 * rf (cc (kap (t / 2) (t % 2) (j / M))) M (Pc (t / 2) (j % M)) < 2 * M :=
    fun t j ht hj' => by
      obtain ⟨a1, a2⟩ := hP.lt (t / 2) (j % M) (by omega) (hi j)
      exact ⟨by have := rf_lt (cr (kap (t / 2) (t % 2) (j / M))) a1; omega,
        by have := rf_lt (cc (kap (t / 2) (t % 2) (j / M))) a2; omega⟩
  refine ⟨fun t j ht hj' => ⟨by rw [rowD_eq]; exact rf_lt _ (hlt t j ht hj').1,
    by rw [colD_eq]; exact rf_lt _ (hlt t j ht hj').2⟩, ?_⟩
  intro t t' j j' ht ht' hj1 hj1' e1 e2
  simp only [rowD_eq, colD_eq] at e1 e2
  obtain ⟨p1, p2⟩ := hlt t j ht hj1
  obtain ⟨q1, q2⟩ := hlt t' j' ht' hj1'
  rw [fold_rf _ p1, fold_rf _ q1] at e1
  rw [fold_rf _ p2, fold_rf _ q2] at e2
  have f1 := fold_even (by omega) p1 q1 (by omega) (by omega) e1
  have f2 := fold_even (by omega) p2 q2 (by omega) (by omega) e2
  have k1 := (hk (t / 2) (t % 2) (j / M) 0 0 (by omega) (by omega) (hj j hj1) (by omega)
    (by omega)).1
  have k2 := (hk (t' / 2) (t' % 2) (j' / M) 0 0 (by omega) (by omega) (hj j' hj1') (by omega)
    (by omega)).1
  obtain ⟨e3, e4, e5⟩ := copy_inj (t := t / 2) (t' := t' / 2) hM hP (by omega) (by omega)
    (hi j) (hi j') k1 k2 (by omega) (by omega)
  rw [← e3] at e5
  obtain ⟨e6, e7⟩ := (hk (t / 2) (t % 2) (j / M) (t' % 2) (j' / M) (by omega) (by omega)
    (hj j hj1) (by omega) (hj j' hj1')).2 e5
  refine ⟨by omega, ?_⟩
  rw [← decode (M := M) (j := j), ← decode (M := M) (j := j'), e4, e7]

/-- **Fourfold lifts** meet each orbit once. -/
theorem orbM {M T : ℕ} (hM0 : 0 < M) (hM : M % 2 = 0) {Pr Pc : ℕ → ℕ → ℕ}
    (hP : Orb M T Pr Pc) {lam : ℕ → ℕ → ℕ → ℕ}
    (hl : ∀ t q q' s, t < T → q < 4 → q' < 4 → s < 4 →
      lam t q s < 4 ∧ (lam t q s = lam t q' s → q = q'))
    (dr dc : ℕ → ℕ → ℕ → ℕ → Bool) :
    Orb (4 * M) (4 * T) (fun t j => rowM M Pr lam dr (t / 4) (t % 4) (j / M) (j % M))
      (fun t j => colM M Pc lam dc (t / 4) (t % 4) (j / M) (j % M)) := by
  have hj : ∀ j, j < 4 * M → j / M < 4 := fun j h => (Nat.div_lt_iff_lt_mul hM0).2 (by omega)
  have hi : ∀ j, j % M < M := fun j => Nat.mod_lt j hM0
  have hlt : ∀ t j, t < 4 * T → j < 4 * M →
      rf (cr (lam (t / 4) (t % 4) (j / M))) M (Pr (t / 4) (j % M)) < M ∧
        rf (cc (lam (t / 4) (t % 4) (j / M))) M (Pc (t / 4) (j % M)) < M :=
    fun t j ht hj' => by
      obtain ⟨a1, a2⟩ := hP.lt (t / 4) (j % M) (by omega) (hi j)
      exact ⟨rf_lt _ a1, rf_lt _ a2⟩
  have hlt' : ∀ t j, t < 4 * T → j < 4 * M →
      4 * rf (cr (lam (t / 4) (t % 4) (j / M))) M (Pr (t / 4) (j % M)) + 2 * (j / M / 2) <
        4 * M ∧
      4 * rf (cc (lam (t / 4) (t % 4) (j / M))) M (Pc (t / 4) (j % M)) + 2 * (j / M % 2) <
        4 * M := fun t j ht hj' => by
    have := hlt t j ht hj'; have := hj j hj'; omega
  refine ⟨fun t j ht hj' => ⟨by rw [rowM_eq]; exact rf_lt _ (hlt' t j ht hj').1,
    by rw [colM_eq]; exact rf_lt _ (hlt' t j ht hj').2⟩, ?_⟩
  intro t t' j j' ht ht' hj1 hj1' e1 e2
  simp only [rowM_eq, colM_eq] at e1 e2
  obtain ⟨p1, p2⟩ := hlt' t j ht hj1
  obtain ⟨q1, q2⟩ := hlt' t' j' ht' hj1'
  rw [fold_rf _ p1, fold_rf _ q1] at e1
  rw [fold_rf _ p2, fold_rf _ q2] at e2
  have f1 := fold_even (by omega) p1 q1 (by omega) (by omega) e1
  have f2 := fold_even (by omega) p2 q2 (by omega) (by omega) e2
  obtain ⟨r1, r2⟩ := hlt t j ht hj1
  obtain ⟨s1, s2⟩ := hlt t' j' ht' hj1'
  have hs : j / M = j' / M := by have := hj j hj1; have := hj j' hj1'; omega
  have k1 := (hl (t / 4) (t % 4) 0 (j / M) (by omega) (by omega) (by omega) (hj j hj1)).1
  have k2 := (hl (t' / 4) (t' % 4) 0 (j' / M) (by omega) (by omega) (by omega)
    (hj j' hj1')).1
  obtain ⟨e3, e4, e5⟩ := copy_inj (t := t / 4) (t' := t' / 4) hM hP (by omega) (by omega)
    (hi j) (hi j') k1 k2 (by omega) (by omega)
  rw [← e3, ← hs] at e5
  have e6 := (hl (t / 4) (t % 4) (t' % 4) (j / M) (by omega) (by omega) (by omega)
    (hj j hj1)).2 e5
  refine ⟨by omega, ?_⟩
  rw [← decode (M := M) (j := j), ← decode (M := M) (j := j'), e4, hs]

/-! ### Blocks and the last level -/

/-- Check `chk (t₀ + u) q` for `u < c` and `q < K`. -/
def blk (K : ℕ) (chk : ℕ → ℕ → Bool) (t0 : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun u ih => Bool.rec (motive := fun _ => Bool) false ih
    (Nat.rec (motive := fun _ => Bool) true (fun q ihq =>
      Bool.rec (motive := fun _ => Bool) false ihq (chk (Nat.add t0 u) q)) K))

theorem blk_spec {K : ℕ} {chk : ℕ → ℕ → Bool} {t0 c : ℕ} (h : blk K chk t0 c = true) :
    ∀ u q, u < c → q < K → chk (t0 + u) q = true := by
  have inner : ∀ t K', (Nat.rec (motive := fun _ => Bool) true (fun q ihq =>
      Bool.rec (motive := fun _ => Bool) false ihq (chk t q)) K') = true →
      ∀ q, q < K' → chk t q = true := by
    intro t K' h
    induction K' with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ K' ih =>
      revert h
      show (Bool.rec (motive := fun _ => Bool) false _ (chk t K')) = true → _
      cases e : chk t K'
      · intro h; exact absurd h Bool.false_ne_true
      · intro h q hq
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact ih h q hq
        · exact e
  induction c with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    revert h
    show (Bool.rec (motive := fun _ => Bool) false (blk K chk t0 c) _) = true → _
    cases e : (Nat.rec (motive := fun _ => Bool) true (fun q ihq =>
      Bool.rec (motive := fun _ => Bool) false ihq (chk (Nat.add t0 c) q)) K)
    · intro h; exact absurd h Bool.false_ne_true
    · intro h u q hu hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · exact ih h u q hu hq
      · exact inner _ K e q hq

/-- The block and the step of class `t < T` for blocks of `c`. -/
theorem block_of {T c nb t : ℕ} (hcover : T ≤ nb * c) (ht : t < T) :
    t / c < nb ∧ t % c < min c (T - t / c * c) ∧ t / c * c + t % c = t := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
  have e := Nat.div_add_mod' t c
  refine ⟨(Nat.div_lt_iff_lt_mul hc).2 (by omega), lt_min (Nat.mod_lt t hc) (by omega), e⟩

/-! ### Data -/

/-- Field `i` of `b` bits of `w`. -/
def fldw (b w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul b i)) (Nat.shiftLeft 1 b)

/-! ### Distinct values -/

/-- The values of `ws` are below `m` and distinct, and their bits are clear in `M`. -/
def lowDistinct (m : ℕ) (ws : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih M => Bool.rec false (Bool.rec false (ih (ins M w)) (clr M w))
      (Nat.ble (Nat.add w 1) m)) ws

theorem lowDistinct_spec {m : ℕ} {ws : List ℕ} {M : ℕ} (h : lowDistinct m ws M = true) :
    (∀ i, i < ws.length → ws.getD i 0 < m ∧ Nat.testBit M (ws.getD i 0) = false) ∧
      ∀ i i', i < ws.length → i' < ws.length → ws.getD i 0 = ws.getD i' 0 → i = i' := by
  induction ws generalizing M with
  | nil => exact ⟨fun i h => absurd h (Nat.not_lt_zero _), fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    have h' : Nat.ble (Nat.add w 1) m = true ∧ clr M w = true ∧
        lowDistinct m ws (ins M w) = true := by
      revert h
      show (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (lowDistinct m ws (ins M w)) (clr M w)) (Nat.ble (Nat.add w 1) m)) = true → _
      cases Nat.ble (Nat.add w 1) m <;> cases clr M w <;> simp
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨g1, g2⟩ := ih h3
    have hw : w < m := Nat.le_of_ble_eq_true h1
    have hc : Nat.testBit M w = false := by rw [clr_eq] at h2; simpa using h2
    -- Later values are not `w`.
    have hne : ∀ i, i < ws.length → ws.getD i 0 ≠ w := fun i hi e =>
      absurd (testBit_ins_false (g1 i hi).2).2 (not_not.2 e)
    refine ⟨fun i hi => ?_, fun i i' hi hi' e => ?_⟩
    · rcases i with _ | i
      · exact ⟨hw, hc⟩
      · simp only [List.length_cons] at hi
        exact ⟨(g1 i (by omega)).1, (testBit_ins_false (g1 i (by omega)).2).1⟩
    · simp only [List.length_cons] at hi hi'
      rcases i with _ | i <;> rcases i' with _ | i'
      · rfl
      · exact absurd e.symm (hne i' (by omega))
      · exact absurd e (hne i (by omega))
      · simp only [List.getD_cons_succ] at e
        rw [g2 i i' (by omega) (by omega) e]

/-- The fields `f w` of the words `ws` are below `m` and distinct, and clear in `M`. -/
def lowDistinctBy (f : ℕ → ℕ) (m : ℕ) (ws : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih M => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (ih (ins M (f w))) (clr M (f w)))
      (Nat.ble (Nat.add (f w) 1) m)) ws

theorem lowDistinctBy_eq (f : ℕ → ℕ) (m : ℕ) (ws : List ℕ) (M : ℕ) :
    lowDistinctBy f m ws M = lowDistinct m (ws.map f) M := by
  induction ws generalizing M with
  | nil => rfl
  | cons w ws ih =>
    show (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (lowDistinctBy f m ws (ins M (f w))) (clr M (f w))) (Nat.ble (Nat.add (f w) 1) m)) =
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (lowDistinct m (ws.map f) (ins M (f w))) (clr M (f w))) (Nat.ble (Nat.add (f w) 1) m))
    rw [ih]

theorem lowDistinctBy_spec {f : ℕ → ℕ} {m : ℕ} {ws : List ℕ} (h : lowDistinctBy f m ws 0 = true) :
    (∀ i, i < ws.length → f (ws.getD i 0) < m) ∧
      ∀ i i', i < ws.length → i' < ws.length → f (ws.getD i 0) = f (ws.getD i' 0) → i = i' := by
  rw [lowDistinctBy_eq] at h
  obtain ⟨g1, g2⟩ := lowDistinct_spec h
  have e : ∀ i, i < ws.length → (ws.map f).getD i 0 = f (ws.getD i 0) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [List.length_map] at g1 g2
  exact ⟨fun i hi => e i hi ▸ (g1 i hi).1, fun i i' hi hi' h' =>
    g2 i i' hi hi' (by rw [e i hi, e i' hi', h'])⟩

/-- Rows `i₀ + i`, `i < c`, of a source of order `m` stored by labels: word `l` of `src` holds
the column of label `l` in each row, in fields of `b` bits. Each row is a permutation. -/
def srcOK (b m : ℕ) (src : List ℕ) (i0 : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => Bool.rec (motive := fun _ => Bool) false ih
    (lowDistinctBy (fun w => fldw b w (Nat.add i0 i)) m src 0))

theorem srcOK_spec {b m : ℕ} {src : List ℕ} {i0 c : ℕ} (h : srcOK b m src i0 c = true) :
    ∀ i, i < c → (∀ l, l < src.length → fldw b (src.getD l 0) (i0 + i) < m) ∧
      ∀ l l', l < src.length → l' < src.length →
        fldw b (src.getD l 0) (i0 + i) = fldw b (src.getD l' 0) (i0 + i) → l = l' := by
  induction c with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    have h' : lowDistinctBy (fun w => fldw b w (i0 + c)) m src 0 = true ∧
        srcOK b m src i0 c = true := by
      revert h
      show (Bool.rec (motive := fun _ => Bool) false (srcOK b m src i0 c)
        (lowDistinctBy (fun w => fldw b w (i0 + c)) m src 0)) = true → _
      cases lowDistinctBy (fun w => fldw b w (i0 + c)) m src 0 <;> simp
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h'.2 i hi
    · exact lowDistinctBy_spec h'.1

/-- **Sources** from checks of blocks of `c` rows. -/
theorem srcOK_rows {b m : ℕ} {src : List ℕ} (hl : src.length = m) {c nb : ℕ}
    (hcover : m ≤ nb * c)
    (h : ∀ k, k < nb → srcOK b m src (k * c) (min c (m - k * c)) = true) :
    ∀ i, i < m → (∀ l, l < m → fldw b (src.getD l 0) i < m) ∧
      ∀ l l', l < m → l' < m → fldw b (src.getD l 0) i = fldw b (src.getD l' 0) i → l = l' := by
  intro i hi
  obtain ⟨k1, k2, k3⟩ := block_of hcover hi
  have := srcOK_spec (h _ k1) (i % c) k2
  rw [k3, hl] at this
  exact this

/-- The copies of the two halves of a doubling with partner `d % 3 + 1`. -/
def kapOf (d h h' : ℕ) : ℕ :=
  Nat.xor (Nat.mul h' (Nat.add (Nat.mod d 3) 1))
    (Nat.mul h (Bool.rec (motive := fun _ => ℕ) 1 2 (Nat.beq (Nat.mod d 3) 0)))

theorem kapOf_mod (d h h' : ℕ) : kapOf d h h' = kapOf (d % 3) h h' := by
  have e : Nat.mod (d % 3) 3 = Nat.mod d 3 := Nat.mod_mod d 3
  unfold kapOf
  rw [e]

theorem kapOf_valid (d h h' h₂ h₂' : ℕ) (hh : h < 2) (hh' : h' < 2) (hh₂ : h₂ < 2)
    (hh₂' : h₂' < 2) : kapOf d h h' < 4 ∧ (kapOf d h h' = kapOf d h₂ h₂' → h = h₂ ∧ h' = h₂') := by
  have key : ∀ e : Fin 3, ∀ h h' h₂ h₂' : Fin 2, kapOf e h h' < 4 ∧
      (kapOf e h h' = kapOf e h₂ h₂' → h.val = h₂.val ∧ h'.val = h₂'.val) := by decide
  rw [kapOf_mod d h h', kapOf_mod d h₂ h₂']
  exact key ⟨d % 3, Nat.mod_lt _ (by omega)⟩ ⟨h, hh⟩ ⟨h', hh'⟩ ⟨h₂, hh₂⟩ ⟨h₂', hh₂'⟩

/-- The doubling copies from the partners `pd`. -/
def kapL (pd : List ℕ) (t h h' : ℕ) : ℕ := kapOf (pd.getD t 0) h h'

/-- The copies `b xor q` of a fourfold lift, from the base copies `b` of the slots, two bits
each. -/
def labM (bs : List ℕ) (t q s : ℕ) : ℕ :=
  Nat.xor (Nat.mod (Nat.shiftRight (bs.getD t 0) (Nat.mul 2 s)) 4) q

theorem labM_valid (bs : List ℕ) (t q q' s : ℕ) (hq : q < 4) (hq' : q' < 4) :
    labM bs t q s < 4 ∧ (labM bs t q s = labM bs t q' s → q = q') := by
  have key : ∀ e, e < 4 → ∀ q, q < 4 → ∀ q', q' < 4 →
      Nat.xor e q < 4 ∧ (Nat.xor e q = Nat.xor e q' → q = q') := by decide
  exact key _ (Nat.mod_lt _ (by omega)) q hq q' hq'

/-! ### Digits -/

/-- Two bits per square `j = s m + i` of word `t - t₀`: the row reflection and the column
reflection. -/
def dig1r (ws : List ℕ) (m t0 t s i : ℕ) : Bool :=
  dbit (ws.getD (Nat.sub t t0) 0) (Nat.add (Nat.mul 2 (Nat.add (Nat.mul s m) i)) 1)

def dig1c (ws : List ℕ) (m t0 t s i : ℕ) : Bool :=
  dbit (ws.getD (Nat.sub t t0) 0) (Nat.mul 2 (Nat.add (Nat.mul s m) i))

/-- The digits of a doubling, for class `2 (t - t₀) + h`. -/
def digDr (ws : List ℕ) (M t0 t h h' i : ℕ) : Bool :=
  dbit (ws.getD (Nat.add (Nat.mul 2 (Nat.sub t t0)) h) 0)
    (Nat.add (Nat.mul 2 (Nat.add (Nat.mul h' M) i)) 1)

def digDc (ws : List ℕ) (M t0 t h h' i : ℕ) : Bool :=
  dbit (ws.getD (Nat.add (Nat.mul 2 (Nat.sub t t0)) h) 0)
    (Nat.mul 2 (Nat.add (Nat.mul h' M) i))

/-- The digits of a fourfold lift, for class `4 (t - t₀) + q`. -/
def digMr (ws : List ℕ) (M t0 t q s i : ℕ) : Bool :=
  dbit (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0)
    (Nat.add (Nat.mul 2 (Nat.add (Nat.mul s M) i)) 1)

def digMc (ws : List ℕ) (M t0 t q s i : ℕ) : Bool :=
  dbit (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0)
    (Nat.mul 2 (Nat.add (Nat.mul s M) i))

/-- `w`, negated when `n = 1`. -/
def bneg (w : Bool) (n : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) w (Bool.rec (motive := fun _ => Bool) true false w)
    (Nat.beq n 1)

/-- Paired digits of a fourfold lift: square `(i, 2a + b)` reflects its row by bit `4i + a` and
its column by bit `4i + 2 + b`, negated in slot `b = 1` and in slot `a = 1`. -/
def digPr (ws : List ℕ) (t0 t q s i : ℕ) : Bool :=
  bneg (dbit (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0)
    (Nat.add (Nat.mul 4 i) (Nat.div s 2))) (Nat.mod s 2)

def digPc (ws : List ℕ) (t0 t q s i : ℕ) : Bool :=
  bneg (dbit (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0)
    (Nat.add (Nat.add (Nat.mul 4 i) 2) (Nat.mod s 2))) (Nat.div s 2)

/-- Paired row digits of a first level: square `(i, 2a + b)` reflects its row by bit `2i + a`,
negated in slot `b = 1`, and its column when `a = 1`. -/
def dig1Pr (ws : List ℕ) (t0 t s i : ℕ) : Bool :=
  bneg (dbit (ws.getD (Nat.sub t t0) 0) (Nat.add (Nat.mul 2 i) (Nat.div s 2))) (Nat.mod s 2)

def dig1Pc (_t s _i : ℕ) : Bool := Nat.beq (Nat.div s 2) 1

end QueensChromatic
