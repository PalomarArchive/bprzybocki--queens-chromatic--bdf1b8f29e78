module

public import QueensChromatic.Families.OddOnceColoring
public import Mathlib.Algebra.Ring.GeomSum

/-!
# The construction for odd orders with exactly one factor of three

Let `m ≡ 5 (mod 6)` with `m ≥ 17`, or `m ≡ 1 (mod 6)` with `m ≥ 43`. By
`OddOnce.colorable_of_tables` it suffices to give a valid phase table at every `(m, u)`.

*Insertion.* Suppose a table at `(m, u)` repeats with period 18 on a window `[s, s + 23]`.
Copying the block `[s, s + 17]` immediately before `s` gives a valid table at `(m + 18, u + 18)`
when the window lies in `[8, u - 3]`, and at `(m + 18, u)` when it lies in
`[max(8, u + 4), m - 7]`. The window persists, so this can be repeated.

*Reduction.* With threshold `T = 42` for `m ≡ 5` and `T = 54` for `m ≡ 1 (mod 6)`, reduce each of
the lengths `u` and `m - 1 - u` that is at least `T` to its representative modulo 18 in
`[T, T + 17]`. The reduced lengths `L₀, R₀` give a base pair `(L₀ + R₀ + 1, L₀)`. Every base pair
has a certificate: a valid table with a window on each side of length at least `T`
(`BaseCerts`). Inserting on the left and then on the right reaches `(m, u)`.
-/

@[expose] public section

namespace QueensChromatic

namespace OddOnce

/-! ### Inserting 18 rows -/

/-- Insert a copy of the block `[s, s + 17]` immediately before `s`. -/
def insert (φ : ℤ → ℕ → ℤ) (s : ℤ) (y : ℤ) (a : ℕ) : ℤ :=
  if y < s + 18 then φ y a else φ (y - 18) a

/-- The source of index `y` after an insertion at `s`, up to the repetition. -/
def src (s y : ℤ) : ℤ := if y < s + 24 then y else y - 18

/-- The window `[s, s + 23]` lies in `[lo, hi]` and repeats with period 18. -/
def Window (φ : ℤ → ℕ → ℤ) (s lo hi : ℤ) : Prop :=
  lo ≤ s ∧ s + 23 ≤ hi ∧ ∀ h : ℕ, h < 6 → ∀ a : ℕ, a < 3 → φ (s + h) a = φ (s + 18 + h) a

instance (φ : ℤ → ℕ → ℤ) (s lo hi : ℤ) : Decidable (Window φ s lo hi) := by
  unfold Window
  infer_instance

/-- Repetition at `s`. -/
def Rep (φ : ℤ → ℕ → ℤ) (s : ℤ) : Prop :=
  ∀ h : ℕ, h < 6 → ∀ a : ℕ, a < 3 → φ (s + h) a = φ (s + 18 + h) a

theorem insert_eq {φ : ℤ → ℕ → ℤ} {s : ℤ} (hrep : Rep φ s) {y : ℤ} {a : ℕ} (ha : a < 3) :
    insert φ s y a = φ (src s y) a := by
  unfold insert src
  by_cases h1 : y < s + 18
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : y < s + 24
    · rw [ite_eq_left h2]
      have := hrep (y - 18 - s).toNat (by omega) a ha
      rw [show s + (((y - 18 - s).toNat : ℕ) : ℤ) = y - 18 by omega,
        show s + 18 + (((y - 18 - s).toNat : ℕ) : ℤ) = y by omega] at this
      exact this
    · rw [ite_eq_right h2]

theorem insert_partner {φ : ℤ → ℕ → ℤ} {s : ℤ} {m : ℕ} (hrep : Rep φ s) (hs : 8 ≤ s)
    (hsm : s + 27 ≤ m) {y δ : ℤ} (hy0 : 0 ≤ y) (hy1 : y < m + 18) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 6)
    {b : ℕ} (hb : b < 3) :
    insert φ s ((y - δ) % (m + 18)) b = φ ((src s y - δ) % m) b := by
  have hm0 : (0 : ℤ) < m := by omega
  by_cases hyδ : y < δ
  · have e1 : (y - δ) % (m + 18) = y - δ + (m + 18) :=
      emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩
    have e2 : (src s y - δ) % m = y - δ + m := by
      unfold src
      rw [ite_eq_left (by omega)]
      exact emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩
    rw [e1, e2, insert_eq hrep hb]
    unfold src
    rw [ite_eq_right (by omega)]
    ring_nf
  · have e1 : (y - δ) % (m + 18) = y - δ := emod_eq_of_dvd (by omega) (by omega) ⟨0, by ring⟩
    rw [e1]
    by_cases hys : y < s + 24
    · have e2 : (src s y - δ) % m = y - δ := by
        unfold src
        rw [ite_eq_left hys]
        exact emod_eq_of_dvd (by omega) (by omega) ⟨0, by ring⟩
      rw [e2, insert_eq hrep hb]
      unfold src
      rw [ite_eq_left (by omega)]
    · have e2 : (src s y - δ) % m = y - 18 - δ := by
        unfold src
        rw [ite_eq_right hys]
        exact emod_eq_of_dvd (by omega) (by omega) ⟨0, by ring⟩
      rw [e2]
      unfold insert
      rw [ite_eq_right (by omega)]
      ring_nf

theorem eps_add_eighteen (m : ℤ) : eps (m + 18) = eps m := by
  unfold eps
  rw [show (m + 18) % 3 = m % 3 by omega]

theorem ell_congr {m m' y y' : ℤ} (hm : (18 : ℤ) ∣ m - m') (hy : (18 : ℤ) ∣ y - y') :
    ell m y = ell m' y' := by
  unfold ell
  apply emod_congr
  have h5 : (18 : ℤ) ∣ m ^ 5 - m' ^ 5 := hm.trans (sub_dvd_pow_sub_pow m m' 5)
  convert dvd_sub (dvd_mul_of_dvd_left (dvd_neg.2 hy) (m ^ 5)) (dvd_mul_of_dvd_right h5 y')
    using 1
  ring

/-- One insertion step, given that the omission predicates are preserved. -/
theorem valid_insert {m : ℕ} {u u' : ℤ} {φ : ℤ → ℕ → ℤ} {s : ℤ} (hv : Valid m u φ)
    (hs : 8 ≤ s) (hsm : s + 27 ≤ m) (hrep : Rep φ s)
    (hO : ∀ y : ℕ, y < m + 18 → ∀ a d : ℕ, a < 2 → 1 ≤ d → a + d ≤ 2 →
      Omit m u (src s y) a d → Omit (m + 18 : ℕ) u' y a d) :
    Valid (m + 18) u' (insert φ s) := by
  intro y hy a ha d hd3 hd1 had
  have hσ0 : 0 ≤ src s y := by unfold src; split_ifs <;> omega
  have hσ1 : src s y < m := by unfold src; split_ifs <;> omega
  obtain ⟨T1, T2, T3⟩ := hv (src s y).toNat (by omega) a ha d hd3 hd1 had
  rw [Int.toNat_of_nonneg hσ0] at T1 T2 T3
  have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg _
  have hy1 : (y : ℤ) < m + 18 := by exact_mod_cast hy
  push_cast
  rw [eps_add_eighteen,
    insert_partner (δ := 2 * d) (b := a + d) hrep hs hsm hy0 hy1 (by omega) (by omega) (by omega),
    insert_partner (δ := 3 * d) (b := a + d) hrep hs hsm hy0 hy1 (by omega) (by omega) (by omega),
    insert_eq (y := (y : ℤ)) (a := a) hrep (by omega),
    insert_eq (y := (y : ℤ)) (a := a + d) hrep (by omega)]
  refine ⟨T1, T2, fun hn => T3 fun ho => hn ?_⟩
  have := hO y hy a d ha hd1 had ho
  push_cast at this
  exact this

theorem mod_six_add {m : ℕ} : ((m + 18 : ℕ) : ℤ) % 6 = (m : ℤ) % 6 := by
  push_cast
  omega

/-- The omission predicates are preserved by a left insertion. -/
theorem omit_left {m : ℕ} (hm : Nat.Coprime m 6) {u s : ℤ} (hs : 8 ≤ s) (hsu : s + 23 ≤ u - 3)
    (hu : u < m) {y : ℕ} (_hy : y < m + 18) {a d : ℕ} (ha : a < 2) (had : a + d ≤ 2) :
    Omit m u (src s y) a d → Omit (m + 18 : ℕ) (u + 18) y a d := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hl : ell ((m + 18 : ℕ) : ℤ) y = ell m (src s y) :=
    ell_congr ⟨1, by push_cast; ring⟩ (by unfold src; split_ifs; exacts [⟨0, by ring⟩, ⟨1, by ring⟩])
  unfold Omit
  rw [hl, mod_six_add]
  push_cast
  unfold src
  generalize ell m (if (y : ℤ) < s + 24 then (y : ℤ) else y - 18) = l
  split_ifs <;> omega

/-- The omission predicates are preserved by a right insertion. -/
theorem omit_right {m : ℕ} (hm : Nat.Coprime m 6) {u s : ℤ} (hs : 8 ≤ s) (hsu : u + 4 ≤ s)
    (hsm : s + 23 ≤ m - 7) (hu0 : 0 ≤ u) {y : ℕ} (_hy : y < m + 18) {a d : ℕ} (ha : a < 2)
    (had : a + d ≤ 2) :
    Omit m u (src s y) a d → Omit (m + 18 : ℕ) u y a d := by
  obtain ⟨h2, h3⟩ := coprime_six_mod hm
  have hl : ell ((m + 18 : ℕ) : ℤ) y = ell m (src s y) :=
    ell_congr ⟨1, by push_cast; ring⟩ (by unfold src; split_ifs; exacts [⟨0, by ring⟩, ⟨1, by ring⟩])
  unfold Omit
  rw [hl, mod_six_add]
  push_cast
  unfold src
  generalize ell m (if (y : ℤ) < s + 24 then (y : ℤ) else y - 18) = l
  split_ifs <;> omega

theorem rep_insert_self (φ : ℤ → ℕ → ℤ) (s : ℤ) : Rep (insert φ s) s := by
  intro h hh a _
  unfold insert
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  ring_nf

theorem rep_insert_shift {φ : ℤ → ℕ → ℤ} {s s' : ℤ} (hrep : Rep φ s') (hss : s + 18 ≤ s') :
    Rep (insert φ s) (s' + 18) := by
  intro h hh a ha
  unfold insert
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have := hrep h hh a ha
  ring_nf at this ⊢
  exact this

/-! ### Iterated insertions -/

/-- The state before `nL` insertions on the left and `nR` on the right. -/
def Good (m : ℕ) (u : ℤ) (φ : ℤ → ℕ → ℤ) (sL sR : ℤ) (nL nR : ℕ) : Prop :=
  Valid m u φ ∧ (0 < nL → Window φ sL 8 (u - 3)) ∧
    (0 < nR → Window φ sR (max 8 (u + 4)) (m - 7))

theorem good_right {m : ℕ} (hm : Nat.Coprime m 6) {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u < m)
    {φ : ℤ → ℕ → ℤ} {sL sR : ℤ} (nR : ℕ) (hg : Good m u φ sL sR 0 nR) :
    ∃ ψ, Valid (m + 18 * nR) u ψ := by
  induction nR generalizing m φ with
  | zero => exact ⟨φ, by simpa using hg.1⟩
  | succ n ih =>
    obtain ⟨hv, -, hw⟩ := hg
    obtain ⟨hlo, hhi, hrep⟩ := hw (by omega)
    have hv' := valid_insert (u' := u) hv (by omega) (by omega) hrep fun y hy a d ha _ had =>
      omit_right hm (by omega) (by omega) (by omega) hu0 hy ha had
    have hm' : Nat.Coprime (m + 18) 6 := by
      rw [show m + 18 = m + 6 * 3 by norm_num, Nat.coprime_add_mul_left_left]
      exact hm
    obtain ⟨ψ, hψ⟩ := ih hm' (by push_cast; omega) (φ := insert φ sR) ⟨hv', by simp,
      fun _ => ⟨by omega, by push_cast; omega, rep_insert_self φ sR⟩⟩
    exact ⟨ψ, by rw [show m + 18 * (n + 1) = m + 18 + 18 * n by ring]; exact hψ⟩

theorem good_left {m : ℕ} (hm : Nat.Coprime m 6) {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u < m)
    {φ : ℤ → ℕ → ℤ} {sL sR : ℤ} (nL nR : ℕ) (hg : Good m u φ sL sR nL nR) :
    ∃ ψ, Valid (m + 18 * (nL + nR)) (u + 18 * nL) ψ := by
  induction nL generalizing m u φ sR with
  | zero =>
    obtain ⟨ψ, hψ⟩ := good_right hm hu0 hu1 nR hg
    exact ⟨ψ, by simpa using hψ⟩
  | succ n ih =>
    obtain ⟨hv, hwL, hwR⟩ := hg
    obtain ⟨hlo, hhi, hrep⟩ := hwL (by omega)
    have hv' := valid_insert (u' := u + 18) hv (by omega) (by omega) hrep
      fun y hy a d ha _ had => omit_left hm (by omega) (by omega) hu1 hy ha had
    have hm' : Nat.Coprime (m + 18) 6 := by
      rw [show m + 18 = m + 6 * 3 by norm_num, Nat.coprime_add_mul_left_left]
      exact hm
    obtain ⟨ψ, hψ⟩ := ih hm' (u := u + 18) (by omega) (by push_cast; omega)
      (φ := insert φ sL) (sR := sR + 18)
      ⟨hv', fun _ => ⟨by omega, by omega, rep_insert_self φ sL⟩, fun hn => by
        obtain ⟨hlo', hhi', hrep'⟩ := hwR hn
        exact ⟨by omega, by push_cast; omega, rep_insert_shift hrep' (by omega)⟩⟩
    refine ⟨ψ, ?_⟩
    rw [show m + 18 * (n + 1 + nR) = m + 18 + 18 * (n + nR) by ring,
      show u + 18 * ((n + 1 : ℕ) : ℤ) = u + 18 + 18 * (n : ℤ) by push_cast; ring]
    exact hψ

/-! ### Reduction to the base pairs -/

/-- The threshold `T` for the reduction. -/
def thr (m : ℕ) : ℕ := if m % 6 = 5 then 42 else 54

/-- The least `m` of the family with residue `m mod 6`. -/
def minM (m : ℕ) : ℕ := if m % 6 = 5 then 17 else 43

/-- The base pairs `(m₀, u₀)`. -/
def IsBase (m0 u0 : ℕ) : Prop :=
  (m0 % 6 = 5 ∨ m0 % 6 = 1) ∧ minM m0 ≤ m0 ∧ u0 < m0 ∧ u0 < thr m0 + 18 ∧
    m0 - 1 - u0 < thr m0 + 18

instance (m0 u0 : ℕ) : Decidable (IsBase m0 u0) := by
  unfold IsBase
  infer_instance

/-- A certificate at a base pair: a valid table, with a window on each long side. -/
def CertOK (m0 u0 : ℕ) (φ : ℤ → ℕ → ℤ) (sL sR : ℤ) : Prop :=
  Valid m0 u0 φ ∧ (thr m0 ≤ u0 → Window φ sL 8 ((u0 : ℤ) - 3)) ∧
    (thr m0 ≤ m0 - 1 - u0 → Window φ sR (max 8 ((u0 : ℤ) + 4)) ((m0 : ℤ) - 7))

/-- **Computational hypothesis**: every base pair has a certificate. -/
def BaseCerts : Prop := ∀ m0 u0 : ℕ, IsBase m0 u0 → ∃ φ sL sR, CertOK m0 u0 φ sL sR

/-- The length `L` reduced modulo 18 to `[T, T + 17]` when it is at least `T`. -/
def red (T L : ℕ) : ℕ := if L < T then L else T + (L - T) % 18

theorem red_spec (T L : ℕ) : red T L ≤ L ∧ red T L < T + 18 ∧ 18 ∣ L - red T L ∧
    (red T L < L → T ≤ red T L) := by
  unfold red
  split_ifs with h
  · exact ⟨le_rfl, by omega, by simp, fun h' => absurd h' (lt_irrefl _)⟩
  · refine ⟨by omega, by omega, ?_, fun _ => by omega⟩
    exact ⟨(L - T) / 18, by omega⟩

theorem valid_of_base (hB : BaseCerts) {m : ℕ} (h : OddOnceHyp m) {u : ℕ} (hu : u < m) :
    ∃ φ, Valid m u φ := by
  have hm : Nat.Coprime m 6 := by
    rw [coprime_six_iff]
    unfold OddOnceHyp at h
    omega
  have hT : thr m = if m % 6 = 5 then 42 else 54 := rfl
  obtain ⟨l1, l2, ⟨kL, hkL⟩, l4⟩ := red_spec (thr m) u
  obtain ⟨r1, r2, ⟨kR, hkR⟩, r4⟩ := red_spec (thr m) (m - 1 - u)
  set L0 := red (thr m) u
  set R0 := red (thr m) (m - 1 - u)
  have hm0 : m = (L0 + R0 + 1) + 18 * (kL + kR) := by omega
  have hthr : thr (L0 + R0 + 1) = thr m := by unfold thr; split_ifs <;> omega
  have hbase : IsBase (L0 + R0 + 1) L0 := by
    unfold IsBase minM
    unfold OddOnceHyp at h
    rw [hthr]
    unfold thr at *
    split_ifs at * <;> omega
  obtain ⟨φ, sL, sR, hv, hwL, hwR⟩ := hB _ _ hbase
  have hm' : Nat.Coprime (L0 + R0 + 1) 6 := by
    rw [coprime_six_iff] at hm ⊢
    omega
  obtain ⟨ψ, hψ⟩ := good_left hm' (u := L0) (by omega) (by push_cast; omega) kL kR
    ⟨hv, fun hk => hwL (by rw [hthr]; omega),
      fun hk => hwR (by rw [hthr]; omega)⟩
  refine ⟨ψ, ?_⟩
  rw [show L0 + R0 + 1 + 18 * (kL + kR) = m by omega,
    show (L0 : ℤ) + 18 * (kL : ℤ) = u by omega] at hψ
  exact hψ

/-- **Odd orders with one factor of three**, from the base certificates. -/
theorem colorable_of_base (hB : BaseCerts) {m : ℕ} (h : OddOnceHyp m) :
    (queenGraph (3 * m)).Colorable (3 * m) := by
  have hm : Nat.Coprime m 6 := by
    rw [coprime_six_iff]
    unfold OddOnceHyp at h
    omega
  have hex : ∀ u : ℤ, ∃ φ, 0 ≤ u → u < m → Valid m u φ := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < m
    · obtain ⟨φ, hφ⟩ := valid_of_base hB h (u := u.toNat) (by omega)
      exact ⟨φ, fun _ _ => by rwa [Int.toNat_of_nonneg hu.1] at hφ⟩
    · exact ⟨fun _ _ => 0, fun h0 h1 => absurd ⟨h0, h1⟩ hu⟩
  choose Φ hΦ using hex
  exact colorable_of_tables hm hΦ

end OddOnce

end QueensChromatic
