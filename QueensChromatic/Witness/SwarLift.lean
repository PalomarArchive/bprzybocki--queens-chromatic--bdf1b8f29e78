module

public import QueensChromatic.Witness.Lift
public import QueensChromatic.Witness.Swar

/-!
# Packed checks of lifts

The levels of a lift (`row1`, `col1`, `rowD`, `colD`, `rowM`, `colM`) computed on whole classes at
once, in fields of 16 bits, and the check of a class of the last level by sorting its four
keys.
-/

@[expose] public section

namespace QueensChromatic

/-! ### Constants and scalars -/

theorem dbit_eq (W k : ℕ) : dbit W k = decide (W / 2 ^ k % 2 = 1) := by
  change Nat.beq (W >>> k &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (W / 2 ^ k) with h | h <;> rw [h] <;> rfl

theorem fldw_eq (b w i : ℕ) : fldw b w i = fw b w i := by
  change (w >>> (b * i)) % (1 <<< b) = _
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
  rfl

theorem bit_toNat (x : ℕ) : x % 2 = (decide (x % 2 = 1)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

/-- `1` in each of the first `n` fields of `ones`. -/
def pOnes (ones n : ℕ) : ℕ := Nat.land ones (trim n 0)

/-- `c` in each of the first `n` fields of `ones`. -/
def pE (ones n c : ℕ) : ℕ := Nat.mul (pOnes ones n) c

theorem pOnes_eq {N n : ℕ} (hn : n ≤ N) : pOnes (pkw 16 (fun _ => 1) N) n = pkw 16 (fun _ => 1) n := by
  unfold pOnes; rw [ones_trim hn, Nat.sub_zero]

theorem pE_eq {N n : ℕ} (hn : n ≤ N) (c : ℕ) : pE (pkw 16 (fun _ => 1) N) n c = pkw 16 (fun _ => c) n := by
  unfold pE
  rw [pOnes_eq hn]
  change pkw 16 _ n * c = _
  rw [Nat.mul_comm, pkw_mul]
  exact pkw_congr fun _ _ => Nat.mul_one c

/-- The fields of `a` bits of `x`, `i < n`, in fields of 16 bits. -/
def cvec (a n x : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  spr (Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul a n)) 1)) ms

theorem cvec_eq {a n d x : ℕ} (ha : a ≤ 16) (hn : n ≤ 2 ^ d) {ms : List (ℕ × ℕ)}
    (h : sprChk a d 0 ms = true) : cvec a n x ms = pkw 16 (fw a x) n := by
  have hx : Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul a n)) 1) = x % 2 ^ (a * n) := by
    change x &&& (1 <<< (a * n)) - 1 = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : x % 2 ^ (a * n) < 2 ^ (a * 2 ^ d) :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a hn))
  unfold cvec
  rw [hx, spr_eq ha h hlt, pkw_zero_tail hn (fun i h1 _ => by
    unfold fw
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a h1)))]
    rfl)]
  exact pkw_congr fun i hi => fw_mod_eq hi

theorem slot_lt {M j K : ℕ} (hM : 0 < M) (hj : j < K * M) : j / M < K :=
  (Nat.div_lt_iff_lt_mul hM).2 hj

theorem bnd_lt {n N : ℕ} {F : ℕ → ℕ} (hN : N ≤ 2 ^ 16) (h : ∀ i, i < n → F i < N) : Bnd 16 F n :=
  bnd_of_le hN h

/-! ### The first level -/

/-- The rows of record `t` of the first level; `R0` holds `4 (j % m) + 2 (j / m / 2)`. -/
def lev1R (ones m W R0 : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  pref (dvec 2 1 (Nat.mul 4 m) W ms (pOnes ones (Nat.mul 4 m))) (pE ones (Nat.mul 4 m) (Nat.sub (Nat.mul 4 m) 1)) R0

/-- The columns of record `t` of the first level, from the source columns `Sv` of its four
labels; `OFF` holds `2 (j / m % 2)`. -/
def lev1C (ones m W OFF : ℕ) (ms : List (ℕ × ℕ)) (Sv : List ℕ) : ℕ :=
  pref (dvec 2 0 (Nat.mul 4 m) W ms (pOnes ones (Nat.mul 4 m))) (pE ones (Nat.mul 4 m) (Nat.sub (Nat.mul 4 m) 1))
    (Nat.add (Nat.mul 4 (joinL m Sv)) OFF)

/-- The digits `dr t` of the squares `j` are the bits `2j + o` of `W`. -/
def DigW (W o n : ℕ) (D : ℕ → Bool) : Prop := ∀ j, j < n → D j = decide (W / 2 ^ (2 * j + o) % 2 = 1)

theorem lev1R_gen {N m d : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ 2 ^ d) (hd : 2 ^ d ≤ N) (h16 : 4 * m ≤ 2 ^ 16)
    {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (W t : ℕ) {dr : ℕ → ℕ → ℕ → Bool}
    (hdr : DigW W 1 (4 * m) fun j => dr t (j / m) (j % m)) {R0 : ℕ}
    (hR : R0 = pkw 16 (fun j => 4 * (j % m) + 2 * (j / m / 2)) (4 * m)) :
    lev1R (pkw 16 (fun _ => 1) N) m W R0 ms = pkw 16 (fun j => row1 m dr t (j / m) (j % m)) (4 * m) := by
  unfold lev1R
  rw [show Nat.mul 4 m = 4 * m from rfl, show Nat.sub (4 * m) 1 = 4 * m - 1 from rfl,
    pOnes_eq (by omega), pE_eq (by omega), dvec_eq (by decide) (by decide) h4 hms, hR,
    pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 1))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := slot_lt hm (by omega : j < 4 * m)
      have := Nat.mod_lt j hm
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [row1_eq, rf_eq, show dr t (j / m) (j % m) = _ from hdr j hj]
  simp

theorem lev1C_gen {N m d : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ 2 ^ d) (hd : 2 ^ d ≤ N) (h16 : 4 * m ≤ 2 ^ 16)
    {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (W t : ℕ) {dc : ℕ → ℕ → ℕ → Bool}
    (hdc : DigW W 0 (4 * m) fun j => dc t (j / m) (j % m))
    {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ} (hg : ∀ s i, s < 4 → i < m → g s (L t s) i < m)
    {Sv : List ℕ} (hl : Sv.length = 4) (hS : ∀ s, s < 4 → Sv.getD s 0 = pkw 16 (g s (L t s)) m)
    {OFF : ℕ} (hO : OFF = pkw 16 (fun j => 2 * (j / m % 2)) (4 * m)) :
    lev1C (pkw 16 (fun _ => 1) N) m W OFF ms Sv =
      pkw 16 (fun j => col1 m g L dc t (j / m) (j % m)) (4 * m) := by
  unfold lev1C
  have hb : ∀ s, s < Sv.length → Bnd 16 (g s (L t s)) m := fun s hs =>
    bnd_lt (by omega) fun i hi => hg s i (by omega) hi
  rw [show Nat.mul 4 m = 4 * m from rfl, show Nat.sub (4 * m) 1 = 4 * m - 1 from rfl,
    pOnes_eq (by omega), pE_eq (by omega), dvec_eq (by decide) (by decide) h4 hms, hO,
    joinL_eq hm Sv (fun s => g s (L t s)) (fun s hs => hS s (by omega)) hb, hl]
  change pref _ _ (4 * pkw 16 _ (4 * m) + pkw 16 _ (4 * m)) = _
  rw [pkw_mul, pkw_add, pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 0))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := slot_lt hm (by omega : j < 4 * m)
      have := hg (j / m) (j % m) this (Nat.mod_lt j hm)
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [col1_eq, rf_eq, show dc t (j / m) (j % m) = _ from hdc j hj]
  simp

theorem dig1r_w (ws : List ℕ) {m : ℕ} (t0 t : ℕ) :
    DigW (ws.getD (t - t0) 0) 1 (4 * m) fun j => dig1r ws m t0 t (j / m) (j % m) := fun j _ => by
  unfold dig1r
  beta_reduce
  rw [dbit_eq]
  change decide (ws.getD (t - t0) 0 / 2 ^ (2 * (j / m * m + j % m) + 1) % 2 = 1) = _
  rw [Nat.div_add_mod']

theorem dig1c_w (ws : List ℕ) {m : ℕ} (t0 t : ℕ) :
    DigW (ws.getD (t - t0) 0) 0 (4 * m) fun j => dig1c ws m t0 t (j / m) (j % m) := fun j _ => by
  unfold dig1c
  beta_reduce
  rw [dbit_eq]
  change decide (ws.getD (t - t0) 0 / 2 ^ (2 * (j / m * m + j % m)) % 2 = 1) = _
  rw [Nat.div_add_mod', Nat.add_zero]

theorem lev1R_eq {N m d : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ 2 ^ d) (hd : 2 ^ d ≤ N) (h16 : 4 * m ≤ 2 ^ 16)
    {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ) (t : ℕ) {R0 : ℕ}
    (hR : R0 = pkw 16 (fun j => 4 * (j % m) + 2 * (j / m / 2)) (4 * m)) :
    lev1R (pkw 16 (fun _ => 1) N) m (ws.getD t 0) R0 ms =
      pkw 16 (fun j => row1 m (dig1r ws m 0) t (j / m) (j % m)) (4 * m) :=
  lev1R_gen hm h4 hd h16 hms _ t (dig1r_w ws (m := m) 0 t) hR

theorem lev1C_eq {N m d : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ 2 ^ d) (hd : 2 ^ d ≤ N) (h16 : 4 * m ≤ 2 ^ 16)
    {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ) (t : ℕ)
    {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ} (hg : ∀ s i, s < 4 → i < m → g s (L t s) i < m)
    {Sv : List ℕ} (hl : Sv.length = 4) (hS : ∀ s, s < 4 → Sv.getD s 0 = pkw 16 (g s (L t s)) m)
    {OFF : ℕ} (hO : OFF = pkw 16 (fun j => 2 * (j / m % 2)) (4 * m)) :
    lev1C (pkw 16 (fun _ => 1) N) m (ws.getD t 0) OFF ms Sv =
      pkw 16 (fun j => col1 m g L (dig1c ws m 0) t (j / m) (j % m)) (4 * m) :=
  lev1C_gen hm h4 hd h16 hms _ t (dig1c_w ws (m := m) 0 t) hg hl hS hO

/-! ### Doublings -/

/-- The rows of class `2t + h` of a doubling, from the rows `A` of class `t`; `k0, k1` are the
copies of its two halves. -/
def levDR (ones M A k0 k1 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  pref (dvec 2 1 (Nat.mul 2 M) W ms (pOnes ones (Nat.mul 2 M)))
    (pE ones (Nat.mul 2 M) (Nat.sub (Nat.mul 2 M) 1))
    (Nat.mul 2 (joinL M [prf (cr k0) (pE ones M (Nat.sub M 1)) A,
      prf (cr k1) (pE ones M (Nat.sub M 1)) A]))

def levDC (ones M A k0 k1 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  pref (dvec 2 0 (Nat.mul 2 M) W ms (pOnes ones (Nat.mul 2 M)))
    (pE ones (Nat.mul 2 M) (Nat.sub (Nat.mul 2 M) 1))
    (Nat.mul 2 (joinL M [prf (cc k0) (pE ones M (Nat.sub M 1)) A,
      prf (cc k1) (pE ones M (Nat.sub M 1)) A]))

theorem joinL_eq2 {M : ℕ} (hM : 0 < M) {a b : ℕ} (S : ℕ → ℕ → ℕ) (ha : a = pkw 16 (S 0) M)
    (hb : b = pkw 16 (S 1) M) (hB : ∀ s, s < 2 → Bnd 16 (S s) M) :
    joinL M [a, b] = pkw 16 (fun j => S (j / M) (j % M)) (2 * M) :=
  joinL_eq hM [a, b] S (fun s hs => by
    have : s = 0 ∨ s = 1 := by simp at hs; omega
    rcases this with rfl | rfl
    · exact ha
    · exact hb) (fun s hs => hB s (by simpa using hs))

theorem joinL_eq4 {M : ℕ} (hM : 0 < M) {a b c d : ℕ} (S : ℕ → ℕ → ℕ) (ha : a = pkw 16 (S 0) M)
    (hb : b = pkw 16 (S 1) M) (hc : c = pkw 16 (S 2) M) (hd : d = pkw 16 (S 3) M)
    (hB : ∀ s, s < 4 → Bnd 16 (S s) M) :
    joinL M [a, b, c, d] = pkw 16 (fun j => S (j / M) (j % M)) (4 * M) :=
  joinL_eq hM [a, b, c, d] S (fun s hs => by
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd) (fun s hs => hB s (by simpa using hs))

theorem join2_rf {M : ℕ} (hM : 0 < M) (b : ℕ → Bool) {X : ℕ → ℕ} (hX : ∀ i, i < M → X i < M)
    (h16 : M ≤ 2 ^ 16) :
    joinL M [pkw 16 (fun i => if b 0 then M - 1 - X i else X i) M,
      pkw 16 (fun i => if b 1 then M - 1 - X i else X i) M] =
      pkw 16 (fun j => rf (b (j / M)) M (X (j % M))) (2 * M) :=
  joinL_eq2 hM (fun s i => rf (b s) M (X i)) (pkw_congr fun _ _ => (rf_eq _ _ _).symm)
    (pkw_congr fun _ _ => (rf_eq _ _ _).symm) (fun _ _ => bnd_lt h16 fun i hi => rf_lt _ (hX i hi))

theorem join4_rf {M : ℕ} (hM : 0 < M) (b : ℕ → Bool) {X : ℕ → ℕ} (hX : ∀ i, i < M → X i < M)
    (h16 : M ≤ 2 ^ 16) :
    joinL M [pkw 16 (fun i => if b 0 then M - 1 - X i else X i) M,
      pkw 16 (fun i => if b 1 then M - 1 - X i else X i) M,
      pkw 16 (fun i => if b 2 then M - 1 - X i else X i) M,
      pkw 16 (fun i => if b 3 then M - 1 - X i else X i) M] =
      pkw 16 (fun j => rf (b (j / M)) M (X (j % M))) (4 * M) :=
  joinL_eq4 hM (fun s i => rf (b s) M (X i)) (pkw_congr fun _ _ => (rf_eq _ _ _).symm)
    (pkw_congr fun _ _ => (rf_eq _ _ _).symm) (pkw_congr fun _ _ => (rf_eq _ _ _).symm)
    (pkw_congr fun _ _ => (rf_eq _ _ _).symm) (fun _ _ => bnd_lt h16 fun i hi => rf_lt _ (hX i hi))

theorem levDR_gen {N M d : ℕ} (hM : 0 < M) (h2 : 2 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 2 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {Pr : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ} (t h : ℕ) (hP : ∀ i, i < M → Pr t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pr t) M) (W : ℕ) {dr : ℕ → ℕ → ℕ → ℕ → Bool}
    (hdr : DigW W 1 (2 * M) fun j => dr t h (j / M) (j % M)) :
    levDR (pkw 16 (fun _ => 1) N) M A (kap t h 0) (kap t h 1) W ms =
      pkw 16 (fun j => rowD M Pr kap dr t h (j / M) (j % M)) (2 * M) := by
  unfold levDR
  rw [show Nat.mul 2 M = 2 * M from rfl, show Nat.sub (2 * M) 1 = 2 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    dvec_eq (by decide) (by decide) h2 hms, hA, prf_eq _ hP, prf_eq _ hP,
    join2_rf hM (fun s => cr (kap t h s)) hP (by omega)]
  change pref _ _ (2 * pkw 16 _ (2 * M)) = _
  rw [pkw_mul, pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 1))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cr (kap t h (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [rowD_eq, rf_eq (dr _ _ _ _), show dr t h (j / M) (j % M) = _ from hdr j hj]
  simp

theorem levDC_gen {N M d : ℕ} (hM : 0 < M) (h2 : 2 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 2 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {Pc : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ} (t h : ℕ) (hP : ∀ i, i < M → Pc t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pc t) M) (W : ℕ) {dc : ℕ → ℕ → ℕ → ℕ → Bool}
    (hdc : DigW W 0 (2 * M) fun j => dc t h (j / M) (j % M)) :
    levDC (pkw 16 (fun _ => 1) N) M A (kap t h 0) (kap t h 1) W ms =
      pkw 16 (fun j => colD M Pc kap dc t h (j / M) (j % M)) (2 * M) := by
  unfold levDC
  rw [show Nat.mul 2 M = 2 * M from rfl, show Nat.sub (2 * M) 1 = 2 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    dvec_eq (by decide) (by decide) h2 hms, hA, prf_eq _ hP, prf_eq _ hP,
    join2_rf hM (fun s => cc (kap t h s)) hP (by omega)]
  change pref _ _ (2 * pkw 16 _ (2 * M)) = _
  rw [pkw_mul, pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 0))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cc (kap t h (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [colD_eq, rf_eq (dc _ _ _ _), show dc t h (j / M) (j % M) = _ from hdc j hj]
  simp

theorem digDr_w (ws : List ℕ) {M : ℕ} (t0 t h : ℕ) :
    DigW (ws.getD (2 * (t - t0) + h) 0) 1 (2 * M) fun j => digDr ws M t0 t h (j / M) (j % M) :=
  fun j _ => by
    unfold digDr
    beta_reduce
    rw [dbit_eq]
    change decide (ws.getD (2 * (t - t0) + h) 0 / 2 ^ (2 * (j / M * M + j % M) + 1) % 2 = 1) = _
    rw [Nat.div_add_mod']

theorem digDc_w (ws : List ℕ) {M : ℕ} (t0 t h : ℕ) :
    DigW (ws.getD (2 * (t - t0) + h) 0) 0 (2 * M) fun j => digDc ws M t0 t h (j / M) (j % M) :=
  fun j _ => by
    unfold digDc
    beta_reduce
    rw [dbit_eq]
    change decide (ws.getD (2 * (t - t0) + h) 0 / 2 ^ (2 * (j / M * M + j % M)) % 2 = 1) = _
    rw [Nat.div_add_mod', Nat.add_zero]

theorem levDR_eq {N M d : ℕ} (hM : 0 < M) (h2 : 2 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 2 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ)
    {Pr : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ} (t2 : ℕ) (hP : ∀ i, i < M → Pr (t2 / 2) i < M) {A : ℕ}
    (hA : A = pkw 16 (Pr (t2 / 2)) M) :
    levDR (pkw 16 (fun _ => 1) N) M A (kap (t2 / 2) (t2 % 2) 0) (kap (t2 / 2) (t2 % 2) 1)
      (ws.getD t2 0) ms =
      pkw 16 (fun j => rowD M Pr kap (digDr ws M 0) (t2 / 2) (t2 % 2) (j / M) (j % M)) (2 * M) := by
  have e : 2 * (t2 / 2 - 0) + t2 % 2 = t2 := by omega
  have := digDr_w ws (M := M) 0 (t2 / 2) (t2 % 2)
  rw [e] at this
  exact levDR_gen hM h2 hd h16 hms _ _ hP hA _ this

theorem levDC_eq {N M d : ℕ} (hM : 0 < M) (h2 : 2 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 2 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ)
    {Pc : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ} (t2 : ℕ) (hP : ∀ i, i < M → Pc (t2 / 2) i < M) {A : ℕ}
    (hA : A = pkw 16 (Pc (t2 / 2)) M) :
    levDC (pkw 16 (fun _ => 1) N) M A (kap (t2 / 2) (t2 % 2) 0) (kap (t2 / 2) (t2 % 2) 1)
      (ws.getD t2 0) ms =
      pkw 16 (fun j => colD M Pc kap (digDc ws M 0) (t2 / 2) (t2 % 2) (j / M) (j % M)) (2 * M) := by
  have e : 2 * (t2 / 2 - 0) + t2 % 2 = t2 := by omega
  have := digDc_w ws (M := M) 0 (t2 / 2) (t2 % 2)
  rw [e] at this
  exact levDC_gen hM h2 hd h16 hms _ _ hP hA _ this

/-! ### Fourfold lifts -/

theorem bneg_toNat (w : Bool) {n : ℕ} (hn : n < 2) : (bneg w n).toNat = w.toNat ^^^ n := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> cases w <;> rfl

theorem dbit_toNat (W k : ℕ) : (dbit W k).toNat = W / 2 ^ k % 2 := by
  rw [dbit_eq]
  rcases Nat.mod_two_eq_zero_or_one (W / 2 ^ k) with h | h <;> simp [h]

/-- The rows of class `4t + q` of a fourfold lift, from the rows `A` of class `t`, the copies
`l0, …, l3` of the slots and the digit word `W`. -/
def levMR (ones M A l0 l1 l2 l3 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  let o := pOnes ones M
  let d0 := dvec 4 0 M W ms o
  let d1 := dvec 4 1 M W ms o
  let E := pE ones M (Nat.sub M 1)
  let two := pE ones M 2
  pref (joinL M [d0, Nat.xor d0 o, d1, Nat.xor d1 o])
    (pE ones (Nat.mul 4 M) (Nat.sub (Nat.mul 4 M) 1))
    (Nat.add (Nat.mul 4 (joinL M [prf (cr l0) E A, prf (cr l1) E A, prf (cr l2) E A, prf (cr l3) E A]))
      (joinL M [0, 0, two, two]))

def levMC (ones M A l0 l1 l2 l3 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  let o := pOnes ones M
  let d2 := dvec 4 2 M W ms o
  let d3 := dvec 4 3 M W ms o
  let E := pE ones M (Nat.sub M 1)
  let two := pE ones M 2
  pref (joinL M [d2, d3, Nat.xor d2 o, Nat.xor d3 o])
    (pE ones (Nat.mul 4 M) (Nat.sub (Nat.mul 4 M) 1))
    (Nat.add (Nat.mul 4 (joinL M [prf (cc l0) E A, prf (cc l1) E A, prf (cc l2) E A, prf (cc l3) E A]))
      (joinL M [0, two, 0, two]))

theorem pkw_xor_ones {n : ℕ} {F : ℕ → ℕ} (hF : ∀ i, i < n → F i < 2) :
    Nat.xor (pkw 16 F n) (pkw 16 (fun _ => 1) n) = pkw 16 (fun i => F i ^^^ 1) n := by
  change pkw 16 F n ^^^ pkw 16 (fun _ => 1) n = _
  exact pkw_xor (bnd_of_le (by decide) hF) fun _ _ => by norm_num

theorem off4R {M : ℕ} (hM : 0 < M) :
    joinL M [0, 0, pkw 16 (fun _ => 2) M, pkw 16 (fun _ => 2) M] =
      pkw 16 (fun j => 2 * (j / M / 2)) (4 * M) :=
  joinL_eq4 hM (fun s _ => 2 * (s / 2)) (pkw_const_zero 16 M).symm (pkw_const_zero 16 M).symm rfl rfl
    (fun s _ => fun _ _ => by
      have : s / 2 ≤ 1 := by omega
      show 2 * (s / 2) < 2 ^ 16; omega)

theorem off4C {M : ℕ} (hM : 0 < M) :
    joinL M [0, pkw 16 (fun _ => 2) M, 0, pkw 16 (fun _ => 2) M] =
      pkw 16 (fun j => 2 * (j / M % 2)) (4 * M) :=
  joinL_eq4 hM (fun s _ => 2 * (s % 2)) (pkw_const_zero 16 M).symm rfl (pkw_const_zero 16 M).symm rfl
    (fun s _ => fun _ _ => by
      have : s % 2 ≤ 1 := by omega
      show 2 * (s % 2) < 2 ^ 16; omega)

theorem bneg_dbit (W k n : ℕ) (hn : n < 2) :
    (bneg (dbit W k) n).toNat = W / 2 ^ k % 2 ^^^ n := by
  rw [bneg_toNat _ hn, dbit_toNat]

theorem levMR_eq {N M d : ℕ} (hM : 0 < M) (hd' : M ≤ 2 ^ d) (h4 : 4 * M ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 4 d 0 ms = true) (ws : List ℕ)
    {Pr : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t0 t q : ℕ) (hP : ∀ i, i < M → Pr t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pr t) M) :
    levMR (pkw 16 (fun _ => 1) N) M A (lam t q 0) (lam t q 1) (lam t q 2) (lam t q 3)
      (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0) ms =
      pkw 16 (fun j => rowM M Pr lam (digPr ws t0) t q (j / M) (j % M)) (4 * M) := by
  set W := ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0
  unfold levMR
  simp only
  rw [show Nat.mul 4 M = 4 * M from rfl, show Nat.sub (4 * M) 1 = 4 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    pE_eq (by omega), dvec_eq (by decide) (by decide) hd' hms,
    dvec_eq (by decide) (by decide) hd' hms, pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)),
    pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)), hA, prf_eq _ hP, prf_eq _ hP, prf_eq _ hP,
    prf_eq _ hP, join4_rf hM (fun s => cr (lam t q s)) hP (by omega), off4R hM,
    joinL_eq4 hM (fun s i => (bneg (dbit W (4 * i + s / 2)) (s % 2)).toNat)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (fun s _ => fun i _ => lt_of_lt_of_le (Bool.toNat_lt _) (by decide))]
  change pref _ _ (4 * pkw 16 _ (4 * M) + pkw 16 _ (4 * M)) = _
  rw [pkw_mul, pkw_add,
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cr (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      have := slot_lt hM hj
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [rowM_eq, rf_eq (digPr _ _ _ _ _ _)]
  unfold digPr
  simp
  rfl

theorem levMC_eq {N M d : ℕ} (hM : 0 < M) (hd' : M ≤ 2 ^ d) (h4 : 4 * M ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 4 d 0 ms = true) (ws : List ℕ)
    {Pc : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t0 t q : ℕ) (hP : ∀ i, i < M → Pc t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pc t) M) :
    levMC (pkw 16 (fun _ => 1) N) M A (lam t q 0) (lam t q 1) (lam t q 2) (lam t q 3)
      (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0) ms =
      pkw 16 (fun j => colM M Pc lam (digPc ws t0) t q (j / M) (j % M)) (4 * M) := by
  set W := ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0
  unfold levMC
  simp only
  rw [show Nat.mul 4 M = 4 * M from rfl, show Nat.sub (4 * M) 1 = 4 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    pE_eq (by omega), dvec_eq (by decide) (by decide) hd' hms,
    dvec_eq (by decide) (by decide) hd' hms, pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)),
    pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)), hA, prf_eq _ hP, prf_eq _ hP, prf_eq _ hP,
    prf_eq _ hP, join4_rf hM (fun s => cc (lam t q s)) hP (by omega), off4C hM,
    joinL_eq4 hM (fun s i => (bneg (dbit W (4 * i + 2 + s % 2)) (s / 2)).toNat)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (fun s _ => fun i _ => lt_of_lt_of_le (Bool.toNat_lt _) (by decide))]
  change pref _ _ (4 * pkw 16 _ (4 * M) + pkw 16 _ (4 * M)) = _
  rw [pkw_mul, pkw_add,
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cc (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      have := slot_lt hM hj
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [colM_eq, rf_eq (digPc _ _ _ _ _ _)]
  unfold digPc
  simp
  rfl

/-- The rows of class `4t + q` of a fourfold lift with a digit for each square, from the rows
`A` of class `t`. -/
def levMRf (ones M A l0 l1 l2 l3 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  let E := pE ones M (Nat.sub M 1)
  let two := pE ones M 2
  pref (dvec 2 1 (Nat.mul 4 M) W ms (pOnes ones (Nat.mul 4 M)))
    (pE ones (Nat.mul 4 M) (Nat.sub (Nat.mul 4 M) 1))
    (Nat.add (Nat.mul 4 (joinL M [prf (cr l0) E A, prf (cr l1) E A, prf (cr l2) E A, prf (cr l3) E A]))
      (joinL M [0, 0, two, two]))

def levMCf (ones M A l0 l1 l2 l3 W : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  let E := pE ones M (Nat.sub M 1)
  let two := pE ones M 2
  pref (dvec 2 0 (Nat.mul 4 M) W ms (pOnes ones (Nat.mul 4 M)))
    (pE ones (Nat.mul 4 M) (Nat.sub (Nat.mul 4 M) 1))
    (Nat.add (Nat.mul 4 (joinL M [prf (cc l0) E A, prf (cc l1) E A, prf (cc l2) E A, prf (cc l3) E A]))
      (joinL M [0, two, 0, two]))

theorem levMRf_gen {N M d : ℕ} (hM : 0 < M) (h4 : 4 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {Pr : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t q : ℕ) (hP : ∀ i, i < M → Pr t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pr t) M) (W : ℕ) {dr : ℕ → ℕ → ℕ → ℕ → Bool}
    (hdr : DigW W 1 (4 * M) fun j => dr t q (j / M) (j % M)) :
    levMRf (pkw 16 (fun _ => 1) N) M A (lam t q 0) (lam t q 1) (lam t q 2) (lam t q 3) W ms =
      pkw 16 (fun j => rowM M Pr lam dr t q (j / M) (j % M)) (4 * M) := by
  unfold levMRf
  simp only
  rw [show Nat.mul 4 M = 4 * M from rfl, show Nat.sub (4 * M) 1 = 4 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    pE_eq (by omega), dvec_eq (by decide) (by decide) h4 hms, hA, prf_eq _ hP, prf_eq _ hP,
    prf_eq _ hP, prf_eq _ hP, join4_rf hM (fun s => cr (lam t q s)) hP (by omega), off4R hM]
  change pref _ _ (4 * pkw 16 _ (4 * M) + pkw 16 _ (4 * M)) = _
  rw [pkw_mul, pkw_add, pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 1))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cr (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      have := slot_lt hM hj
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [rowM_eq, rf_eq (dr _ _ _ _), show dr t q (j / M) (j % M) = _ from hdr j hj]
  simp

theorem levMCf_gen {N M d : ℕ} (hM : 0 < M) (h4 : 4 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {Pc : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t q : ℕ) (hP : ∀ i, i < M → Pc t i < M) {A : ℕ}
    (hA : A = pkw 16 (Pc t) M) (W : ℕ) {dc : ℕ → ℕ → ℕ → ℕ → Bool}
    (hdc : DigW W 0 (4 * M) fun j => dc t q (j / M) (j % M)) :
    levMCf (pkw 16 (fun _ => 1) N) M A (lam t q 0) (lam t q 1) (lam t q 2) (lam t q 3) W ms =
      pkw 16 (fun j => colM M Pc lam dc t q (j / M) (j % M)) (4 * M) := by
  unfold levMCf
  simp only
  rw [show Nat.mul 4 M = 4 * M from rfl, show Nat.sub (4 * M) 1 = 4 * M - 1 from rfl,
    show Nat.sub M 1 = M - 1 from rfl, pOnes_eq (by omega), pE_eq (by omega), pE_eq (by omega),
    pE_eq (by omega), dvec_eq (by decide) (by decide) h4 hms, hA, prf_eq _ hP, prf_eq _ hP,
    prf_eq _ hP, prf_eq _ hP, join4_rf hM (fun s => cc (lam t q s)) hP (by omega), off4C hM]
  change pref _ _ (4 * pkw 16 _ (4 * M) + pkw 16 _ (4 * M)) = _
  rw [pkw_mul, pkw_add, pkw_congr (fun j _ => bit_toNat (W / 2 ^ (2 * j + 0))),
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := rf_lt (cc (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
      have := slot_lt hM hj
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [colM_eq, rf_eq (dc _ _ _ _), show dc t q (j / M) (j % M) = _ from hdc j hj]
  simp

theorem digMr_w (ws : List ℕ) {M : ℕ} (t0 t q : ℕ) :
    DigW (ws.getD (4 * (t - t0) + q) 0) 1 (4 * M) fun j => digMr ws M t0 t q (j / M) (j % M) :=
  fun j _ => by
    unfold digMr
    beta_reduce
    rw [dbit_eq]
    change decide (ws.getD (4 * (t - t0) + q) 0 / 2 ^ (2 * (j / M * M + j % M) + 1) % 2 = 1) = _
    rw [Nat.div_add_mod']

theorem digMc_w (ws : List ℕ) {M : ℕ} (t0 t q : ℕ) :
    DigW (ws.getD (4 * (t - t0) + q) 0) 0 (4 * M) fun j => digMc ws M t0 t q (j / M) (j % M) :=
  fun j _ => by
    unfold digMc
    beta_reduce
    rw [dbit_eq]
    change decide (ws.getD (4 * (t - t0) + q) 0 / 2 ^ (2 * (j / M * M + j % M)) % 2 = 1) = _
    rw [Nat.div_add_mod', Nat.add_zero]

theorem levMRf_eq {N M d : ℕ} (hM : 0 < M) (h4 : 4 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ)
    {Pr : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t4 : ℕ) (hP : ∀ i, i < M → Pr (t4 / 4) i < M) {A : ℕ}
    (hA : A = pkw 16 (Pr (t4 / 4)) M) :
    levMRf (pkw 16 (fun _ => 1) N) M A (lam (t4 / 4) (t4 % 4) 0) (lam (t4 / 4) (t4 % 4) 1)
      (lam (t4 / 4) (t4 % 4) 2) (lam (t4 / 4) (t4 % 4) 3) (ws.getD t4 0) ms =
      pkw 16 (fun j => rowM M Pr lam (digMr ws M 0) (t4 / 4) (t4 % 4) (j / M) (j % M)) (4 * M) := by
  have e : 4 * (t4 / 4 - 0) + t4 % 4 = t4 := by omega
  have := digMr_w ws (M := M) 0 (t4 / 4) (t4 % 4)
  rw [e] at this
  exact levMRf_gen hM h4 hd h16 hms _ _ hP hA _ this

theorem levMCf_eq {N M d : ℕ} (hM : 0 < M) (h4 : 4 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N)
    (h16 : 4 * M ≤ 2 ^ 16) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ)
    {Pc : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t4 : ℕ) (hP : ∀ i, i < M → Pc (t4 / 4) i < M) {A : ℕ}
    (hA : A = pkw 16 (Pc (t4 / 4)) M) :
    levMCf (pkw 16 (fun _ => 1) N) M A (lam (t4 / 4) (t4 % 4) 0) (lam (t4 / 4) (t4 % 4) 1)
      (lam (t4 / 4) (t4 % 4) 2) (lam (t4 / 4) (t4 % 4) 3) (ws.getD t4 0) ms =
      pkw 16 (fun j => colM M Pc lam (digMc ws M 0) (t4 / 4) (t4 % 4) (j / M) (j % M)) (4 * M) := by
  have e : 4 * (t4 / 4 - 0) + t4 % 4 = t4 := by omega
  have := digMc_w ws (M := M) 0 (t4 / 4) (t4 % 4)
  rw [e] at this
  exact levMCf_gen hM h4 hd h16 hms _ _ hP hA _ this

/-! ### Checks of classes -/

/-- Squares `(r i, c i)`, `i < N`, on distinct rows, columns and diagonals. -/
def AllApart (N : ℕ) (r c : ℕ → ℕ) : Prop :=
  ∀ i i', i < N → i' < N → i ≠ i' →
    r i ≠ r i' ∧ c i ≠ c i' ∧ r i + c i ≠ r i' + c i' ∧ r i + c i' ≠ r i' + c i

/-- The rows, columns, sums and differences of the `N` squares with rows `R` and columns `C`
are distinct. -/
def keyChk (N ones : ℕ) (net : List (ℕ × ℕ)) (R C : ℕ) : Bool :=
  sortOK N ones net R && sortOK N ones net C && sortOK N ones net (Nat.add R C) &&
    sortOK N ones net (Nat.sub (Nat.add R (pE ones N (Nat.sub N 1))) C)

theorem keyChk_spec {N0 N : ℕ} (hN : N ≤ N0) (h15 : 2 * N ≤ 2 ^ 15) {net : List (ℕ × ℕ)}
    (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) {r c : ℕ → ℕ} (hr : ∀ i, i < N → r i < N)
    (hc : ∀ i, i < N → c i < N)
    (h : keyChk N (pkw 16 (fun _ => 1) N0) net (pkw 16 r N) (pkw 16 c N) = true) :
    AllApart N r c := by
  unfold keyChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have br : Bnd 16 r N := bnd_lt (by omega) hr
  have bc : Bnd 16 c N := bnd_lt (by omega) hc
  rw [show Nat.add (pkw 16 r N) (pkw 16 c N) = pkw 16 (fun i => r i + c i) N from pkw_add _ _ _ _]
    at h3
  rw [pE_eq hN, show Nat.sub N 1 = N - 1 from rfl,
    show Nat.add (pkw 16 r N) (pkw 16 (fun _ => N - 1) N) = pkw 16 (fun i => r i + (N - 1)) N
      from pkw_add _ _ _ _,
    show Nat.sub (pkw 16 (fun i => r i + (N - 1)) N) (pkw 16 c N) =
      pkw 16 (fun i => r i + (N - 1) - c i) N
      from pkw_sub fun i hi => by have := hc i hi; omega] at h4
  have i1 := sortOK_spec hN hnet (fun i hi => by have := hr i hi; omega) h1
  have i2 := sortOK_spec hN hnet (fun i hi => by have := hc i hi; omega) h2
  have i3 := sortOK_spec hN hnet (fun i hi => by have := hr i hi; have := hc i hi; omega) h3
  have i4 := sortOK_spec hN hnet (fun i hi => by have := hr i hi; have := hc i hi; omega) h4
  intro i i' hi hi' hne
  refine ⟨fun e => hne (i1 i i' hi hi' e), fun e => hne (i2 i i' hi hi' e),
    fun e => hne (i3 i i' hi hi' e), fun e => hne (i4 i i' hi hi' ?_)⟩
  have := hc i hi
  have := hc i' hi'
  omega

/-- The check of class `4t + q` of a fourfold lift. -/
def mchk (ones : ℕ) (net : List (ℕ × ℕ)) (M : ℕ) (ms : List (ℕ × ℕ)) (Ar Ac l0 l1 l2 l3 W : ℕ) :
    Bool :=
  keyChk (Nat.mul 4 M) ones net (levMR ones M Ar l0 l1 l2 l3 W ms) (levMC ones M Ac l0 l1 l2 l3 W ms)

theorem rowM_lt {M : ℕ} (hM : 0 < M) {Pr : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ}
    {dr : ℕ → ℕ → ℕ → ℕ → Bool} {t q : ℕ} (hP : ∀ i, i < M → Pr t i < M) {j : ℕ} (hj : j < 4 * M) :
    rowM M Pr lam dr t q (j / M) (j % M) < 4 * M := by
  rw [rowM_eq]
  refine rf_lt _ ?_
  have := rf_lt (cr (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
  have := slot_lt hM hj
  omega

theorem colM_lt {M : ℕ} (hM : 0 < M) {Pc : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ}
    {dc : ℕ → ℕ → ℕ → ℕ → Bool} {t q : ℕ} (hP : ∀ i, i < M → Pc t i < M) {j : ℕ} (hj : j < 4 * M) :
    colM M Pc lam dc t q (j / M) (j % M) < 4 * M := by
  rw [colM_eq]
  refine rf_lt _ ?_
  have := rf_lt (cc (lam t q (j / M))) (hP (j % M) (Nat.mod_lt j hM))
  have := slot_lt hM hj
  omega

theorem mchk_spec {N0 M d : ℕ} (hM : 0 < M) (hd' : M ≤ 2 ^ d) (h4 : 4 * M ≤ N0)
    (h15 : 8 * M ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 4 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) (ws : List ℕ)
    {Pr Pc : ℕ → ℕ → ℕ} {lam : ℕ → ℕ → ℕ → ℕ} (t0 t q : ℕ) (hPr : ∀ i, i < M → Pr t i < M)
    (hPc : ∀ i, i < M → Pc t i < M) {Ar Ac : ℕ} (hAr : Ar = pkw 16 (Pr t) M)
    (hAc : Ac = pkw 16 (Pc t) M)
    (h : mchk (pkw 16 (fun _ => 1) N0) net M ms Ar Ac (lam t q 0) (lam t q 1) (lam t q 2)
      (lam t q 3) (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0) = true) :
    AllApart (4 * M) (fun j => rowM M Pr lam (digPr ws t0) t q (j / M) (j % M))
      (fun j => colM M Pc lam (digPc ws t0) t q (j / M) (j % M)) := by
  unfold mchk at h
  rw [levMR_eq hM hd' h4 (by omega) hms ws t0 t q hPr hAr,
    levMC_eq hM hd' h4 (by omega) hms ws t0 t q hPc hAc] at h
  exact keyChk_spec h4 (by omega) hnet (fun j hj => rowM_lt hM hPr hj)
    (fun j hj => colM_lt hM hPc hj) h

/-- **Blocks of a fourfold lift**: the classes `4 (t₀ + u) + q`, `u < c`, from the digit words
`ws`. -/
theorem mblk_spec {N0 M d T : ℕ} (hM : 0 < M) (hd' : M ≤ 2 ^ d) (h4 : 4 * M ≤ N0)
    (h15 : 8 * M ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 4 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) (ws : List ℕ)
    {Pr Pc : ℕ → ℕ → ℕ} (hP : ∀ t i, t < T → i < M → Pr t i < M ∧ Pc t i < M)
    {lam : ℕ → ℕ → ℕ → ℕ} {PR PC : ℕ → ℕ} (hPR : ∀ t, t < T → PR t = pkw 16 (Pr t) M)
    (hPC : ∀ t, t < T → PC t = pkw 16 (Pc t) M) {t0 c : ℕ} (hc : t0 + c ≤ T)
    (h : blk 4 (fun t q => mchk (pkw 16 (fun _ => 1) N0) net M ms (PR t) (PC t) (lam t q 0)
      (lam t q 1) (lam t q 2) (lam t q 3) (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0))
      t0 c = true) :
    ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u q, u < c → q < 4 →
      AllApart (4 * M) (fun j => rowM M Pr lam dr (t0 + u) q (j / M) (j % M))
        (fun j => colM M Pc lam dc (t0 + u) q (j / M) (j % M)) := by
  refine ⟨digPr ws t0, digPc ws t0, fun u q hu hq => ?_⟩
  have ht : t0 + u < T := by omega
  exact mchk_spec hM hd' h4 h15 hms hnet ws t0 (t0 + u) q (fun i hi => (hP _ i ht hi).1)
    (fun i hi => (hP _ i ht hi).2) (hPR _ ht) (hPC _ ht) (blk_spec h u q hu hq)

/-- **Fourfold lifts as the last level**, from checks of the classes. -/
theorem colorable_of_liftM {M T : ℕ} (hT : 0 < T) (hM : M = 4 * T) {Pr Pc : ℕ → ℕ → ℕ}
    (hP : Orb M T Pr Pc) {lam : ℕ → ℕ → ℕ → ℕ}
    (hl : ∀ t q q' s, t < T → q < 4 → q' < 4 → s < 4 →
      lam t q s < 4 ∧ (lam t q s = lam t q' s → q = q'))
    (c nb : ℕ) (hcover : T ≤ nb * c)
    (hb : ∀ k, k < nb → ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u q, u < min c (T - k * c) → q < 4 →
      AllApart (4 * M) (fun j => rowM M Pr lam dr (k * c + u) q (j / M) (j % M))
        (fun j => colM M Pc lam dc (k * c + u) q (j / M) (j % M))) :
    (queenGraph (4 * M)).Colorable (4 * M) := by
  have hM0 : 0 < M := by omega
  choose! DR DC hD using hb
  have hP' := orbM hM0 (by omega) hP hl (fun t q s i => DR (t / c) t q s i)
    (fun t q s i => DC (t / c) t q s i)
  refine colorable_of_orbits (by omega) hP' fun t' => ?_
  intro j j' ht' hj hj' hne
  have ht : t' / 4 < T := by omega
  obtain ⟨k1, k2, k3⟩ := block_of hcover ht
  have h := hD _ k1 (t' / 4 % c) (t' % 4) k2 (by omega)
  rw [k3] at h
  exact h j j' hj hj' hne

/-! ### Doublings as the last level -/

/-- The check of class `2t + h` of a doubling as the last level. -/
def dLchk (ones : ℕ) (net : List (ℕ × ℕ)) (M : ℕ) (ms : List (ℕ × ℕ)) (Ar Ac k0 k1 W : ℕ) : Bool :=
  keyChk (Nat.mul 2 M) ones net (levDR ones M Ar k0 k1 W ms) (levDC ones M Ac k0 k1 W ms)

theorem rowD_lt {M : ℕ} (hM : 0 < M) {Pr : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ}
    {dr : ℕ → ℕ → ℕ → ℕ → Bool} {t h : ℕ} (hP : ∀ i, i < M → Pr t i < M) {j : ℕ} :
    rowD M Pr kap dr t h (j / M) (j % M) < 2 * M := by
  rw [rowD_eq]
  refine rf_lt _ ?_
  have := rf_lt (cr (kap t h (j / M))) (hP (j % M) (Nat.mod_lt j hM))
  omega

theorem colD_lt {M : ℕ} (hM : 0 < M) {Pc : ℕ → ℕ → ℕ} {kap : ℕ → ℕ → ℕ → ℕ}
    {dc : ℕ → ℕ → ℕ → ℕ → Bool} {t h : ℕ} (hP : ∀ i, i < M → Pc t i < M) {j : ℕ} :
    colD M Pc kap dc t h (j / M) (j % M) < 2 * M := by
  rw [colD_eq]
  refine rf_lt _ ?_
  have := rf_lt (cc (kap t h (j / M))) (hP (j % M) (Nat.mod_lt j hM))
  omega

theorem dLblk_spec {N0 M d T : ℕ} (hM : 0 < M) (h2 : 2 * M ≤ 2 ^ d) (hd : 2 ^ d ≤ N0)
    (h15 : 4 * M ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) (ws : List ℕ)
    {Pr Pc : ℕ → ℕ → ℕ} (hP : ∀ t i, t < T → i < M → Pr t i < M ∧ Pc t i < M)
    {kap : ℕ → ℕ → ℕ → ℕ} {PR PC : ℕ → ℕ} (hPR : ∀ t, t < T → PR t = pkw 16 (Pr t) M)
    (hPC : ∀ t, t < T → PC t = pkw 16 (Pc t) M) {t0 c : ℕ} (hc : t0 + c ≤ T)
    (h : blk 2 (fun t h => dLchk (pkw 16 (fun _ => 1) N0) net M ms (PR t) (PC t) (kap t h 0)
      (kap t h 1) (ws.getD (Nat.add (Nat.mul 2 (Nat.sub t t0)) h) 0)) t0 c = true) :
    ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u h, u < c → h < 2 →
      AllApart (2 * M) (fun j => rowD M Pr kap dr (t0 + u) h (j / M) (j % M))
        (fun j => colD M Pc kap dc (t0 + u) h (j / M) (j % M)) := by
  refine ⟨digDr ws M t0, digDc ws M t0, fun u h' hu hh => ?_⟩
  have ht : t0 + u < T := by omega
  have hb := blk_spec h u h' hu hh
  unfold dLchk at hb
  rw [show Nat.add (Nat.mul 2 (Nat.sub (t0 + u) t0)) h' = 2 * (t0 + u - t0) + h' from rfl] at hb
  rw [levDR_gen (kap := kap) hM h2 hd (by omega) hms (t0 + u) h' (fun i hi => (hP _ i ht hi).1) (hPR _ ht) _
      (digDr_w ws t0 (t0 + u) h'),
    levDC_gen (kap := kap) hM h2 hd (by omega) hms (t0 + u) h' (fun i hi => (hP _ i ht hi).2) (hPC _ ht) _
      (digDc_w ws t0 (t0 + u) h')] at hb
  exact keyChk_spec (by omega) (by omega) hnet (fun j _ => rowD_lt hM fun i hi => (hP _ i ht hi).1)
    (fun j _ => colD_lt hM fun i hi => (hP _ i ht hi).2) hb

/-- **Doublings as the last level**, from checks of the classes. -/
theorem colorable_of_liftD {M T : ℕ} (hT : 0 < T) (hM : M = 4 * T) {Pr Pc : ℕ → ℕ → ℕ}
    (hP : Orb M T Pr Pc) {kap : ℕ → ℕ → ℕ → ℕ}
    (hk : ∀ t h h' h₂ h₂', t < T → h < 2 → h' < 2 → h₂ < 2 → h₂' < 2 →
      kap t h h' < 4 ∧ (kap t h h' = kap t h₂ h₂' → h = h₂ ∧ h' = h₂'))
    (c nb : ℕ) (hcover : T ≤ nb * c)
    (hb : ∀ k, k < nb → ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u h, u < min c (T - k * c) → h < 2 →
      AllApart (2 * M) (fun j => rowD M Pr kap dr (k * c + u) h (j / M) (j % M))
        (fun j => colD M Pc kap dc (k * c + u) h (j / M) (j % M))) :
    (queenGraph (2 * M)).Colorable (2 * M) := by
  have hM0 : 0 < M := by omega
  choose! DR DC hD using hb
  have hP' := orbD hM0 (by omega) hP hk (fun t h h' i => DR (t / c) t h h' i)
    (fun t h h' i => DC (t / c) t h h' i)
  refine colorable_of_orbits (by omega) hP' fun t' => ?_
  intro j j' ht' hj hj' hne
  have ht : t' / 2 < T := by omega
  obtain ⟨k1, k2, k3⟩ := block_of hcover ht
  have h := hD _ k1 (t' / 2 % c) (t' % 2) k2 (by omega)
  rw [k3] at h
  exact h j j' hj hj' hne

/-! ### First levels as the last level -/

/-- The check of class `t` of a first level as the last level. -/
def l1chk (ones : ℕ) (net : List (ℕ × ℕ)) (m W R0 OFF : ℕ) (ms : List (ℕ × ℕ)) (Sv : List ℕ) :
    Bool :=
  keyChk (Nat.mul 4 m) ones net (lev1R ones m W R0 ms) (lev1C ones m W OFF ms Sv)

theorem row1_lt {m : ℕ} (hm : 0 < m) {dr : ℕ → ℕ → ℕ → Bool} {t j : ℕ} (hj : j < 4 * m) :
    row1 m dr t (j / m) (j % m) < 4 * m := by
  rw [row1_eq]
  refine rf_lt _ ?_
  have := slot_lt hm hj
  have := Nat.mod_lt j hm
  omega

theorem col1_lt {m : ℕ} (hm : 0 < m) {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ}
    {dc : ℕ → ℕ → ℕ → Bool} {t j : ℕ} (hg : ∀ s i, s < 4 → i < m → g s (L t s) i < m)
    (hj : j < 4 * m) : col1 m g L dc t (j / m) (j % m) < 4 * m := by
  rw [col1_eq]
  refine rf_lt _ ?_
  have := slot_lt hm hj
  have := hg (j / m) (j % m) this (Nat.mod_lt j hm)
  omega

theorem l1blk_spec {N0 m d : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ 2 ^ d) (hd : 2 ^ d ≤ N0)
    (h15 : 8 * m ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) (ws : List ℕ)
    {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ}
    (hg : ∀ t s i, t < m → s < 4 → i < m → g s (L t s) i < m) {SV : ℕ → List ℕ}
    (hSl : ∀ t, t < m → (SV t).length = 4)
    (hSv : ∀ t s, t < m → s < 4 → (SV t).getD s 0 = pkw 16 (g s (L t s)) m) {R0 OFF : ℕ}
    (hR : R0 = pkw 16 (fun j => 4 * (j % m) + 2 * (j / m / 2)) (4 * m))
    (hO : OFF = pkw 16 (fun j => 2 * (j / m % 2)) (4 * m)) {t0 c : ℕ} (hc : t0 + c ≤ m)
    (h : blk 1 (fun t _ => l1chk (pkw 16 (fun _ => 1) N0) net m (ws.getD (Nat.sub t t0) 0) R0 OFF ms
      (SV t)) t0 c = true) :
    ∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < c →
      AllApart (4 * m) (fun j => row1 m dr (t0 + u) (j / m) (j % m))
        (fun j => col1 m g L dc (t0 + u) (j / m) (j % m)) := by
  refine ⟨dig1r ws m t0, dig1c ws m t0, fun u hu => ?_⟩
  have ht : t0 + u < m := by omega
  have hb := blk_spec h u 0 hu (by decide)
  unfold l1chk at hb
  rw [show Nat.sub (t0 + u) t0 = t0 + u - t0 from rfl] at hb
  rw [lev1R_gen hm h4 hd (by omega) hms _ (t0 + u) (dig1r_w ws t0 (t0 + u)) hR,
    lev1C_gen (g := g) (L := L) hm h4 hd (by omega) hms _ (t0 + u) (dig1c_w ws t0 (t0 + u))
      (fun s i hs hi => hg _ s i ht hs hi) (hSl _ ht) (fun s hs => hSv _ s ht hs) hO] at hb
  exact keyChk_spec (by omega) (by omega) hnet (fun j hj => row1_lt hm hj)
    (fun j hj => col1_lt hm (fun s i hs hi => hg _ s i ht hs hi) hj) hb

/-- **First levels as the last level**, from checks of the classes. -/
theorem colorable_of_lift1 {m : ℕ} (hm : 0 < m) {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ}
    (hg_lt : ∀ s l i, s < 4 → l < m → i < m → g s l i < m)
    (hg_inj : ∀ s i l l', s < 4 → i < m → l < m → l' < m → g s l i = g s l' i → l = l')
    (hL_lt : ∀ t s, t < m → s < 4 → L t s < m)
    (hL_inj : ∀ s t t', s < 4 → t < m → t' < m → L t s = L t' s → t = t')
    (c nb : ℕ) (hcover : m ≤ nb * c)
    (hb : ∀ k, k < nb → ∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < min c (m - k * c) →
      AllApart (4 * m) (fun j => row1 m dr (k * c + u) (j / m) (j % m))
        (fun j => col1 m g L dc (k * c + u) (j / m) (j % m))) :
    (queenGraph (4 * m)).Colorable (4 * m) := by
  choose! DR DC hD using hb
  have hP' := orb1 hm hg_lt hg_inj hL_lt hL_inj (fun t s i => DR (t / c) t s i)
    (fun t s i => DC (t / c) t s i)
  refine colorable_of_orbits rfl hP' fun t => ?_
  intro j j' ht hj hj' hne
  obtain ⟨k1, k2, k3⟩ := block_of hcover ht
  have h := hD _ k1 (t % c) k2
  rw [k3] at h
  exact h j j' hj hj' hne

end QueensChromatic
