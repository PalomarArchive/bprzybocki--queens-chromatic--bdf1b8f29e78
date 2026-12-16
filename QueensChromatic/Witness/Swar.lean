module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

/-!
# Packed fields

`pkw w F n` packs the values `F i`, `i < n`, into fields of `w` bits. Sums, scalar multiples,
differences without borrows and bitwise operations of packed values act field by field.
-/

@[expose] public section

namespace QueensChromatic

theorem ite_t {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- The values `F i`, `i < n`, in fields of `w` bits. -/
def pkw (w : ℕ) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pkw w F n + 2 ^ (w * n) * F n

/-- Field `i` of `x`, of `w` bits. -/
def fw (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

/-- All values below `2 ^ w`. -/
def Bnd (w : ℕ) (F : ℕ → ℕ) (n : ℕ) : Prop := ∀ i, i < n → F i < 2 ^ w

theorem Bnd.mono {w n : ℕ} {F : ℕ → ℕ} (h : Bnd w F (n + 1)) : Bnd w F n :=
  fun i hi => h i (by omega)

@[simp] theorem pkw_zero (w : ℕ) (F : ℕ → ℕ) : pkw w F 0 = 0 := rfl

theorem pkw_succ (w : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    pkw w F (n + 1) = pkw w F n + 2 ^ (w * n) * F n := rfl

theorem pkw_one (w : ℕ) (F : ℕ → ℕ) : pkw w F 1 = F 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, pkw_succ]; simp

theorem pkw_lt {w n : ℕ} {F : ℕ → ℕ} (h : Bnd w F n) : pkw w F n < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pkw_succ, Nat.mul_succ, pow_add]
    have h1 := ih h.mono
    have h2 : F n + 1 ≤ 2 ^ w := h n (by omega)
    have : 2 ^ (w * n) * (F n + 1) ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ h2
    nlinarith

theorem pkw_congr {w n : ℕ} {F G : ℕ → ℕ} (h : ∀ i, i < n → F i = G i) :
    pkw w F n = pkw w G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pkw_succ, pkw_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem pkw_add (w : ℕ) (F G : ℕ → ℕ) (n : ℕ) :
    pkw w F n + pkw w G n = pkw w (fun i => F i + G i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pkw_succ, pkw_succ, pkw_succ, ← ih]; ring

theorem pkw_mul (w c : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    c * pkw w F n = pkw w (fun i => c * F i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pkw_succ, pkw_succ, ← ih]; ring

theorem pkw_sub {w n : ℕ} {F G : ℕ → ℕ} (h : ∀ i, i < n → G i ≤ F i) :
    pkw w F n - pkw w G n = pkw w (fun i => F i - G i) n := by
  have e : pkw w (fun i => F i - G i) n + pkw w G n = pkw w F n := by
    rw [pkw_add]
    exact pkw_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pkw_zero_tail {w n m : ℕ} {F : ℕ → ℕ} (hnm : n ≤ m) (h : ∀ i, n ≤ i → i < m → F i = 0) :
    pkw w F m = pkw w F n := by
  induction m with
  | zero => rw [Nat.le_zero.1 hnm]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with e | hlt
    · rw [e]
    · rw [pkw_succ, h m (by omega) (by omega), ih (by omega) (fun i h1 h2 => h i h1 (by omega))]
      simp

theorem pkw_append (w : ℕ) (F : ℕ → ℕ) (n m : ℕ) :
    pkw w F (n + m) = pkw w F n + 2 ^ (w * n) * pkw w (fun i => F (n + i)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pkw_succ, ih, pkw_succ, Nat.mul_add, Nat.mul_add, pow_add]
    ring

/-! ### Splitting at a power of two -/

theorem split_mod {k a A : ℕ} (ha : a < 2 ^ k) : (a + 2 ^ k * A) % 2 ^ k = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem split_div {k a A : ℕ} (ha : a < 2 ^ k) : (a + 2 ^ k * A) / 2 ^ k = A := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem bitwise_split {f : Bool → Bool → Bool} (hf : f false false = false) {k a b A B : ℕ}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    Nat.bitwise f (a + 2 ^ k * A) (b + 2 ^ k * B) =
      Nat.bitwise f a b + 2 ^ k * Nat.bitwise f A B := by
  set z := Nat.bitwise f (a + 2 ^ k * A) (b + 2 ^ k * B)
  have h1 : z % 2 ^ k = Nat.bitwise f a b := by
    rw [Nat.bitwise_mod_two_pow (of_false_false := hf), split_mod ha, split_mod hb]
  have h2 : z / 2 ^ k = Nat.bitwise f A B := by
    rw [Nat.bitwise_div_two_pow hf, split_div ha, split_div hb]
  rw [← h1, ← h2, Nat.mod_add_div]

theorem pkw_bitwise {f : Bool → Bool → Bool} (hf : f false false = false) {w n : ℕ}
    {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n) :
    Nat.bitwise f (pkw w F n) (pkw w G n) = pkw w (fun i => Nat.bitwise f (F i) (G i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pkw_succ, pkw_succ, pkw_succ, bitwise_split hf (pkw_lt hF.mono) (pkw_lt hG.mono),
      ih hF.mono hG.mono]

theorem land_eq_bitwise (a b : ℕ) : a &&& b = Nat.bitwise and a b :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_and, Nat.testBit_bitwise rfl]

theorem lor_eq_bitwise (a b : ℕ) : a ||| b = Nat.bitwise or a b :=
  Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_or, Nat.testBit_bitwise rfl]

theorem xor_eq_bitwise (a b : ℕ) : a ^^^ b = Nat.bitwise bne a b :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, Nat.testBit_bitwise rfl]

theorem pkw_land {w n : ℕ} {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n) :
    pkw w F n &&& pkw w G n = pkw w (fun i => F i &&& G i) n := by
  simp only [land_eq_bitwise]; exact pkw_bitwise rfl hF hG

theorem pkw_lor {w n : ℕ} {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n) :
    pkw w F n ||| pkw w G n = pkw w (fun i => F i ||| G i) n := by
  simp only [lor_eq_bitwise]; exact pkw_bitwise rfl hF hG

theorem pkw_xor {w n : ℕ} {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n) :
    pkw w F n ^^^ pkw w G n = pkw w (fun i => F i ^^^ G i) n := by
  simp only [xor_eq_bitwise]; exact pkw_bitwise rfl hF hG

/-! ### Fields -/

theorem pkw_mod {w n k : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) (hk : k ≤ n) :
    pkw w F n % 2 ^ (w * k) = pkw w F k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pkw_append, split_mod (pkw_lt fun i hi => hF i (by omega))]

theorem pkw_div {w n k : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) (hk : k ≤ n) :
    pkw w F n / 2 ^ (w * k) = pkw w (fun i => F (k + i)) (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pkw_append, split_div (pkw_lt fun i hi => hF i (by omega)), Nat.add_sub_cancel_left]

theorem fw_pkw {w n i : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) (hi : i < n) : fw w (pkw w F n) i = F i := by
  unfold fw
  rw [pkw_div hF hi.le]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi
  have e : n - i = 1 + m := by omega
  have h1 : pkw w (fun j => F (i + j)) 1 = F i := by simp [pkw_succ]
  rw [e, pkw_append, Nat.mul_one, h1, split_mod (hF i hi)]

/-- **Decomposition** into fields. -/
theorem mod_eq_pkw (w x n : ℕ) : x % 2 ^ (w * n) = pkw w (fw w x) n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [pkw_succ, ← ih, Nat.mul_succ, pow_add, Nat.mod_mul, fw, Nat.mul_comm (2 ^ (w * n))]

theorem pkw_inj {w n : ℕ} {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n)
    (h : pkw w F n = pkw w G n) : ∀ i, i < n → F i = G i := fun i hi => by
  rw [← fw_pkw hF hi, ← fw_pkw hG hi, h]

theorem fw_lt (w x i : ℕ) : fw w x i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem bnd_fw (w x n : ℕ) : Bnd w (fw w x) n := fun i _ => fw_lt w x i

/-- A number below `2 ^ (w n)` is the packing of its fields. -/
theorem eq_pkw {w x n : ℕ} (h : x < 2 ^ (w * n)) : x = pkw w (fw w x) n := by
  rw [← mod_eq_pkw, Nat.mod_eq_of_lt h]

/-! ### Fields of arbitrary numbers -/

theorem fw_bitwise {f : Bool → Bool → Bool} (hf : f false false = false) (w x y i : ℕ) :
    fw w (Nat.bitwise f x y) i = Nat.bitwise f (fw w x i) (fw w y i) := by
  unfold fw
  rw [Nat.bitwise_div_two_pow hf, Nat.bitwise_mod_two_pow (of_false_false := hf)]

theorem fw_land (w x y i : ℕ) : fw w (x &&& y) i = fw w x i &&& fw w y i := by
  simp only [land_eq_bitwise]; exact fw_bitwise rfl w x y i

theorem fw_shiftRight (w x e i : ℕ) : fw w (x >>> (w * e)) i = fw w x (e + i) := by
  unfold fw
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

/-- A packed mask selects fields of any number. -/
theorem land_pkw {w n : ℕ} {M : ℕ → ℕ} (z : ℕ) (hM : Bnd w M n) :
    z &&& pkw w M n = pkw w (fun i => fw w z i &&& M i) n := by
  have e1 : z = z % 2 ^ (w * n) + 2 ^ (w * n) * (z / 2 ^ (w * n)) := (Nat.mod_add_div _ _).symm
  have e2 : pkw w M n = pkw w M n + 2 ^ (w * n) * 0 := by simp
  have h := bitwise_split (f := and) rfl (Nat.mod_lt z (Nat.two_pow_pos (w * n))) (pkw_lt hM)
    (A := z / 2 ^ (w * n)) (B := 0)
  rw [← e1, ← e2] at h
  rw [land_eq_bitwise, h]
  simp only [Nat.bitwise_zero_right]
  rw [mod_eq_pkw, ← land_eq_bitwise]
  exact pkw_land (bnd_fw w z n) hM

/-! ### Shifts and joins -/

theorem pkw_const_zero (w n : ℕ) : pkw w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pkw_succ, ih]; simp

theorem pkw_shiftRight {w n e : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) (he : e ≤ n) :
    pkw w F n >>> (w * e) = pkw w (fun i => F (e + i)) (n - e) := by
  rw [Nat.shiftRight_eq_div_pow, pkw_div hF he]

theorem pkw_shiftLeft (w e n : ℕ) (F : ℕ → ℕ) :
    pkw w F n <<< (w * e) = pkw w (fun i => if i < e then 0 else F (i - e)) (e + n) := by
  rw [pkw_append, Nat.shiftLeft_eq]
  have h0 : pkw w (fun i => if i < e then 0 else F (i - e)) e = 0 := by
    rw [pkw_congr (G := fun _ => 0) (fun i hi => ite_eq_left_iff.2 (fun h => absurd hi h)), pkw_const_zero]
  rw [h0, Nat.zero_add, Nat.mul_comm]
  congr 1
  exact pkw_congr fun i _ => by simp

/-- Two packed vectors side by side. -/
theorem pkw_join {w n m : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) :
    pkw w F n ||| pkw w (fun i => F (n + i)) m <<< (w * n) = pkw w F (n + m) := by
  rw [pkw_append, Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (pkw_lt hF), Nat.add_comm]

/-- Constant fields, from one multiplication. -/
theorem pkw_const_mul (w c n : ℕ) :
    pkw w (fun _ => c) n * (2 ^ w - 1) + c = c * 2 ^ (w * n) := by
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pkw_succ, Nat.mul_succ, pow_add]
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ w = q + 1 := ⟨2 ^ w - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem eq_pkw_const {w c n m : ℕ} (hw : 0 < w) (h : m * (2 ^ w - 1) + c = c * 2 ^ (w * n)) :
    m = pkw w (fun _ => c) n := by
  have e := pkw_const_mul w c n
  have hp : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  exact Nat.eq_of_mul_eq_mul_right hp (by omega)

/-! ### Selection and reflection, field by field -/

theorem bnd_land_right {w n : ℕ} {G : ℕ → ℕ} (F : ℕ → ℕ) (h : Bnd w G n) :
    Bnd w (fun i => F i &&& G i) n := fun i hi => lt_of_le_of_lt Nat.and_le_right (h i hi)

theorem bnd_xor {w n : ℕ} {F G : ℕ → ℕ} (hF : Bnd w F n) (hG : Bnd w G n) :
    Bnd w (fun i => F i ^^^ G i) n := fun i hi => Nat.xor_lt_two_pow (hF i hi) (hG i hi)

theorem bnd_of_le {w n : ℕ} {F : ℕ → ℕ} {b : ℕ} (hb : b ≤ 2 ^ w) (h : ∀ i, i < n → F i < b) :
    Bnd w F n := fun i hi => lt_of_lt_of_le (h i hi) hb

/-- Field `i` from `y` when `D i = 1`, else from `x`. -/
def psel (d x y : ℕ) : ℕ := Nat.xor x (Nat.land (Nat.xor x y) (Nat.mul d 65535))

theorem sel_field {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (b : ℕ) (hb : b < 2) :
    x ^^^ ((x ^^^ y) &&& 65535 * b) = if b = 1 then y else x := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · simp only [Nat.mul_one, ite_true]
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow hx hy), ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor]

theorem psel_eq {n : ℕ} {D X Y : ℕ → ℕ} (hD : ∀ i, i < n → D i < 2) (hX : Bnd 16 X n)
    (hY : Bnd 16 Y n) :
    psel (pkw 16 D n) (pkw 16 X n) (pkw 16 Y n) =
      pkw 16 (fun i => if D i = 1 then Y i else X i) n := by
  have hD' : Bnd 16 (fun i => 65535 * D i) n := fun i hi => by
    have := hD i hi; show 65535 * D i < 2 ^ 16; omega
  have e : Nat.mul (pkw 16 D n) 65535 = pkw 16 (fun i => 65535 * D i) n := by
    rw [← pkw_mul, Nat.mul_comm]; rfl
  unfold psel
  rw [e]
  change pkw 16 X n ^^^ ((pkw 16 X n ^^^ pkw 16 Y n) &&& pkw 16 (fun i => 65535 * D i) n) = _
  rw [pkw_xor hX hY, pkw_land (bnd_xor hX hY) hD', pkw_xor hX (bnd_land_right _ hD')]
  exact pkw_congr fun i hi => sel_field (hX i hi) (hY i hi) _ (hD i hi)

/-- Reflect the fields `x ↦ N - 1 - x` where `D i = 1`; `E` holds `N - 1` in every field. -/
def pref (d E x : ℕ) : ℕ := psel d x (Nat.sub E x)

theorem pref_eq {n N : ℕ} {D X : ℕ → ℕ} (hN : N ≤ 2 ^ 16) (hD : ∀ i, i < n → D i < 2)
    (hX : ∀ i, i < n → X i < N) :
    pref (pkw 16 D n) (pkw 16 (fun _ => N - 1) n) (pkw 16 X n) =
      pkw 16 (fun i => if D i = 1 then N - 1 - X i else X i) n := by
  unfold pref
  rw [show Nat.sub (pkw 16 (fun _ => N - 1) n) (pkw 16 X n) =
      pkw 16 (fun _ => N - 1) n - pkw 16 X n from rfl,
    pkw_sub (fun i hi => by have := hX i hi; omega)]
  exact psel_eq hD (bnd_of_le hN hX) (bnd_of_le hN fun i hi => by have := hX i hi; omega)

/-- Reflect all fields when `b`. -/
def prf (b : Bool) (E x : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) x (Nat.sub E x) b

theorem prf_eq {n N : ℕ} {X : ℕ → ℕ} (b : Bool) (hX : ∀ i, i < n → X i < N) :
    prf b (pkw 16 (fun _ => N - 1) n) (pkw 16 X n) =
      pkw 16 (fun i => if b then N - 1 - X i else X i) n := by
  cases b
  · rfl
  · show pkw 16 (fun _ => N - 1) n - pkw 16 X n = _
    rw [pkw_sub (fun i hi => by have := hX i hi; omega)]
    rfl

theorem fw_pkw_ge {w n i : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) (hi : n ≤ i) : fw w (pkw w F n) i = 0 := by
  unfold fw
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (pkw_lt hF) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left w hi)))]
  rfl

/-- Shift down by `e` fields, keeping `n` fields. -/
theorem pkw_shr {w n e : ℕ} {F : ℕ → ℕ} (hF : Bnd w F n) :
    pkw w F n >>> (w * e) = pkw w (fun i => if i + e < n then F (i + e) else 0) n := by
  by_cases he : e ≤ n
  · rw [pkw_shiftRight hF he, pkw_zero_tail (F := fun i => if i + e < n then F (i + e) else 0)
      (n := n - e) (m := n) (Nat.sub_le n e) (fun i h1 h2 => ite_f (by omega))]
    exact pkw_congr fun i hi => by rw [ite_t (by omega), Nat.add_comm]
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (pkw_lt hF)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))),
      pkw_congr (G := fun _ => 0) (fun i hi => ite_f (by omega)), pkw_const_zero]

/-- Shift up by `e` fields, keeping `n` fields, when the fields shifted out are zero. -/
theorem pkw_shl {w n e : ℕ} {F : ℕ → ℕ} (h0 : ∀ i, i < n → n ≤ i + e → F i = 0) :
    pkw w F n <<< (w * e) = pkw w (fun i => if e ≤ i then F (i - e) else 0) n := by
  rw [pkw_shiftLeft, pkw_zero_tail (n := n) (by omega) (fun i h1 h2 => by
    split_ifs with h
    · rfl
    · exact h0 _ (by omega) (by omega))]
  exact pkw_congr fun i hi => by split_ifs <;> first | rfl | omega

/-! ### Reorderings -/

/-- `Y` is `X` permuted on `[0, n)`. -/
def Reord (n : ℕ) (X Y : ℕ → ℕ) : Prop := ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, Y i = X (p i)

theorem Reord.refl (n : ℕ) (X : ℕ → ℕ) : Reord n X X := ⟨1, fun _ => rfl⟩

theorem Reord.trans {n : ℕ} {X Y Z : ℕ → ℕ} (h1 : Reord n X Y) (h2 : Reord n Y Z) :
    Reord n X Z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨q.trans p, fun i => (hq i).trans (hp (q i))⟩

theorem Reord.inj {n : ℕ} {X Y : ℕ → ℕ} (h : Reord n X Y)
    (hY : ∀ i j, i < n → j < n → Y i = Y j → i = j) :
    ∀ i j, i < n → j < n → X i = X j → i = j := by
  obtain ⟨p, hp⟩ := h
  intro i j hi hj e
  have k := hY (p.symm ⟨i, hi⟩) (p.symm ⟨j, hj⟩) (p.symm ⟨i, hi⟩).2 (p.symm ⟨j, hj⟩).2 (by
    rw [hp, hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact e)
  have := p.symm.injective (Fin.ext k)
  exact congrArg Fin.val this

/-- Strictly increasing fields are distinct. -/
theorem inj_of_incr {n : ℕ} {Y : ℕ → ℕ} (h : ∀ i, i + 1 < n → Y i < Y (i + 1)) :
    ∀ i j, i < n → j < n → Y i = Y j → i = j := by
  have mono : ∀ i k, i + k + 1 < n → Y i < Y (i + k + 1) := by
    intro i k
    induction k with
    | zero => exact fun hk => h i hk
    | succ k ih => exact fun hk => lt_trans (ih (by omega)) (h _ hk)
  intro i j hi hj e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := mono i (j - i - 1) (by omega)
    rw [show i + (j - i - 1) + 1 = j by omega] at this; omega
  · have := mono j (i - j - 1) (by omega)
    rw [show j + (i - j - 1) + 1 = i by omega] at this; omega

/-! ### Sorting stages -/

/-- Pairs `(i, i + e)` of fields of `n`, at the fields `i` with `P i = 65535`. -/
structure Pairs (P : ℕ → ℕ) (e n : ℕ) : Prop where
  val : ∀ i, i < n → P i = 0 ∨ P i = 65535
  fit : ∀ i, i < n → P i = 65535 → i + e < n ∧ P (i + e) = 0

/-- The fields after swapping the pairs `(i, i + e)` with `P i = 65535` and `c i`. -/
def swp (X P : ℕ → ℕ) (e : ℕ) (c : ℕ → Bool) (i : ℕ) : ℕ :=
  if P i = 65535 ∧ c i = true then X (i + e)
  else if e ≤ i ∧ P (i - e) = 65535 ∧ c (i - e) = true then X (i - e) else X i

theorem reord_swp {n e : ℕ} {P : ℕ → ℕ} (hP : Pairs P e n) (X : ℕ → ℕ) (c : ℕ → Bool) :
    Reord n X (swp X P e c) := by
  let q : ℕ → ℕ := fun i => if P i = 65535 ∧ c i = true then i + e
    else if e ≤ i ∧ P (i - e) = 65535 ∧ c (i - e) = true then i - e else i
  have hq : ∀ i, i < n → q i < n ∧ q (q i) = i := by
    intro i hi
    by_cases h1 : P i = 65535 ∧ c i = true
    · obtain ⟨f1, f2⟩ := hP.fit i hi h1.1
      have a : q i = i + e := ite_t h1
      have b : q (i + e) = i := by
        simp only [q]
        rw [ite_f (by rw [f2]; omega), ite_t ⟨by omega, by rw [Nat.add_sub_cancel]; exact h1.1,
          by rw [Nat.add_sub_cancel]; exact h1.2⟩, Nat.add_sub_cancel]
      exact ⟨by rw [a]; exact f1, by rw [a, b]⟩
    · by_cases h2 : e ≤ i ∧ P (i - e) = 65535 ∧ c (i - e) = true
      · have a : q i = i - e := by simp only [q]; rw [ite_f h1, ite_t h2]
        have b : q (i - e) = i := by
          simp only [q]; rw [ite_t ⟨h2.2.1, h2.2.2⟩]; omega
        exact ⟨by rw [a]; omega, by rw [a, b]⟩
      · have a : q i = i := by simp only [q]; rw [ite_f h1, ite_f h2]
        exact ⟨by rw [a]; exact hi, by rw [a, a]⟩
  let f : Fin n → Fin n := fun i => ⟨q i, (hq i i.2).1⟩
  have hf : Function.Involutive f := fun i => Fin.ext (hq i i.2).2
  refine ⟨hf.toPerm f, fun i => ?_⟩
  show swp X P e c i = X (q i)
  simp only [swp, q]
  split_ifs <;> rfl

theorem and_65535 {x : ℕ} (h : x < 2 ^ 16) : x &&& 65535 = x :=
  Nat.and_two_pow_sub_one_of_lt_two_pow h

/-- Compare and exchange the fields `i` and `i + e` selected by `p`, `d = 16 e`; `g` holds
`2 ^ 15` in every field. -/
def sstep (g x p d : ℕ) : ℕ :=
  let lo := Nat.land x p
  let hi := Nat.land (Nat.shiftRight x d) p
  let t := Nat.mul (Nat.shiftRight (Nat.land (Nat.sub (Nat.lor lo g) hi) g) 15) 65535
  let dl := Nat.land (Nat.xor lo hi) t
  Nat.xor (Nat.xor x dl) (Nat.shiftLeft dl d)

theorem sstep_eq {n e : ℕ} {X P : ℕ → ℕ} (hX : ∀ i, i < n → X i < 2 ^ 15) (hP : Pairs P e n) :
    ∃ c : ℕ → Bool, sstep (pkw 16 (fun _ => 2 ^ 15) n) (pkw 16 X n) (pkw 16 P n) (16 * e) =
      pkw 16 (swp X P e c) n := by
  have bX : Bnd 16 X n := bnd_of_le (by decide) hX
  have bP : Bnd 16 P n := fun i hi => by rcases hP.val i hi with h | h <;> rw [h] <;> decide
  have bG : Bnd 16 (fun _ => 2 ^ 15) n := fun _ _ => by norm_num
  let XS : ℕ → ℕ := fun i => if i + e < n then X (i + e) else 0
  have hXS : ∀ i, i < n → XS i < 2 ^ 15 := fun i hi => by
    simp only [XS]; split_ifs with h
    · exact hX _ h
    · decide
  let lo : ℕ → ℕ := fun i => X i &&& P i
  let hi : ℕ → ℕ := fun i => XS i &&& P i
  have hlo : ∀ i, i < n → lo i < 2 ^ 15 := fun i h => lt_of_le_of_lt Nat.and_le_left (hX i h)
  have hhi : ∀ i, i < n → hi i < 2 ^ 15 := fun i h => lt_of_le_of_lt Nat.and_le_left (hXS i h)
  let u : ℕ → ℕ := fun i => lo i + 2 ^ 15 - hi i
  have hu : Bnd 16 u n := fun i h => by have := hlo i h; have := hhi i h; simp only [u]; omega
  let tb : ℕ → Bool := fun i => (u i).testBit 15
  let T : ℕ → ℕ := fun i => 65535 * (tb i).toNat
  have bT : Bnd 16 T n := fun i _ => by simp only [T]; cases tb i <;> decide
  let dl : ℕ → ℕ := fun i => (lo i ^^^ hi i) &&& T i
  have bdl : Bnd 16 dl n := bnd_land_right _ bT
  have dl0 : ∀ i, i < n → n ≤ i + e → dl i = 0 := fun i h1 h2 => by
    have : P i = 0 := by
      rcases hP.val i h1 with h | h
      · exact h
      · exact absurd (hP.fit i h1 h).1 (by omega)
    simp [dl, lo, hi, this]
  -- The stage, one value at a time.
  have e1 : Nat.land (pkw 16 X n) (pkw 16 P n) = pkw 16 lo n := pkw_land bX bP
  have e2 : Nat.land (Nat.shiftRight (pkw 16 X n) (16 * e)) (pkw 16 P n) = pkw 16 hi n := by
    change pkw 16 X n >>> (16 * e) &&& pkw 16 P n = _
    rw [pkw_shr bX]
    exact pkw_land (fun i h => lt_of_lt_of_le (hXS i h) (by decide)) bP
  have e3 : Nat.lor (pkw 16 lo n) (pkw 16 (fun _ => 2 ^ 15) n) = pkw 16 (fun i => lo i + 2 ^ 15) n := by
    change pkw 16 lo n ||| _ = _
    rw [pkw_lor (bnd_of_le (by decide) hlo) bG]
    exact pkw_congr fun i h => Nat.or_two_pow_eq_add_of_lt (hlo i h)
  have e4 : Nat.sub (pkw 16 (fun i => lo i + 2 ^ 15) n) (pkw 16 hi n) = pkw 16 u n :=
    pkw_sub fun i h => by have := hhi i h; omega
  have e5 : Nat.land (pkw 16 u n) (pkw 16 (fun _ => 2 ^ 15) n) =
      2 ^ 15 * pkw 16 (fun i => (tb i).toNat) n := by
    change pkw 16 u n &&& _ = _
    rw [pkw_land hu bG, pkw_mul]
    exact pkw_congr fun i _ => by rw [Nat.and_comm, Nat.two_pow_and]
  have e6 : Nat.mul (Nat.shiftRight (2 ^ 15 * pkw 16 (fun i => (tb i).toNat) n) 15) 65535 =
      pkw 16 T n := by
    change (2 ^ 15 * pkw 16 (fun i => (tb i).toNat) n) >>> 15 * 65535 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 15), Nat.mul_comm,
      pkw_mul]
  have e7 : Nat.land (Nat.xor (pkw 16 lo n) (pkw 16 hi n)) (pkw 16 T n) = pkw 16 dl n := by
    change (pkw 16 lo n ^^^ pkw 16 hi n) &&& _ = _
    have b1 : Bnd 16 lo n := bnd_of_le (by decide) hlo
    have b2 : Bnd 16 hi n := bnd_of_le (by decide) hhi
    rw [pkw_xor b1 b2, pkw_land (bnd_xor b1 b2) bT]
  have e8 : Nat.xor (Nat.xor (pkw 16 X n) (pkw 16 dl n)) (Nat.shiftLeft (pkw 16 dl n) (16 * e)) =
      pkw 16 (fun i => (X i ^^^ dl i) ^^^ if e ≤ i then dl (i - e) else 0) n := by
    change (pkw 16 X n ^^^ pkw 16 dl n) ^^^ pkw 16 dl n <<< (16 * e) = _
    rw [pkw_shl dl0, pkw_xor bX bdl]
    refine pkw_xor (bnd_xor bX bdl) fun i h => ?_
    split_ifs
    · exact bdl _ (by omega)
    · decide
  refine ⟨tb, ?_⟩
  unfold sstep
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  -- Each field.
  have hdl : ∀ i, i < n → dl i = if P i = 65535 ∧ tb i = true then X i ^^^ X (i + e) else 0 := by
    intro i h
    rcases hP.val i h with hp | hp
    · simp [dl, lo, hi, hp]
    · have hfit := (hP.fit i h hp).1
      have hx : XS i = X (i + e) := ite_t hfit
      simp only [dl, lo, hi, T, hp, hx, and_65535 (bX i h), and_65535 (bX _ hfit), true_and]
      cases tb i
      · simp
      · simp only [Bool.toNat_true, Nat.mul_one, ite_true]
        exact and_65535 (Nat.xor_lt_two_pow (bX i h) (bX _ hfit))
  refine pkw_congr fun i h => ?_
  rw [hdl i h]
  simp only [swp]
  by_cases h1 : P i = 65535 ∧ tb i = true
  · have hz : (if e ≤ i then dl (i - e) else 0) = 0 := by
      split_ifs with he
      · rw [hdl (i - e) (by omega)]
        rw [ite_f]
        intro ⟨hp', _⟩
        have := (hP.fit (i - e) (by omega) hp').2
        rw [Nat.sub_add_cancel he, h1.1] at this
        exact absurd this (by decide)
      · rfl
    rw [hz, ite_t h1, ite_t h1, Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [ite_f h1, ite_f h1, Nat.xor_zero]
    by_cases h2 : e ≤ i ∧ P (i - e) = 65535 ∧ tb (i - e) = true
    · rw [ite_t h2, ite_t h2.1, hdl (i - e) (by omega), ite_t h2.2, Nat.sub_add_cancel h2.1,
        Nat.xor_comm (X (i - e)) (X i), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [ite_f h2]
      split_ifs with he
      · rw [hdl (i - e) (by omega), ite_f (fun h3 => h2 ⟨he, h3⟩), Nat.xor_zero]
      · rw [Nat.xor_zero]

/-! ### Networks -/

/-- All ones below field `n - e`. -/
def trim (n e : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 (Nat.sub n e))) 1

/-- The fields of a mask are `0` or `65535`, and the field `e` above a full field is `0`. -/
def MaskOK (pg e : ℕ) : Prop :=
  ∀ i, (fw 16 pg i = 0 ∨ fw 16 pg i = 65535) ∧ (fw 16 pg i = 65535 → fw 16 pg (i + e) = 0)

theorem trim_eq (pg n e : ℕ) :
    Nat.land pg (trim n e) = pkw 16 (fun i => if i + e < n then fw 16 pg i else 0) n := by
  have h : trim n e = 2 ^ (16 * (n - e)) - 1 := by
    show (1 <<< (16 * (n - e))) - 1 = _
    rw [Nat.one_shiftLeft]
  change pg &&& trim n e = _
  rw [h, Nat.and_two_pow_sub_one_eq_mod, mod_eq_pkw,
    pkw_zero_tail (F := fun i => if i + e < n then fw 16 pg i else 0) (n := n - e) (m := n)
      (Nat.sub_le n e) (fun i h1 h2 => ite_f (by omega))]
  exact pkw_congr fun i hi => (ite_t (by omega)).symm

theorem pairs_trim {pg e : ℕ} (h : MaskOK pg e) (n : ℕ) :
    Pairs (fun i => if i + e < n then fw 16 pg i else 0) e n := by
  refine ⟨fun i _ => ?_, fun i _ hp => ?_⟩
  · split_ifs
    · exact (h i).1
    · exact Or.inl rfl
  · by_cases hi : i + e < n
    · rw [ite_t hi] at hp
      refine ⟨hi, ?_⟩
      split_ifs
      · exact (h i).2 hp
      · rfl
    · rw [ite_f hi] at hp; exact absurd hp (by decide)

/-- Run the stages `(pg, e)`, each trimmed to the fields `i` with `i + e < n`. -/
def snet (n g : ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun s _ ih x => ih (sstep g x (Nat.land s.1 (trim n s.2)) (Nat.mul 16 s.2))) st

theorem snet_eq {n : ℕ} (st : List (ℕ × ℕ)) (hst : ∀ s, s ∈ st → MaskOK s.1 s.2) {X : ℕ → ℕ}
    (hX : ∀ i, i < n → X i < 2 ^ 15) :
    ∃ Y : ℕ → ℕ, snet n (pkw 16 (fun _ => 2 ^ 15) n) st (pkw 16 X n) = pkw 16 Y n ∧
      Reord n X Y ∧ ∀ i, i < n → Y i < 2 ^ 15 := by
  induction st generalizing X with
  | nil => exact ⟨X, rfl, Reord.refl n X, hX⟩
  | cons s st ih =>
    have hP := pairs_trim (hst s (List.mem_cons_self ..)) n
    obtain ⟨c, hc⟩ := sstep_eq hX hP
    have hY : ∀ i, i < n → swp X _ s.2 c i < 2 ^ 15 := fun i hi => by
      have hr := reord_swp hP X c
      obtain ⟨p, hp⟩ := hr
      rw [show swp X _ s.2 c i = swp X _ s.2 c (⟨i, hi⟩ : Fin n) from rfl, hp]
      exact hX _ (p _).2
    obtain ⟨Y, h1, h2, h3⟩ := ih (fun s' hs' => hst s' (List.mem_cons_of_mem _ hs')) hY
    refine ⟨Y, ?_, (reord_swp hP X c).trans h2, h3⟩
    show snet n _ st (sstep _ (pkw 16 X n) (Nat.land s.1 (trim n s.2)) (Nat.mul 16 s.2)) = _
    rw [trim_eq, show Nat.mul 16 s.2 = 16 * s.2 from rfl, hc, h1]

/-- The fields `i < n - 1` increase strictly; `o` and `g` hold `1` and `2 ^ 15` in those
fields. -/
def sinc (n x o g : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.lor (Nat.shiftRight x 16) g)
    (Nat.add (Nat.land x (trim n 1)) o)) g) g

theorem sinc_spec {n : ℕ} {Y : ℕ → ℕ} (hY : ∀ i, i < n → Y i < 2 ^ 15)
    (h : sinc n (pkw 16 Y n) (pkw 16 (fun _ => 1) (n - 1)) (pkw 16 (fun _ => 2 ^ 15) (n - 1)) =
      true) : ∀ i, i + 1 < n → Y i < Y (i + 1) := by
  have bY : Bnd 16 Y n := bnd_of_le (by decide) hY
  have bG : Bnd 16 (fun _ => 2 ^ 15) (n - 1) := fun _ _ => by norm_num
  have e1 : Nat.shiftRight (pkw 16 Y n) 16 = pkw 16 (fun i => if i + 1 < n then Y (i + 1) else 0) n := by
    have := pkw_shr (e := 1) bY
    rw [Nat.mul_one] at this
    exact this
  have e1' : pkw 16 (fun i => if i + 1 < n then Y (i + 1) else 0) n =
      pkw 16 (fun i => Y (i + 1)) (n - 1) := by
    rw [pkw_zero_tail (F := fun i => if i + 1 < n then Y (i + 1) else 0) (n := n - 1) (m := n)
      (Nat.sub_le n 1) (fun i h1 h2 => ite_f (by omega))]
    exact pkw_congr fun i hi => ite_t (by omega)
  have hY1 : ∀ i, i < n - 1 → Y (i + 1) < 2 ^ 15 := fun i hi => hY _ (by omega)
  have e2 : Nat.lor (pkw 16 (fun i => Y (i + 1)) (n - 1)) (pkw 16 (fun _ => 2 ^ 15) (n - 1)) =
      pkw 16 (fun i => Y (i + 1) + 2 ^ 15) (n - 1) := by
    change pkw 16 (fun i => Y (i + 1)) (n - 1) ||| pkw 16 (fun _ => 2 ^ 15) (n - 1) = _
    rw [pkw_lor (bnd_of_le (by decide) hY1) bG]
    exact pkw_congr fun i hi => Nat.or_two_pow_eq_add_of_lt (hY1 i hi)
  have e3 : Nat.add (Nat.land (pkw 16 Y n) (trim n 1)) (pkw 16 (fun _ => 1) (n - 1)) =
      pkw 16 (fun i => Y i + 1) (n - 1) := by
    rw [trim_eq]
    change pkw 16 _ n + _ = _
    rw [pkw_zero_tail (n := n - 1) (m := n) (Nat.sub_le n 1) (fun i h1 h2 => ite_f (by omega)),
      pkw_add]
    exact pkw_congr fun i hi => by rw [ite_t (by omega), fw_pkw bY (by omega)]
  have e4 : Nat.sub (pkw 16 (fun i => Y (i + 1) + 2 ^ 15) (n - 1)) (pkw 16 (fun i => Y i + 1) (n - 1)) =
      pkw 16 (fun i => Y (i + 1) + 2 ^ 15 - (Y i + 1)) (n - 1) :=
    pkw_sub fun i hi => by have := hY i (by omega); omega
  have bV : Bnd 16 (fun i => Y (i + 1) + 2 ^ 15 - (Y i + 1)) (n - 1) := fun i hi => by
    have := hY1 i hi; show Y (i + 1) + 2 ^ 15 - (Y i + 1) < 2 ^ 16; omega
  unfold sinc at h
  rw [e1, e1', e2, e3, e4] at h
  have h' := Nat.eq_of_beq_eq_true h
  change pkw 16 _ (n - 1) &&& _ = _ at h'
  rw [pkw_land bV bG] at h'
  intro i hi
  have := pkw_inj (bnd_land_right _ bG) bG h' i (by omega)
  have k : Y (i + 1) + 2 ^ 15 - (Y i + 1) &&& 2 ^ 15 ≤ Y (i + 1) + 2 ^ 15 - (Y i + 1) :=
    Nat.and_le_left
  rw [this] at k
  omega

/-! ### Checking masks -/

/-- The fields of `pg` are `0` or `65535`, and no full field has a full field `e` above it;
`ones` holds `1` in each field. -/
def maskChk (ones pg e : ℕ) : Bool :=
  Nat.beq pg (Nat.mul (Nat.land (Nat.shiftRight pg 15) ones) 65535) &&
    Nat.beq (Nat.land pg (Nat.shiftRight pg (Nat.mul 16 e))) 0

theorem maskChk_spec {N pg e : ℕ} (h : maskChk (pkw 16 (fun _ => 1) N) pg e = true) :
    MaskOK pg e := by
  unfold maskChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := Nat.eq_of_beq_eq_true h1
  have h2' := Nat.eq_of_beq_eq_true h2
  have b1 : Bnd 16 (fun _ => 1) N := fun _ _ => by norm_num
  change pg = (pg >>> 15 &&& pkw 16 (fun _ => 1) N) * 65535 at h1'
  rw [land_pkw _ b1, Nat.mul_comm, pkw_mul] at h1'
  have bF : Bnd 16 (fun i => 65535 * (fw 16 (pg >>> 15) i &&& 1)) N := fun i _ => by
    have : fw 16 (pg >>> 15) i &&& 1 ≤ 1 := Nat.and_le_right
    show 65535 * (fw 16 (pg >>> 15) i &&& 1) < 2 ^ 16; omega
  have hv : ∀ i, fw 16 pg i = 0 ∨ fw 16 pg i = 65535 := fun i => by
    rw [h1']
    by_cases hi : i < N
    · rw [fw_pkw bF hi]
      have : fw 16 (pg >>> 15) i &&& 1 ≤ 1 := Nat.and_le_right
      rcases (by omega : fw 16 (pg >>> 15) i &&& 1 = 0 ∨ fw 16 (pg >>> 15) i &&& 1 = 1) with
        e | e <;> rw [e] <;> simp
    · exact Or.inl (fw_pkw_ge bF (by omega))
  refine fun i => ⟨hv i, fun hi => ?_⟩
  have := congrArg (fun z => fw 16 z i) h2'
  change fw 16 (pg &&& pg >>> (16 * e)) i = fw 16 0 i at this
  rw [fw_land, fw_shiftRight, hi, Nat.and_comm, and_65535 (fw_lt 16 pg _), Nat.add_comm] at this
  rw [this]; simp [fw]

theorem ones_eq {N o : ℕ} (h : Nat.beq (Nat.add (Nat.mul o 65535) 1) (Nat.shiftLeft 1 (Nat.mul 16 N)) = true) :
    o = pkw 16 (fun _ => 1) N := by
  have h' := Nat.eq_of_beq_eq_true h
  change o * 65535 + 1 = 1 <<< (16 * N) at h'
  rw [Nat.one_shiftLeft] at h'
  exact eq_pkw_const (by decide) (by rw [Nat.one_mul]; exact h')

/-! ### Distinct fields -/

/-- Sort the `n` fields of `x` with the stages `st` and check that they increase. The globals
`ones` and `g` hold `1` and `2 ^ 15` in at least `n` fields. -/
def sortOK (n ones : ℕ) (st : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  let g := Nat.shiftLeft (Nat.land ones (trim n 0)) 15
  let o' := Nat.land ones (trim n 1)
  sinc n (snet n g st x) o' (Nat.shiftLeft o' 15)

theorem ones_trim {N n : ℕ} (hn : n ≤ N) (e : ℕ) :
    Nat.land (pkw 16 (fun _ => 1) N) (trim n e) = pkw 16 (fun _ => 1) (n - e) := by
  have b1 : Bnd 16 (fun _ => 1) N := fun _ _ => by norm_num
  rw [trim_eq, pkw_zero_tail (n := n - e) (m := n) (Nat.sub_le n e) (fun i h1 h2 => ite_f (by omega))]
  exact pkw_congr fun i hi => by rw [ite_t (by omega), fw_pkw b1 (by omega)]

theorem shl15 (k : ℕ) : Nat.shiftLeft (pkw 16 (fun _ => 1) k) 15 = pkw 16 (fun _ => 2 ^ 15) k := by
  change pkw 16 (fun _ => 1) k <<< 15 = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, pkw_mul]
  rfl

theorem sortOK_spec {N n : ℕ} (hn : n ≤ N) {st : List (ℕ × ℕ)}
    (hst : ∀ s, s ∈ st → MaskOK s.1 s.2) {X : ℕ → ℕ} (hX : ∀ i, i < n → X i < 2 ^ 15)
    (h : sortOK n (pkw 16 (fun _ => 1) N) st (pkw 16 X n) = true) :
    ∀ i j, i < n → j < n → X i = X j → i = j := by
  simp only [sortOK] at h
  rw [ones_trim hn 0, Nat.sub_zero, shl15, ones_trim hn 1, shl15] at h
  obtain ⟨Y, hY, hr, hYb⟩ := snet_eq st hst hX
  rw [hY] at h
  exact hr.inj (inj_of_incr (sinc_spec hYb h))

/-! ### Spreading compact fields -/

theorem pkw_restride (T : ℕ) (G : ℕ → ℕ) (K : ℕ) :
    pkw (2 * T) (fun j => G (2 * j) + 2 ^ T * G (2 * j + 1)) K = pkw T G (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [pkw_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, pkw_succ, pkw_succ,
      show T * (2 * K + 1) = T * (2 * K) + T by ring, pow_add, show 2 * T * K = T * (2 * K) by ring]
    ring

/-- One step: the low half of each block stays, the high half moves up by `c`. -/
def sprStep (x m c : ℕ) : ℕ :=
  let lo := Nat.land x m
  Nat.add lo (Nat.shiftLeft (Nat.sub x lo) c)

theorem sprStep_eq {a b K : ℕ} (ha : a ≤ 16) {F : ℕ → ℕ} (hF : ∀ i, F i < 2 ^ a) :
    sprStep (pkw (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) (2 * b)) K)
      (pkw (32 * b) (fun _ => 2 ^ (a * b) - 1) K) (b * (16 - a)) =
      pkw (16 * b) (fun j => pkw a (fun i => F (j * b + i)) b) (2 * K) := by
  have hFb : ∀ j, Bnd a (fun i => F (j * (2 * b) + i)) (2 * b) := fun j i _ => hF _
  have hle : a * (2 * b) ≤ 32 * b := by nlinarith
  have hB : Bnd (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) (2 * b)) K := fun j _ =>
    lt_of_lt_of_le (pkw_lt (hFb j)) (Nat.pow_le_pow_right (by decide) hle)
  have hm : Bnd (32 * b) (fun _ => 2 ^ (a * b) - 1) K := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have e1 : Nat.land (pkw (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) (2 * b)) K)
      (pkw (32 * b) (fun _ => 2 ^ (a * b) - 1) K) =
      pkw (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) b) K := by
    change (_ : ℕ) &&& _ = _
    rw [pkw_land hB hm]
    exact pkw_congr fun j _ => by rw [Nat.and_two_pow_sub_one_eq_mod, pkw_mod (hFb j) (by omega)]
  have hdm : ∀ j, pkw a (fun i => F (j * (2 * b) + i)) (2 * b) =
      pkw a (fun i => F (j * (2 * b) + i)) b +
        2 ^ (a * b) * pkw a (fun i => F (j * (2 * b) + (b + i))) b := fun j => by
    have := (Nat.mod_add_div (pkw a (fun i => F (j * (2 * b) + i)) (2 * b)) (2 ^ (a * b))).symm
    rwa [pkw_mod (hFb j) (by omega), pkw_div (hFb j) (by omega),
      show 2 * b - b = b by omega] at this
  have e2 : Nat.sub (pkw (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) (2 * b)) K)
      (pkw (32 * b) (fun j => pkw a (fun i => F (j * (2 * b) + i)) b) K) =
      pkw (32 * b) (fun j => 2 ^ (a * b) * pkw a (fun i => F (j * (2 * b) + (b + i))) b) K := by
    change (_ : ℕ) - _ = _
    rw [pkw_sub fun j _ => by rw [hdm j]; omega]
    exact pkw_congr fun j _ => by rw [hdm j]; omega
  have e3 : Nat.shiftLeft
      (pkw (32 * b) (fun j => 2 ^ (a * b) * pkw a (fun i => F (j * (2 * b) + (b + i))) b) K)
      (b * (16 - a)) =
      pkw (32 * b) (fun j => 2 ^ (16 * b) * pkw a (fun i => F (j * (2 * b) + (b + i))) b) K := by
    change (_ : ℕ) <<< _ = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm, pkw_mul]
    obtain ⟨r, hr⟩ : ∃ r, 16 = a + r := ⟨16 - a, by omega⟩
    have hp : b * (16 - a) + a * b = 16 * b := by rw [hr, Nat.add_sub_cancel_left]; ring
    exact pkw_congr fun j _ => by rw [← Nat.mul_assoc, ← pow_add, hp]
  unfold sprStep
  simp only
  rw [e1, e2, e3]
  change pkw _ _ K + pkw _ _ K = _
  rw [pkw_add, show 32 * b = 2 * (16 * b) by ring, ← pkw_restride (16 * b)]
  refine pkw_congr fun j _ => ?_
  congr 1
  · exact pkw_congr fun i _ => by ring_nf
  · congr 1
    exact pkw_congr fun i _ => by ring_nf

/-- Run the spreading steps `(m, c)`. -/
def spr (x : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun mc _ ih x => ih (sprStep x mc.1 mc.2)) ms x

/-- The steps `k, …, d - 1` of spreading fields of `a` bits into fields of 16 bits. -/
def sprChk (a d : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | k, [] => Nat.beq k d
  | k, mc :: ms => Nat.ble (k + 1) d && Nat.beq mc.2 (2 ^ (d - k - 1) * (16 - a)) &&
      Nat.beq (mc.1 * (2 ^ (16 * 2 ^ (d - k)) - 1) + (2 ^ (a * 2 ^ (d - k - 1)) - 1))
        ((2 ^ (a * 2 ^ (d - k - 1)) - 1) * 2 ^ (16 * 2 ^ (d - k) * 2 ^ k)) && sprChk a d (k + 1) ms

theorem spr_aux {a d : ℕ} (ha : a ≤ 16) {F : ℕ → ℕ} (hF : ∀ i, F i < 2 ^ a) (ms : List (ℕ × ℕ)) :
    ∀ k, sprChk a d k ms = true →
      spr (pkw (16 * 2 ^ (d - k)) (fun j => pkw a (fun i => F (j * 2 ^ (d - k) + i)) (2 ^ (d - k)))
        (2 ^ k)) ms = pkw 16 F (2 ^ d) := by
  induction ms with
  | nil =>
    intro k h
    have hk : k = d := Nat.eq_of_beq_eq_true h
    subst hk
    show pkw (16 * 2 ^ (k - k)) _ (2 ^ k) = _
    simp only [Nat.sub_self, pow_zero, Nat.mul_one]
    exact pkw_congr fun j _ => by rw [pkw_one, Nat.add_zero]
  | cons mc ms ih =>
    intro k h
    simp only [sprChk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hk : k < d := Nat.le_of_ble_eq_true h1
    have hc := Nat.eq_of_beq_eq_true h2
    have hm := eq_pkw_const (by positivity) (Nat.eq_of_beq_eq_true h3)
    obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (d - k - 1) := ⟨_, rfl⟩
    have e1 : 2 ^ (d - k) = 2 * b := by
      rw [hb, ← pow_succ']; congr 1; omega
    have e2 : 2 ^ (d - (k + 1)) = b := by rw [hb]; congr 1
    rw [← hb] at hc hm
    rw [e1] at hm ⊢
    show spr (sprStep _ mc.1 mc.2) ms = _
    rw [hm, hc, show 16 * (2 * b) = 32 * b by ring, sprStep_eq ha hF, ← ih (k + 1) h4, e2,
      pow_succ']

/-- **Spreading.** The fields of `a` bits of `x` into fields of 16 bits. -/
theorem spr_eq {a d x : ℕ} (ha : a ≤ 16) {ms : List (ℕ × ℕ)} (h : sprChk a d 0 ms = true)
    (hx : x < 2 ^ (a * 2 ^ d)) : spr x ms = pkw 16 (fw a x) (2 ^ d) := by
  have := spr_aux ha (fw_lt a x) ms 0 h
  rw [Nat.sub_zero, pow_zero] at this
  rw [← this]
  congr 1
  rw [pkw_one]
  exact (eq_pkw hx).trans (pkw_congr fun i _ => by rw [Nat.zero_mul, Nat.zero_add])

/-! ### Joins of blocks and digit vectors -/

/-- The blocks `vs` of `M` fields each, side by side. -/
def joinL (M : ℕ) (vs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor a (Nat.shiftLeft ih (Nat.mul 16 M))) vs

theorem joinL_eq {M : ℕ} (hM : 0 < M) (vs : List ℕ) (S : ℕ → ℕ → ℕ)
    (hv : ∀ s, s < vs.length → vs.getD s 0 = pkw 16 (S s) M)
    (hb : ∀ s, s < vs.length → Bnd 16 (S s) M) :
    joinL M vs = pkw 16 (fun j => S (j / M) (j % M)) (vs.length * M) := by
  induction vs generalizing S with
  | nil => simp only [List.length_nil, Nat.zero_mul, pkw_zero]; rfl
  | cons a vs ih =>
    have ih' := ih (fun s i => S (s + 1) i) (fun s hs => hv (s + 1) (by simp; omega))
      (fun s hs => hb (s + 1) (by simp; omega))
    have ha : a = pkw 16 (S 0) M := hv 0 (by simp)
    have hb0 := hb 0 (by simp)
    show Nat.lor a (Nat.shiftLeft (joinL M vs) (Nat.mul 16 M)) = _
    rw [ih', ha, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ M]
    have e1 : pkw 16 (S 0) M = pkw 16 (fun j => S (j / M) (j % M)) M :=
      pkw_congr fun j hj => by rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    have e2 : pkw 16 (fun j => S (j / M + 1) (j % M)) (vs.length * M) =
        pkw 16 (fun i => (fun j => S (j / M) (j % M)) (M + i)) (vs.length * M) :=
      pkw_congr fun i _ => by
        simp only
        rw [Nat.add_div_left _ hM, Nat.add_mod_left, Nat.add_comm (i / M) 1]
    rw [e1, e2]
    exact pkw_join fun j hj => by
      rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      exact hb0 j hj

theorem fw_mod_eq {a y n i : ℕ} (hi : i < n) : fw a (y % 2 ^ (a * n)) i = fw a y i := by
  unfold fw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show a * (i + k + 1) = a * i + a * (k + 1) by ring, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by nlinarith : a ≤ a * (k + 1)))]

/-- Bit `a i + b` of `W` in field `i`, for `i < n`; `ones` holds `1` in each of the `n` fields. -/
def dvec (a b n W : ℕ) (ms : List (ℕ × ℕ)) (ones : ℕ) : ℕ :=
  Nat.land (spr (Nat.land (Nat.shiftRight W b) (Nat.sub (Nat.shiftLeft 1 (Nat.mul a n)) 1)) ms) ones

theorem dvec_eq {a b n d W : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 16) (hn : n ≤ 2 ^ d) {ms : List (ℕ × ℕ)}
    (h : sprChk a d 0 ms = true) :
    dvec a b n W ms (pkw 16 (fun _ => 1) n) = pkw 16 (fun i => W / 2 ^ (a * i + b) % 2) n := by
  have hx : Nat.land (Nat.shiftRight W b) (Nat.sub (Nat.shiftLeft 1 (Nat.mul a n)) 1) =
      W / 2 ^ b % 2 ^ (a * n) := by
    change W >>> b &&& (1 <<< (a * n)) - 1 = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hlt : W / 2 ^ b % 2 ^ (a * n) < 2 ^ (a * 2 ^ d) :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a hn))
  unfold dvec
  rw [hx, spr_eq ha h hlt]
  change pkw 16 _ (2 ^ d) &&& _ = _
  rw [land_pkw _ fun _ _ => by norm_num]
  refine pkw_congr fun i hi => ?_
  rw [fw_pkw (fun j _ => lt_of_lt_of_le (fw_lt a _ j) (Nat.pow_le_pow_right (by decide) ha))
    (by omega), fw_mod_eq hi, Nat.and_one_is_mod]
  unfold fw
  obtain ⟨r, hr⟩ : ∃ r, a = r + 1 := ⟨a - 1, by omega⟩
  rw [hr, pow_succ, Nat.mod_mul_left_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm b]

end QueensChromatic
