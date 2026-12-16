module

public import QueensChromatic.Witness.SwarDbl

/-!
# Packed checks of first levels with paired digits

A first level whose row digits are paired (`dig1Pr`) and whose column digits reflect the slots
`2, 3` (`dig1Pc`), checked as the last level. The source is of the form `scolK`.
-/

@[expose] public section

namespace QueensChromatic

/-- The rows of record `t`: the digits of the slots are bits `2i` and `2i + 1` of `W` and their
negations. -/
def lev1PR (ones m W R0 : ℕ) (ms : List (ℕ × ℕ)) : ℕ :=
  let o := pOnes ones m
  let d0 := dvec 2 0 m W ms o
  let d1 := dvec 2 1 m W ms o
  pref (joinL m [d0, Nat.xor d0 o, d1, Nat.xor d1 o])
    (pE ones (Nat.mul 4 m) (Nat.sub (Nat.mul 4 m) 1)) R0

/-- The columns of record `t`, from the source columns `Sv` of its four labels. -/
def lev1PC (ones m OFF : ℕ) (Sv : List ℕ) : ℕ :=
  let o := pOnes ones m
  pref (joinL m [0, 0, o, o]) (pE ones (Nat.mul 4 m) (Nat.sub (Nat.mul 4 m) 1))
    (Nat.add (Nat.mul 4 (joinL m Sv)) OFF)

theorem lev1PR_eq {N m d : ℕ} (hm : 0 < m) (hd : m ≤ 2 ^ d) (h4 : 4 * m ≤ N) (h16 : 4 * m ≤ 2 ^ 16)
    {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true) (ws : List ℕ) (t0 t : ℕ) {R0 : ℕ}
    (hR : R0 = pkw 16 (fun j => 4 * (j % m) + 2 * (j / m / 2)) (4 * m)) :
    lev1PR (pkw 16 (fun _ => 1) N) m (ws.getD (Nat.sub t t0) 0) R0 ms =
      pkw 16 (fun j => row1 m (dig1Pr ws t0) t (j / m) (j % m)) (4 * m) := by
  set W := ws.getD (Nat.sub t t0) 0
  unfold lev1PR
  simp only
  rw [show Nat.mul 4 m = 4 * m from rfl, show Nat.sub (4 * m) 1 = 4 * m - 1 from rfl,
    pOnes_eq (by omega), pE_eq (by omega), dvec_eq (by decide) (by decide) hd hms,
    dvec_eq (by decide) (by decide) hd hms, pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)),
    pkw_xor_ones (fun i _ => Nat.mod_lt _ (by decide)),
    joinL_eq4 hm (fun s i => (bneg (dbit W (2 * i + s / 2)) (s % 2)).toNat)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)]; simp)
      (pkw_congr fun i _ => by rw [bneg_dbit W _ _ (by decide)])
      (fun s _ => fun i _ => lt_of_lt_of_le (Bool.toNat_lt _) (by decide)), hR,
    pref_eq h16 (fun j _ => Bool.toNat_lt _) (fun j hj => by
      have := slot_lt hm hj
      have := Nat.mod_lt j hm
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [row1_eq, rf_eq (dig1Pr _ _ _ _ _)]
  unfold dig1Pr
  simp
  rfl

theorem dig1Pc_eq (t s i : ℕ) : dig1Pc t s i = decide (s / 2 = 1) := by
  unfold dig1Pc
  cases h : Nat.beq (Nat.div s 2) 1
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem lev1PC_eq {N m : ℕ} (hm : 0 < m) (h4 : 4 * m ≤ N) (h16 : 4 * m ≤ 2 ^ 16) (t : ℕ)
    {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ} (hg : ∀ s i, s < 4 → i < m → g s (L t s) i < m)
    {Sv : List ℕ} (hl : Sv.length = 4) (hS : ∀ s, s < 4 → Sv.getD s 0 = pkw 16 (g s (L t s)) m)
    {OFF : ℕ} (hO : OFF = pkw 16 (fun j => 2 * (j / m % 2)) (4 * m)) :
    lev1PC (pkw 16 (fun _ => 1) N) m OFF Sv =
      pkw 16 (fun j => col1 m g L dig1Pc t (j / m) (j % m)) (4 * m) := by
  unfold lev1PC
  simp only
  have hb : ∀ s, s < Sv.length → Bnd 16 (g s (L t s)) m := fun s hs =>
    bnd_lt (by omega) fun i hi => hg s i (by omega) hi
  have hD : joinL m [0, 0, pkw 16 (fun _ => 1) m, pkw 16 (fun _ => 1) m] =
      pkw 16 (fun j => j / m / 2) (4 * m) :=
    joinL_eq4 hm (fun s _ => s / 2) (pkw_const_zero 16 m).symm (pkw_const_zero 16 m).symm rfl rfl
      (fun s _ => fun _ _ => by
        have : s / 2 ≤ 1 := by omega
        show s / 2 < 2 ^ 16; omega)
  rw [show Nat.mul 4 m = 4 * m from rfl, show Nat.sub (4 * m) 1 = 4 * m - 1 from rfl,
    pOnes_eq (by omega), pE_eq (by omega), hD, hO,
    joinL_eq hm Sv (fun s => g s (L t s)) (fun s hs => hS s (by omega)) hb, hl]
  change pref _ _ (4 * pkw 16 _ (4 * m) + pkw 16 _ (4 * m)) = _
  rw [pkw_mul, pkw_add,
    pref_eq h16 (fun j hj => by have := slot_lt hm hj; omega) (fun j hj => by
      have := slot_lt hm (by omega : j < 4 * m)
      have := hg (j / m) (j % m) this (Nat.mod_lt j hm)
      omega)]
  refine pkw_congr fun j hj => ?_
  rw [col1_eq, rf_eq, dig1Pc_eq]
  simp

/-- The four entries of a list, from equations for each. -/
theorem getD4 {a b c d : ℕ} {F : ℕ → ℕ} (h0 : a = F 0) (h1 : b = F 1) (h2 : c = F 2)
    (h3 : d = F 3) {s : ℕ} (hs : s < 4) : [a, b, c, d].getD s 0 = F s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The check of class `t` of a first level with paired digits as the last level. -/
def l1Pchk (ones : ℕ) (net : List (ℕ × ℕ)) (m W R0 OFF : ℕ) (ms : List (ℕ × ℕ)) (Sv : List ℕ) :
    Bool :=
  keyChk (Nat.mul 4 m) ones net (lev1PR ones m W R0 ms) (lev1PC ones m OFF Sv)

theorem l1Pblk_spec {N0 m d : ℕ} (hm : 0 < m) (hd : m ≤ 2 ^ d) (h4 : 4 * m ≤ N0)
    (h15 : 8 * m ≤ 2 ^ 15) {ms : List (ℕ × ℕ)} (hms : sprChk 2 d 0 ms = true)
    {net : List (ℕ × ℕ)} (hnet : ∀ s, s ∈ net → MaskOK s.1 s.2) (ws : List ℕ)
    {g : ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ → ℕ}
    (hg : ∀ t s i, t < m → s < 4 → i < m → g s (L t s) i < m) {SV : ℕ → List ℕ}
    (hSl : ∀ t, t < m → (SV t).length = 4)
    (hSv : ∀ t s, t < m → s < 4 → (SV t).getD s 0 = pkw 16 (g s (L t s)) m) {R0 OFF : ℕ}
    (hR : R0 = pkw 16 (fun j => 4 * (j % m) + 2 * (j / m / 2)) (4 * m))
    (hO : OFF = pkw 16 (fun j => 2 * (j / m % 2)) (4 * m)) {t0 c : ℕ} (hc : t0 + c ≤ m)
    (h : blk 1 (fun t _ => l1Pchk (pkw 16 (fun _ => 1) N0) net m (ws.getD (Nat.sub t t0) 0) R0 OFF
      ms (SV t)) t0 c = true) :
    ∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < c →
      AllApart (4 * m) (fun j => row1 m dr (t0 + u) (j / m) (j % m))
        (fun j => col1 m g L dc (t0 + u) (j / m) (j % m)) := by
  refine ⟨dig1Pr ws t0, dig1Pc, fun u hu => ?_⟩
  have ht : t0 + u < m := by omega
  have hb := blk_spec h u 0 hu (by decide)
  unfold l1Pchk at hb
  rw [lev1PR_eq hm hd h4 (by omega) hms ws t0 (t0 + u) hR,
    lev1PC_eq (g := g) (L := L) hm h4 (by omega) (t0 + u) (fun s i hs hi => hg _ s i ht hs hi)
      (hSl _ ht) (fun s hs => hSv _ s ht hs) hO] at hb
  exact keyChk_spec h4 (by omega) hnet (fun j hj => row1_lt hm hj)
    (fun j hj => col1_lt hm (fun s i hs hi => hg _ s i ht hs hi) hj) hb

end QueensChromatic
