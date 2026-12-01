import RamseyK6.VO10Geom
import RamseyK6.CertBaseF
import RamseyK6.CertDelta
import Mathlib.Tactic

/-!
# Exact Symmetry Group Actions & Orbit-Reduction Engine

Defines `symFGen` (`0..47`: `F`-preserving reflections, `48..50`: `swapPair`, `51..54`: `flipPair`,
`55`: `shift256`), proves all structural properties (`linear`, `invol`, `Q10`, `inF`, and `G19`
`betaK3`-transposition on `span(U)`), and proves the general bitmask orbit-reduction theorem
`sum_mask_eq_of_checkOrbits`.
-/

namespace RamseyK6

open Finset BigOperators

lemma fin1024_eq_of_bit10 (x y : Fin 1024) (h : ∀ k : Fin 10, bit10 x k.val = bit10 y k.val) :
    x = y := by
  ext
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 10
  · exact h ⟨k, hk⟩
  · have h2 : (1024 : Nat) = 2 ^ 10 := by norm_num
    have hle : (2 : Nat) ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : x.val.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (h2 ▸ x.isLt) hle)
    have h2' : y.val.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (h2 ▸ y.isLt) hle)
    rw [h1, h2']

private lemma tb_3 (k : Nat) : Nat.testBit 3 k = decide (k < 2) := by
  rcases k with _ | _ | k <;> simp [Nat.testBit_succ]
private lemma tb_12 (k : Nat) : Nat.testBit 12 k = decide (2 ≤ k ∧ k < 4) := by
  rcases k with _ | _ | _ | _ | k <;> simp [Nat.testBit_succ]
private lemma tb_48 (k : Nat) : Nat.testBit 48 k = decide (4 ≤ k ∧ k < 6) := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [Nat.testBit_succ]
private lemma tb_192 (k : Nat) : Nat.testBit 192 k = decide (6 ≤ k ∧ k < 8) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [Nat.testBit_succ]

private lemma tb_mod2 (a i : Nat) : (a % 2).testBit i = (decide (i = 0) && a.testBit 0) := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h := Nat.testBit_mod_two_pow a 1 (i + 1)
    simpa using h

/-- Algebraic bit-permutation lemma for `swapPair p` (`p ∈ {0,1,2}`): zero 1024-element enumeration! -/
lemma swapPair_bit (p : Fin 3) (x : Fin 1024) (k : Nat) (hk : k < 10) :
    bit10 (swapPair p.val x) k =
      bit10 x (if k = 2 * p.val then 2 * p.val + 2
               else if k = 2 * p.val + 1 then 2 * p.val + 3
               else if k = 2 * p.val + 2 then 2 * p.val
               else if k = 2 * p.val + 3 then 2 * p.val + 1
               else k) := by
  unfold bit10 swapPair
  change (((x.val &&& (mask1024 ^^^ (3 <<< (2 * p.val)) ^^^ (3 <<< (2 * p.val + 2)))) |||
    (((x.val >>> (2 * p.val + 2)) &&& 3) <<< (2 * p.val)) |||
    (((x.val >>> (2 * p.val)) &&& 3) <<< (2 * p.val + 2))) % 2 ^ 10).testBit k = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      testBit_mask1024 ⟨k, by omega⟩]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  fin_cases p <;> rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, tb_3, tb_12, tb_48, tb_192]

/-- Algebraic bit-permutation lemma for `flipPair p` (`p ∈ {0,1,2,3}`): zero 1024-element enumeration! -/
lemma flipPair_bit (p : Fin 4) (x : Fin 1024) (k : Nat) (hk : k < 10) :
    bit10 (flipPair p.val x) k =
      bit10 x (if k = 2 * p.val then 2 * p.val + 1
               else if k = 2 * p.val + 1 then 2 * p.val
               else k) := by
  unfold bit10 flipPair
  change (((x.val &&& (mask1024 ^^^ (3 <<< (2 * p.val)))) |||
    (((x.val >>> (2 * p.val)) &&& 1) <<< (2 * p.val + 1)) |||
    (((x.val >>> (2 * p.val + 1)) &&& 1) <<< (2 * p.val))) % 2 ^ 10).testBit k = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      testBit_mask1024 ⟨k, by omega⟩]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  fin_cases p <;> rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Nat.testBit_shiftLeft, tb_mod2, tb_3, tb_12, tb_48, tb_192]

lemma swapPair_linear (p : Fin 3) (x y : Fin 1024) :
    swapPair p.val (xor10 x y) = xor10 (swapPair p.val x) (swapPair p.val y) := by
  apply fin1024_eq_of_bit10; intro k
  rw [bit10_xor10, swapPair_bit p _ k.val k.isLt, swapPair_bit p _ k.val k.isLt,
      swapPair_bit p _ k.val k.isLt, bit10_xor10]

lemma flipPair_linear (p : Fin 4) (x y : Fin 1024) :
    flipPair p.val (xor10 x y) = xor10 (flipPair p.val x) (flipPair p.val y) := by
  apply fin1024_eq_of_bit10; intro k
  rw [bit10_xor10, flipPair_bit p _ k.val k.isLt, flipPair_bit p _ k.val k.isLt,
      flipPair_bit p _ k.val k.isLt, bit10_xor10]

lemma swapPair_invol (p : Fin 3) (x : Fin 1024) : swapPair p.val (swapPair p.val x) = x := by
  apply fin1024_eq_of_bit10; intro k
  rw [swapPair_bit p _ k.val k.isLt]
  have hk : (if k.val = 2 * p.val then 2 * p.val + 2
             else if k.val = 2 * p.val + 1 then 2 * p.val + 3
             else if k.val = 2 * p.val + 2 then 2 * p.val
             else if k.val = 2 * p.val + 3 then 2 * p.val + 1
             else k.val) < 10 := by split_ifs <;> omega
  rw [swapPair_bit p x _ hk]
  congr 1; split_ifs <;> omega

lemma flipPair_invol (p : Fin 4) (x : Fin 1024) : flipPair p.val (flipPair p.val x) = x := by
  apply fin1024_eq_of_bit10; intro k
  rw [flipPair_bit p _ k.val k.isLt]
  have hk : (if k.val = 2 * p.val then 2 * p.val + 1
             else if k.val = 2 * p.val + 1 then 2 * p.val
             else k.val) < 10 := by split_ifs <;> omega
  rw [flipPair_bit p x _ hk]
  congr 1; split_ifs <;> omega

lemma swapPair_Q10 (p : Fin 3) (x : Fin 1024) : Q10 (swapPair p.val x) = Q10 x := by
  have hb := fun k hk => swapPair_bit p x k hk
  unfold Q10
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]
  fin_cases p <;>
    (norm_num;
     generalize (bit10 x 0 && bit10 x 1) = a0; generalize (bit10 x 2 && bit10 x 3) = a1;
     generalize (bit10 x 4 && bit10 x 5) = a2; generalize (bit10 x 6 && bit10 x 7) = a3;
     generalize (bit10 x 8 || bit10 x 9) = a4;
     cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl)

lemma flipPair_Q10 (p : Fin 4) (x : Fin 1024) : Q10 (flipPair p.val x) = Q10 x := by
  have hb := fun k hk => flipPair_bit p x k hk
  unfold Q10
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]
  fin_cases p <;> (norm_num; simp [Bool.and_comm])

lemma swapPair_inF (p : Fin 3) (x : Fin 1024) : inF (swapPair p.val x) = inF x := by
  have hb := fun k hk => swapPair_bit p x k hk
  unfold inF
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]
  fin_cases p <;>
    (norm_num;
     generalize (bit10 x 0 == bit10 x 1) = e0; generalize (bit10 x 2 == bit10 x 3) = e1;
     generalize (bit10 x 4 == bit10 x 5) = e2; generalize (bit10 x 6 == bit10 x 7) = e3;
     generalize (bit10 x 0 && bit10 x 1) = a0; generalize (bit10 x 2 && bit10 x 3) = a1;
     generalize (bit10 x 4 && bit10 x 5) = a2; generalize (bit10 x 6 && bit10 x 7) = a3;
     generalize bit10 x 8 = b8; generalize bit10 x 9 = b9;
     cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;>
     cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b8 <;> cases b9 <;> rfl)

lemma flipPair_inF (p : Fin 4) (x : Fin 1024) : inF (flipPair p.val x) = inF x := by
  have hb := fun k hk => flipPair_bit p x k hk
  unfold inF
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]
  fin_cases p <;>
    (norm_num;
     have hbc : ∀ a b : Bool, (a == b) = (b == a) := by decide;
     simp [Bool.and_comm, hbc])

lemma swapPair_feat3 (p : Fin 3) (x : Fin 1024) :
    featA (swapPair p.val x) = featA x ∧
    featB (swapPair p.val x) = featB x ∧
    featC (swapPair p.val x) = featC x := by
  have hb := fun k hk => swapPair_bit p x k hk
  unfold featA featB featC
  rw [hb 1 (by omega), hb 3 (by omega), hb 5 (by omega), hb 7 (by omega), hb 8 (by omega), hb 9 (by omega)]
  fin_cases p <;>
    (norm_num;
     generalize bit10 x 1 = b1; generalize bit10 x 3 = b3;
     generalize bit10 x 5 = b5; generalize bit10 x 7 = b7;
     cases b1 <;> cases b3 <;> cases b5 <;> cases b7 <;> rfl)

/-- Indexed generator table matching `CertBaseF.lean` and `CertDelta.lean`:
- `0..47`  : `refl10 goodReflVecs[i]`
- `48..50` : `swapPair (i - 48)`
- `51..54` : `flipPair (i - 51)`
- `55`     : `x ↦ xor10 x 256` -/
def symFGen (i : Nat) (x : Fin 1024) : Fin 1024 :=
  if i < 48 then
    match goodReflVecs[i]? with
    | some w => if h : w < 1024 then refl10 ⟨w, h⟩ x else x
    | none => x
  else if i < 51 then swapPair (i - 48) x
  else if i < 55 then flipPair (i - 51) x
  else if i = 55 then xor10 x 256
  else x

/-- Every `w ∈ goodReflVecs` has `w < 1024`, `Q10 w = true`, and maps `FList` into `F`. -/
lemma goodReflVecs_spec :
    goodReflVecs.length = 48 ∧
    goodReflVecs.all (fun w =>
      if h : w < 1024 then Q10 ⟨w, h⟩ && FList.all (fun z => inF (refl10 ⟨w, h⟩ z)) else false) = true := by
  decide

lemma refl10_good_inF (w : Fin 1024) (hF : FList.all (fun z => inF (refl10 w z)) = true) (x : Fin 1024) :
    inF (refl10 w x) = inF x := by
  have hfwd : ∀ z : Fin 1024, inF z = true → inF (refl10 w z) = true := by
    intro z hz
    have hmem : z ∈ FList := (mem_FList_iff z).mpr hz
    exact List.all_eq_true.mp hF z hmem
  cases hx : inF x
  · cases hrx : inF (refl10 w x)
    · rfl
    · have := hfwd (refl10 w x) hrx
      rw [refl10_invol] at this
      rw [hx] at this; exact False.elim (Bool.false_ne_true this)
  · exact hfwd x hx

lemma symFGen_invol (i : Nat) (x : Fin 1024) : symFGen i (symFGen i x) = x := by
  unfold symFGen
  split_ifs with h48 h51 h55 h55eq
  · cases hget : goodReflVecs[i]? with
    | none => rfl
    | some w =>
      dsimp only
      split_ifs with hw
      · exact refl10_invol ⟨w, hw⟩ x
      · rfl
  · exact swapPair_invol ⟨i - 48, by omega⟩ x
  · exact flipPair_invol ⟨i - 51, by omega⟩ x
  · exact xor10_cancel_left 256 x |> fun h => by simpa [xor10_comm] using h
  · rfl

lemma symFGen_linear (i : Nat) (hi : i < 55) (x y : Fin 1024) :
    symFGen i (xor10 x y) = xor10 (symFGen i x) (symFGen i y) := by
  unfold symFGen
  split_ifs with h48 h51
  · cases hget : goodReflVecs[i]? with
    | none => rfl
    | some w =>
      dsimp only
      split_ifs with hw
      · exact refl10_linear ⟨w, hw⟩ x y
      · rfl
  · exact swapPair_linear ⟨i - 48, by omega⟩ x y
  · exact flipPair_linear ⟨i - 51, by omega⟩ x y

lemma symFGen_zero (i : Nat) (hi : i < 55) : symFGen i 0 = 0 := by
  have h := symFGen_linear i hi 0 0
  rw [xor10_self] at h
  rw [h, xor10_self]

lemma symFGen_Q10 (i : Nat) (hi : i < 55) (x : Fin 1024) : Q10 (symFGen i x) = Q10 x := by
  unfold symFGen
  split_ifs with h48 h51
  · cases hget : goodReflVecs[i]? with
    | none => rfl
    | some w =>
      dsimp only
      split_ifs with hw
      · have hmem : w ∈ goodReflVecs := List.mem_of_getElem? hget
        have hall := List.all_eq_true.mp goodReflVecs_spec.2 w hmem
        simp only [hw, ↓reduceDIte, Bool.and_eq_true] at hall
        exact refl10_Q10 ⟨w, hw⟩ hall.1 x
      · rfl
  · exact swapPair_Q10 ⟨i - 48, by omega⟩ x
  · exact flipPair_Q10 ⟨i - 51, by omega⟩ x

lemma symFGen_inF (i : Nat) (hi : i < 55) (x : Fin 1024) : inF (symFGen i x) = inF x := by
  unfold symFGen
  split_ifs with h48 h51
  · cases hget : goodReflVecs[i]? with
    | none => rfl
    | some w =>
      dsimp only
      split_ifs with hw
      · have hmem : w ∈ goodReflVecs := List.mem_of_getElem? hget
        have hall := List.all_eq_true.mp goodReflVecs_spec.2 w hmem
        simp only [hw, ↓reduceDIte, Bool.and_eq_true] at hall
        exact refl10_good_inF ⟨w, hw⟩ hall.2 x
      · rfl
  · exact swapPair_inF ⟨i - 48, by omega⟩ x
  · exact flipPair_inF ⟨i - 51, by omega⟩ x

/-- For ANY `i < 56` (including `shift256`), `symFGen i` preserves `Q10 (xor10 x y)` and `inF (xor10 x y)`. -/
lemma symFGen_xor_Q10 (i : Nat) (hi : i < 56) (x y : Fin 1024) :
    Q10 (xor10 (symFGen i x) (symFGen i y)) = Q10 (xor10 x y) := by
  by_cases h55 : i < 55
  · rw [← symFGen_linear i h55, symFGen_Q10 i h55]
  · have hi55 : i = 55 := by omega
    subst hi55
    change Q10 (xor10 (xor10 x 256) (xor10 y 256)) = Q10 (xor10 x y)
    rw [xor10_assoc, xor10_comm 256 (xor10 y 256), xor10_assoc, xor10_self, xor10_zero]

lemma symFGen_xor_inF (i : Nat) (hi : i < 56) (x y : Fin 1024) :
    inF (xor10 (symFGen i x) (symFGen i y)) = inF (xor10 x y) := by
  by_cases h55 : i < 55
  · rw [← symFGen_linear i h55, symFGen_inF i h55]
  · have hi55 : i = 55 := by omega
    subst hi55
    change inF (xor10 (xor10 x 256) (xor10 y 256)) = inF (xor10 x y)
    rw [xor10_assoc, xor10_comm 256 (xor10 y 256), xor10_assoc, xor10_self, xor10_zero]

/-! ### The 64-Element Subspace `span(U)` and `G19` Action on `betaK3` -/

/-- Exact 4-equation characterization of the 6-dimensional subspace `span(U) = span(F ⊕ F)` (size 64). -/
def inSpanU (z : Fin 1024) : Bool :=
  (xor (bit10 z 0) (bit10 z 1) == bit10 z 8) &&
  (xor (bit10 z 2) (bit10 z 3) == bit10 z 8) &&
  (xor (bit10 z 4) (bit10 z 5) == bit10 z 8) &&
  (xor (bit10 z 6) (bit10 z 7) == bit10 z 8)

lemma inSpanU_zero : inSpanU 0 = true := by decide

private lemma xor_pair_eq (a0 a1 a8 b0 b1 b8 : Bool)
    (h1 : xor a0 a1 = a8) (h2 : xor b0 b1 = b8) :
    xor (xor a0 b0) (xor a1 b1) = xor a8 b8 := by
  cases a0 <;> cases a1 <;> cases a8 <;> cases b0 <;> cases b1 <;> cases b8 <;> simp_all

private lemma xor_pair_not_eq (a0 a1 a8 b0 b1 b8 : Bool)
    (h1 : xor a0 a1 = !a8) (h2 : xor b0 b1 = !b8) :
    xor (xor a0 b0) (xor a1 b1) = xor a8 b8 := by
  cases a0 <;> cases a1 <;> cases a8 <;> cases b0 <;> cases b1 <;> cases b8 <;> simp_all

lemma inSpanU_xor (x y : Fin 1024) (hx : inSpanU x = true) (hy : inSpanU y = true) :
    inSpanU (xor10 x y) = true := by
  unfold inSpanU at hx hy ⊢
  simp only [bit10_xor10, Bool.and_eq_true, beq_iff_eq] at hx hy ⊢
  exact ⟨⟨⟨xor_pair_eq _ _ _ _ _ _ hx.1.1.1 hy.1.1.1,
           xor_pair_eq _ _ _ _ _ _ hx.1.1.2 hy.1.1.2⟩,
           xor_pair_eq _ _ _ _ _ _ hx.1.2 hy.1.2⟩,
           xor_pair_eq _ _ _ _ _ _ hx.2 hy.2⟩

lemma inF_xor_inSpanU (e1 e2 : Fin 1024) (h1 : inF e1 = true) (h2 : inF e2 = true) :
    inSpanU (xor10 e1 e2) = true := by
  have heq : ∀ z : Fin 1024, inF z = true →
      xor (bit10 z 0) (bit10 z 1) = !bit10 z 8 ∧
      xor (bit10 z 2) (bit10 z 3) = !bit10 z 8 ∧
      xor (bit10 z 4) (bit10 z 5) = !bit10 z 8 ∧
      xor (bit10 z 6) (bit10 z 7) = !bit10 z 8 := by
    intro z hz; unfold inF at hz
    revert hz
    generalize bit10 z 0 = b0; generalize bit10 z 1 = b1
    generalize bit10 z 2 = b2; generalize bit10 z 3 = b3
    generalize bit10 z 4 = b4; generalize bit10 z 5 = b5
    generalize bit10 z 6 = b6; generalize bit10 z 7 = b7
    generalize bit10 z 8 = b8; generalize bit10 z 9 = b9
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide
  obtain ⟨a0, a1, a2, a3⟩ := heq e1 h1
  obtain ⟨c0, c1, c2, c3⟩ := heq e2 h2
  unfold inSpanU
  simp only [bit10_xor10, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨xor_pair_not_eq _ _ _ _ _ _ a0 c0,
           xor_pair_not_eq _ _ _ _ _ _ a1 c1⟩,
           xor_pair_not_eq _ _ _ _ _ _ a2 c2⟩,
           xor_pair_not_eq _ _ _ _ _ _ a3 c3⟩

/-- Direct 64-element parameterization of `span(U)` (depth 64, instant kernel check!). -/
def spanUElem (t : Fin 64) : Fin 1024 :=
  let b1 := (t.val >>> 0) &&& 1
  let b3 := (t.val >>> 1) &&& 1
  let b5 := (t.val >>> 2) &&& 1
  let b7 := (t.val >>> 3) &&& 1
  let b8 := (t.val >>> 4) &&& 1
  let b9 := (t.val >>> 5) &&& 1
  let b0 := b1 ^^^ b8
  let b2 := b3 ^^^ b8
  let b4 := b5 ^^^ b8
  let b6 := b7 ^^^ b8
  let v := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7 + 256 * b8 + 512 * b9
  ⟨v % 1024, Nat.mod_lt _ (by norm_num)⟩

def spanUList : List (Fin 1024) := (List.finRange 64).map spanUElem

lemma mem_spanUList_iff (u : Fin 1024) : u ∈ spanUList ↔ inSpanU u = true := by
  have h := forall_fin1024 (fun i => decide (i ∈ spanUList) == inSpanU i) (by decide) u
  have heq : decide (u ∈ spanUList) = inSpanU u := beq_iff_eq.mp h
  rw [← heq, decide_eq_true_eq]

private lemma betaK3_transpose_M1 (a1 b1 c1 a2 b2 c2 : Bool) :
    xor (xor b1 c1 && xor b2 c2)
    (xor (xor b1 c1 && xor a2 c2)
    (xor (xor a1 c1 && xor a2 c2)
    (xor (xor a1 c1 && c2) (c1 && c2)))) =
    xor (a2 && a1) (xor (a2 && b1) (xor (b2 && b1) (xor (b2 && c1) (c2 && c1)))) := by
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> rfl

private lemma betaK3_transpose_M2 (a1 b1 c1 a2 b2 c2 : Bool) :
    xor (a1 && a2)
    (xor (a1 && xor a2 c2)
    (xor (xor a1 c1 && xor a2 c2)
    (xor (xor a1 c1 && xor a2 b2) (xor a1 b1 && xor a2 b2)))) =
    xor (a2 && a1) (xor (a2 && b1) (xor (b2 && b1) (xor (b2 && c1) (c2 && c1)))) := by
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> rfl

/-- Check all 19 generators in `g19GenIndices` on the 64-element list `spanUList`! -/
lemma g19_spec :
    g19GenIndices.all (fun gi =>
      decide (gi < 55) &&
      (if gi < 48 then
        (spanUList.all fun u =>
          let v := symFGen gi u
          inSpanU v &&
          (featA v == xor (featB u) (featC u)) &&
          (featB v == xor (featA u) (featC u)) &&
          (featC v == featC u)) ||
        (spanUList.all fun u =>
          let v := symFGen gi u
          inSpanU v &&
          (featA v == featA u) &&
          (featB v == xor (featA u) (featC u)) &&
          (featC v == xor (featA u) (featB u)))
       else decide (48 ≤ gi ∧ gi < 51))) = true := by
  decide

lemma g19_lt_55 (gi : Nat) (hgi : gi ∈ g19GenIndices) : gi < 55 := by
  have h := List.all_eq_true.mp g19_spec gi hgi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma swapPair_inSpanU (p : Fin 3) (x : Fin 1024) : inSpanU (swapPair p.val x) = inSpanU x := by
  have hb := fun k hk => swapPair_bit p x k hk
  unfold inSpanU
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
      hb 5 (by omega), hb 6 (by omega), hb 7 (by omega), hb 8 (by omega)]
  fin_cases p <;>
    (norm_num;
     generalize (xor (bit10 x 0) (bit10 x 1) == bit10 x 8) = e0;
     generalize (xor (bit10 x 2) (bit10 x 3) == bit10 x 8) = e1;
     generalize (xor (bit10 x 4) (bit10 x 5) == bit10 x 8) = e2;
     generalize (xor (bit10 x 6) (bit10 x 7) == bit10 x 8) = e3;
     cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> rfl)

lemma g19_preserves_inSpanU (gi : Nat) (hgi : gi ∈ g19GenIndices) (u : Fin 1024) (hu : inSpanU u = true) :
    inSpanU (symFGen gi u) = true := by
  have h := List.all_eq_true.mp g19_spec gi hgi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h48 : gi < 48
  · simp only [h48, ↓reduceIte, Bool.or_eq_true, List.all_eq_true] at h
    have hmem : u ∈ spanUList := (mem_spanUList_iff u).mpr hu
    rcases h.2 with hm1 | hm2
    · have hu1 := hm1 u hmem; simp only [Bool.and_eq_true] at hu1; exact hu1.1.1.1
    · have hu2 := hm2 u hmem; simp only [Bool.and_eq_true] at hu2; exact hu2.1.1.1
  · simp only [h48, ↓reduceIte, decide_eq_true_eq] at h
    have hp : gi - 48 < 3 := by omega
    have hswap : symFGen gi u = swapPair (gi - 48) u := by
      unfold symFGen; simp [h48, show gi < 51 by omega]
    rw [hswap, swapPair_inSpanU ⟨gi - 48, hp⟩ u, hu]

/-- Master `G19` bilinear action theorem: every `gi ∈ g19GenIndices` EITHER preserves `betaK3` on `span(U)`
OR transposes `betaK3` on `span(U)`! -/
lemma g19_betaK3 (gi : Nat) (hgi : gi ∈ g19GenIndices) :
    (∀ u v : Fin 1024, inSpanU u = true → inSpanU v = true →
      betaK3 (symFGen gi u) (symFGen gi v) = betaK3 u v) ∨
    (∀ u v : Fin 1024, inSpanU u = true → inSpanU v = true →
      betaK3 (symFGen gi u) (symFGen gi v) = betaK3 v u) := by
  have h := List.all_eq_true.mp g19_spec gi hgi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h48 : gi < 48
  · right
    simp only [h48, ↓reduceIte, Bool.or_eq_true, List.all_eq_true] at h
    rcases h.2 with hm1 | hm2
    · intro u v hu hv
      have hu1 := hm1 u ((mem_spanUList_iff u).mpr hu)
      have hv1 := hm1 v ((mem_spanUList_iff v).mpr hv)
      simp only [Bool.and_eq_true, beq_iff_eq] at hu1 hv1
      unfold betaK3
      rw [hu1.1.1.2, hu1.1.2, hu1.2, hv1.1.1.2, hv1.1.2, hv1.2]
      exact betaK3_transpose_M1 _ _ _ _ _ _
    · intro u v hu hv
      have hu2 := hm2 u ((mem_spanUList_iff u).mpr hu)
      have hv2 := hm2 v ((mem_spanUList_iff v).mpr hv)
      simp only [Bool.and_eq_true, beq_iff_eq] at hu2 hv2
      unfold betaK3
      rw [hu2.1.1.2, hu2.1.2, hu2.2, hv2.1.1.2, hv2.1.2, hv2.2]
      exact betaK3_transpose_M2 _ _ _ _ _ _
  · left
    simp only [h48, ↓reduceIte, decide_eq_true_eq] at h
    have hp : gi - 48 < 3 := by omega
    intro u v _ _
    have hs : ∀ z, symFGen gi z = swapPair (gi - 48) z := by
      intro z; unfold symFGen; simp [h48, show gi < 51 by omega]
    rw [hs u, hs v]
    obtain ⟨ua, ub, uc⟩ := swapPair_feat3 ⟨gi - 48, hp⟩ u
    obtain ⟨va, vb, vc⟩ := swapPair_feat3 ⟨gi - 48, hp⟩ v
    unfold betaK3; rw [ua, ub, uc, va, vb, vc]

/-! ### Verified Bitmask Orbit-Reduction Engine -/

/-- Apply a word of `O^-(10,2)` reflections (as `Nat` indices `< 1024`) to `x`. -/
def applyReflWord (w : List Nat) (x : Fin 1024) : Fin 1024 :=
  w.foldl (fun u v => if h : v < 1024 then refl10 ⟨v, h⟩ u else u) x

/-- Apply a word of `symFGen` generator indices to `x`. -/
def applySymWord (w : List Nat) (x : Fin 1024) : Fin 1024 :=
  w.foldl (fun u gi => symFGen gi u) x

/-- Inner member-list verifier for bitmask orbit partitions. -/
def checkOrbitMem (okWord : List Nat → Bool) (applyW : List Nat → Fin 1024 → Fin 1024)
    (r : Fin 1024) (s : Nat) : List (Nat × List Nat) → Option Nat
  | [] => some s
  | (x, w) :: ms =>
    if hx : x < 1024 then
      let bit := 1 <<< x
      if (s &&& bit) == 0 && okWord w && (applyW w ⟨x, hx⟩ == r) then
        checkOrbitMem okWord applyW r (s ||| bit) ms
      else none
    else none

/-- Outer orbit-list verifier for bitmask orbit partitions. -/
def checkOrbitGo (mask : Nat) (okWord : List Nat → Bool) (applyW : List Nat → Fin 1024 → Fin 1024)
    (seen : Nat) : List (Nat × List (Nat × List Nat)) → Bool
  | [] => seen == mask
  | (r, members) :: rest =>
    if hr : r < 1024 then
      match checkOrbitMem okWord applyW ⟨r, hr⟩ seen members with
      | some seen' => checkOrbitGo mask okWord applyW seen' rest
      | none => false
    else false

def checkOrbitPartition (mask : Nat) (okWord : List Nat → Bool)
    (applyW : List Nat → Fin 1024 → Fin 1024)
    (orbs : List (Nat × List (Nat × List Nat))) : Bool :=
  checkOrbitGo mask okWord applyW 0 orbs

private lemma checkOrbitMem_spec {β : Type*} [AddCommMonoid β]
    (okWord : List Nat → Bool) (applyW : List Nat → Fin 1024 → Fin 1024)
    (f : Fin 1024 → β)
    (hinv : ∀ w x, okWord w = true → f x = f (applyW w x))
    (r : Fin 1024) (members : List (Nat × List Nat)) :
    ∀ (s s' : Nat),
      checkOrbitMem okWord applyW r s members = some s' →
      (∀ i : Fin 1024, s.testBit i.val = true → s'.testBit i.val = true) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => s'.testBit i.val && !s.testBit i.val), f i =
        members.length • f r) := by
  induction members with
  | nil =>
    intro s s' h
    simp only [checkOrbitMem, Option.some.injEq] at h
    subst h
    refine ⟨fun _ hi => hi, ?_⟩
    have hemp : (Finset.univ.filter fun i : Fin 1024 => s.testBit i.val && !s.testBit i.val) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty, List.length_nil, zero_nsmul]
  | cons hd tl ih =>
    rcases hd with ⟨x, w⟩
    intro s s' h
    simp only [checkOrbitMem] at h
    split_ifs at h with hx hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hdisj, hok⟩, happ⟩ := hcond
      have hxbit : s.testBit x = false := by
        by_contra hne
        have htrue : s.testBit x = true := Bool.eq_true_of_not_eq_false hne
        have ht : (s &&& (1 <<< x)).testBit x = true := by
          rw [Nat.testBit_and, htrue, Nat.testBit_shiftLeft]; simp
        rw [hdisj, Nat.zero_testBit] at ht
        exact Bool.false_ne_true ht
      obtain ⟨hsub, hsum_tl⟩ := ih (s ||| (1 <<< x)) s' h
      have hor_bit : ∀ i : Fin 1024, (s ||| (1 <<< x)).testBit i.val = (s.testBit i.val || decide (i.val = x)) := by
        intro i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases heq : i.val = x
        · simp [heq]
        · by_cases hle : x ≤ i.val
          · have htb : (1 : Nat).testBit (i.val - x) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
            simp [heq, hle, htb]
          · simp [heq, hle]
      refine ⟨fun i hi => hsub i (by rw [hor_bit, hi]; rfl), ?_⟩
      let A := Finset.univ.filter (fun i : Fin 1024 => s'.testBit i.val && !s.testBit i.val)
      let B := Finset.univ.filter (fun i : Fin 1024 => s'.testBit i.val && !(s ||| (1 <<< x)).testBit i.val)
      have hxNotB : ⟨x, hx⟩ ∉ B := by simp [B, hor_bit]
      have hAB : A = insert ⟨x, hx⟩ B := by
        ext i
        simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, Bool.not_eq_true', hor_bit]
        by_cases hi : i = ⟨x, hx⟩
        · subst hi; simp [hxbit, hsub ⟨x, hx⟩ (by rw [hor_bit ⟨x, hx⟩]; simp)]
        · have hne : i.val ≠ x := fun h => hi (Fin.ext h)
          simp [hi, hne]
      change ∑ i ∈ A, f i = _
      rw [hAB, Finset.sum_insert hxNotB, hsum_tl, hinv w ⟨x, hx⟩ hok, happ, List.length_cons, succ_nsmul, add_comm]

/-- Master bitmask orbit-reduction theorem! Works for BOTH `O^-(10,2)` reflections AND `symFGen`! -/
theorem sum_mask_eq_of_checkOrbits {β : Type*} [AddCommMonoid β]
    (mask : Nat) (okWord : List Nat → Bool) (applyW : List Nat → Fin 1024 → Fin 1024)
    (orbs : List (Nat × List (Nat × List Nat)))
    (f : Fin 1024 → β)
    (hinv : ∀ w x, okWord w = true → f x = f (applyW w x))
    (hcheck : checkOrbitPartition mask okWord applyW orbs = true) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => mask.testBit i.val), f i =
      (orbs.map fun p => if h : p.1 < 1024 then p.2.length • f ⟨p.1, h⟩ else 0).sum := by
  have hgo : ∀ (seen : Nat) (os : List (Nat × List (Nat × List Nat))),
      checkOrbitGo mask okWord applyW seen os = true →
      ∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => mask.testBit i.val && !seen.testBit i.val), f i =
      (os.map fun p => if h : p.1 < 1024 then p.2.length • f ⟨p.1, h⟩ else 0).sum := by
    intro seen os
    induction os generalizing seen with
    | nil =>
      intro h
      simp only [checkOrbitGo, beq_iff_eq] at h
      subst h
      have hemp : (Finset.univ.filter fun i : Fin 1024 => seen.testBit i.val && !seen.testBit i.val) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty, List.map_nil, List.sum_nil]
    | cons hd tl ih =>
      rcases hd with ⟨r, members⟩
      intro h
      simp only [checkOrbitGo] at h
      split_ifs at h with hr
      · cases hmem : checkOrbitMem okWord applyW ⟨r, hr⟩ seen members with
        | none => simp [hmem] at h
        | some seen' =>
          simp only [hmem] at h
          obtain ⟨hsub1, hsum1⟩ := checkOrbitMem_spec okWord applyW f hinv ⟨r, hr⟩ members seen seen' hmem
          have hsum2 := ih seen' h
          have hsub_mask : ∀ (s : Nat) (l : List (Nat × List (Nat × List Nat))),
              checkOrbitGo mask okWord applyW s l = true →
              ∀ i : Fin 1024, s.testBit i.val = true → mask.testBit i.val = true := by
            intro s l
            induction l generalizing s with
            | nil =>
              intro hl i hi; simp only [checkOrbitGo, beq_iff_eq] at hl; rwa [← hl]
            | cons p ps ihp =>
              rcases p with ⟨rp, mp⟩
              intro hl i hi
              simp only [checkOrbitGo] at hl
              split_ifs at hl with hrp
              · cases hm : checkOrbitMem okWord applyW ⟨rp, hrp⟩ s mp with
                | none => simp [hm] at hl
                | some s'' =>
                  simp only [hm] at hl
                  obtain ⟨hinc, _⟩ := checkOrbitMem_spec okWord applyW f hinv ⟨rp, hrp⟩ mp s s'' hm
                  exact ihp s'' hl i (hinc i hi)
          have hsub2 : ∀ i : Fin 1024, seen'.testBit i.val = true → mask.testBit i.val = true :=
            hsub_mask seen' tl h
          let U := Finset.univ.filter (fun i : Fin 1024 => mask.testBit i.val && !seen.testBit i.val)
          let A := Finset.univ.filter (fun i : Fin 1024 => seen'.testBit i.val && !seen.testBit i.val)
          let B := Finset.univ.filter (fun i : Fin 1024 => mask.testBit i.val && !seen'.testBit i.val)
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro i hiA hiB
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.and_eq_true, Bool.not_eq_true'] at hiA hiB
            rw [hiA.1] at hiB; exact Bool.false_ne_true hiB.2.symm
          have hunion : U = A ∪ B := by
            ext i
            simp only [U, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.and_eq_true, Bool.not_eq_true']
            cases hs' : seen'.testBit i.val
            · have hs : seen.testBit i.val = false := by
                cases h : seen.testBit i.val
                · rfl
                · exact False.elim (Bool.false_ne_true (hs'.symm.trans (hsub1 i h)))
              simp [hs]
            · have hm := hsub2 i hs'
              simp [hm]
          change ∑ i ∈ U, f i = _
          rw [hunion, Finset.sum_union hdisj, hsum1, hsum2, List.map_cons, List.sum_cons]
          simp [hr]
  have h0 := hgo 0 orbs hcheck
  simpa [Nat.zero_testBit] using h0

end RamseyK6
