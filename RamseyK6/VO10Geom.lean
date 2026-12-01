import RamseyK6.EulerianLift
import RamseyK6.BitMask1024
import Mathlib.Tactic

/-!
# Geometry of `VO^-(10,2) + F` and the Rank-3 Jordan-Block Bilinear Form `K_3`

Defines:
- `xor10`, `Q10`, `B10`, `inF`, `W1024 p` on `Fin 1024 ≃ F_2^10`,
- `part10`, `featA`, `featB`, `featC`, `betaK3`, `E2048 d`, `W2048 p d` on `Bool × Fin 1024`,
- exact algebraic proofs of `Q10_xor`, `B10_xor_left`, `B10_symm`, `inF_imp_Q10`,
- exact symmetries (`refl10`, `swapPair`, `flipPair`, `swap256`),
- fast verified 1024-bit adjacency masks (`blueMask`, `redAllMask`, `fMask`, `redNoFMask`, `blueAllMask`),
- the general finite orbit-reduction lemma `sum_fin_eq_of_cert`.
-/

namespace RamseyK6

set_option exponentiation.threshold 2048

open Finset BigOperators

/-- Bit extraction on `Fin 1024`. -/
@[inline] def bit10 (z : Fin 1024) (i : Nat) : Bool := z.val.testBit i

/-- Bitwise XOR on `Fin 1024` (vector addition in `F_2^10`). -/
def xor10 (x y : Fin 1024) : Fin 1024 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 10) x.isLt y.isLt⟩

lemma xor10_comm (x y : Fin 1024) : xor10 x y = xor10 y x := by
  ext; exact Nat.xor_comm x.val y.val

lemma xor10_assoc (x y z : Fin 1024) : xor10 (xor10 x y) z = xor10 x (xor10 y z) := by
  ext; exact Nat.xor_assoc x.val y.val z.val

lemma xor10_self (x : Fin 1024) : xor10 x x = 0 := by
  ext; exact Nat.xor_self x.val

lemma xor10_zero (x : Fin 1024) : xor10 x 0 = x := by
  ext; exact Nat.xor_zero x.val

lemma zero_xor10 (x : Fin 1024) : xor10 0 x = x := by
  ext; exact Nat.zero_xor x.val

lemma xor10_cancel_left (x y : Fin 1024) : xor10 x (xor10 x y) = y := by
  rw [← xor10_assoc, xor10_self, zero_xor10]

lemma bit10_xor10 (x y : Fin 1024) (i : Nat) :
    bit10 (xor10 x y) i = xor (bit10 x i) (bit10 y i) := by
  unfold bit10 xor10
  simp [Nat.testBit_xor]

/-- Elliptic quadratic form `Q : F_2^10 → F_2` of type `O^-(10,2)`. -/
def Q10 (z : Fin 1024) : Bool :=
  xor (bit10 z 0 && bit10 z 1)
  (xor (bit10 z 2 && bit10 z 3)
  (xor (bit10 z 4 && bit10 z 5)
  (xor (bit10 z 6 && bit10 z 7)
       (bit10 z 8 || bit10 z 9))))

/-- Symplectic polar form `B(x, y) = Q(x ⊕ y) ⊕ Q(x) ⊕ Q(y)` on `F_2^10`. -/
def B10 (x y : Fin 1024) : Bool :=
  xor ((bit10 x 0 && bit10 y 1) != (bit10 x 1 && bit10 y 0))
  (xor ((bit10 x 2 && bit10 y 3) != (bit10 x 3 && bit10 y 2))
  (xor ((bit10 x 4 && bit10 y 5) != (bit10 x 5 && bit10 y 4))
  (xor ((bit10 x 6 && bit10 y 7) != (bit10 x 7 && bit10 y 6))
       ((bit10 x 8 && bit10 y 9) != (bit10 x 9 && bit10 y 8)))))

/-- Helper: 4-Bool algebraic identities for quadratic/bilinear pairs. -/
private lemma bool_pair_and (a1 a2 b1 b2 : Bool) :
    (xor a1 b1 && xor a2 b2) =
      xor (a1 && a2) (xor (b1 && b2) ((a1 && b2) != (a2 && b1))) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma bool_pair_or (a1 a2 b1 b2 : Bool) :
    (xor a1 b1 || xor a2 b2) =
      xor (a1 || a2) (xor (b1 || b2) ((a1 && b2) != (a2 && b1))) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma bool_pair_lin (a1 a2 b1 b2 c1 c2 : Bool) :
    ((xor a1 b1 && c2) != (xor a2 b2 && c1)) =
      xor ((a1 && c2) != (a2 && c1)) ((b1 && c2) != (b2 && c1)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

lemma Q10_zero : Q10 0 = false := by decide

lemma B10_symm (x y : Fin 1024) : B10 x y = B10 y x := by
  unfold B10
  have h : ∀ a b c d : Bool, ((a && d) != (b && c)) = ((c && b) != (d && a)) := by decide
  rw [h (bit10 x 0) (bit10 x 1) (bit10 y 0) (bit10 y 1),
      h (bit10 x 2) (bit10 x 3) (bit10 y 2) (bit10 y 3),
      h (bit10 x 4) (bit10 x 5) (bit10 y 4) (bit10 y 5),
      h (bit10 x 6) (bit10 x 7) (bit10 y 6) (bit10 y 7),
      h (bit10 x 8) (bit10 x 9) (bit10 y 8) (bit10 y 9)]

lemma B10_self (x : Fin 1024) : B10 x x = false := by
  unfold B10
  have h : ∀ a b : Bool, ((a && b) != (b && a)) = false := by decide
  simp [h]

lemma B10_zero_left (y : Fin 1024) : B10 0 y = false := by
  unfold B10 bit10; simp

lemma B10_xor_left (x y z : Fin 1024) : B10 (xor10 x y) z = xor (B10 x z) (B10 y z) := by
  unfold B10
  simp only [bit10_xor10, bool_pair_lin]
  have h : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Bool,
      xor (xor a1 b1) (xor (xor a2 b2) (xor (xor a3 b3) (xor (xor a4 b4) (xor a5 b5)))) =
      xor (xor a1 (xor a2 (xor a3 (xor a4 a5)))) (xor b1 (xor b2 (xor b3 (xor b4 b5)))) := by
    intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  exact h _ _ _ _ _ _ _ _ _ _

lemma Q10_xor (x y : Fin 1024) : Q10 (xor10 x y) = xor (xor (Q10 x) (Q10 y)) (B10 x y) := by
  unfold Q10 B10
  simp only [bit10_xor10, bool_pair_and, bool_pair_or]
  generalize (bit10 x 0 && bit10 x 1) = a1
  generalize (bit10 y 0 && bit10 y 1) = b1
  generalize ((bit10 x 0 && bit10 y 1) != (bit10 x 1 && bit10 y 0)) = c1
  generalize (bit10 x 2 && bit10 x 3) = a2
  generalize (bit10 y 2 && bit10 y 3) = b2
  generalize ((bit10 x 2 && bit10 y 3) != (bit10 x 3 && bit10 y 2)) = c2
  generalize (bit10 x 4 && bit10 x 5) = a3
  generalize (bit10 y 4 && bit10 y 5) = b3
  generalize ((bit10 x 4 && bit10 y 5) != (bit10 x 5 && bit10 y 4)) = c3
  generalize (bit10 x 6 && bit10 x 7) = a4
  generalize (bit10 y 6 && bit10 y 7) = b4
  generalize ((bit10 x 6 && bit10 y 7) != (bit10 x 7 && bit10 y 6)) = c4
  generalize (bit10 x 8 || bit10 x 9) = a5
  generalize (bit10 y 8 || bit10 y 9) = b5
  generalize ((bit10 x 8 && bit10 y 9) != (bit10 x 9 && bit10 y 8)) = c5
  have h1 : ∀ u1 v1 w1 u2 v2 w2 : Bool,
      xor (xor u1 (xor v1 w1)) (xor u2 (xor v2 w2)) =
      xor (xor u1 u2) (xor (xor v1 v2) (xor w1 w2)) := by decide
  rw [h1 a4 b4 c4 a5 b5 c5, h1 a3 b3 c3, h1 a2 b2 c2, h1 a1 b1 c1]
  have h2 : ∀ u v w : Bool, xor u (xor v w) = xor (xor u v) w := by decide
  exact h2 _ _ _

/-- The 32-element bipartite cut `F ⊂ {z : Q10 z = true}` of Jacob's `VO^-(10,2) + F` construction. -/
def inF (z : Fin 1024) : Bool :=
  let e0 := bit10 z 0 == bit10 z 1
  let e1 := bit10 z 2 == bit10 z 3
  let e2 := bit10 z 4 == bit10 z 5
  let e3 := bit10 z 6 == bit10 z 7
  let n2odd := xor (bit10 z 0 && bit10 z 1) (xor (bit10 z 2 && bit10 z 3)
               (xor (bit10 z 4 && bit10 z 5) (bit10 z 6 && bit10 z 7)))
  (bit10 z 8 && e0 && e1 && e2 && e3 && !n2odd) ||
  (!bit10 z 8 && bit10 z 9 && !e0 && !e1 && !e2 && !e3)

lemma inF_zero : inF 0 = false := by decide

lemma inF_imp_Q10 (z : Fin 1024) (h : inF z = true) : Q10 z = true := by
  unfold inF at h
  unfold Q10
  revert h
  generalize bit10 z 0 = b0; generalize bit10 z 1 = b1
  generalize bit10 z 2 = b2; generalize bit10 z 3 = b3
  generalize bit10 z 4 = b4; generalize bit10 z 5 = b5
  generalize bit10 z 6 = b6; generalize bit10 z 7 = b7
  generalize bit10 z 8 = b8; generalize bit10 z 9 = b9
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
  cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide

/-- Bipartition `part10 : Fin 1024 → Bool` with `part10 x = x_0 ⊕ x_1 ⊕ x_8`. Every `z ∈ F` has `part10 z = true`. -/
def part10 (z : Fin 1024) : Bool :=
  xor (bit10 z 0) (xor (bit10 z 1) (bit10 z 8))

lemma part10_xor (x y : Fin 1024) : part10 (xor10 x y) = xor (part10 x) (part10 y) := by
  unfold part10
  simp only [bit10_xor10]
  generalize bit10 x 0 = a0; generalize bit10 x 1 = a1; generalize bit10 x 8 = a8
  generalize bit10 y 0 = b0; generalize bit10 y 1 = b1; generalize bit10 y 8 = b8
  cases a0 <;> cases a1 <;> cases a8 <;> cases b0 <;> cases b1 <;> cases b8 <;> rfl

lemma inF_imp_part10 (z : Fin 1024) (h : inF z = true) : part10 z = true := by
  unfold inF at h; unfold part10; revert h
  generalize bit10 z 0 = b0; generalize bit10 z 1 = b1
  generalize bit10 z 2 = b2; generalize bit10 z 3 = b3
  generalize bit10 z 4 = b4; generalize bit10 z 5 = b5
  generalize bit10 z 6 = b6; generalize bit10 z 7 = b7
  generalize bit10 z 8 = b8; generalize bit10 z 9 = b9
  cases b0 <;> cases b1 <;> cases b8 <;> simp_all

lemma inF_imp_part10_ne (x y : Fin 1024) (h : inF (xor10 x y) = true) : part10 x ≠ part10 y := by
  have hp := inF_imp_part10 (xor10 x y) h
  rw [part10_xor] at hp
  intro heq; rw [heq, Bool.xor_self] at hp; exact Bool.false_ne_true hp

/-- Explicit 32-element list of `F`. -/
def FList : List (Fin 1024) :=
  [256, 271, 307, 316, 451, 460, 496, 511,
   597, 598, 601, 602, 613, 614, 617, 618,
   661, 662, 665, 666, 677, 678, 681, 682,
   768, 783, 819, 828, 963, 972, 1008, 1023]

lemma FList_nodup : FList.Nodup := by decide
lemma FList_length : FList.length = 32 := by decide
lemma mem_FList_iff (z : Fin 1024) : z ∈ FList ↔ inF z = true := by
  have h := forall_fin1024 (fun i => decide (i ∈ FList) == inF i) (by decide) z
  have heq : decide (z ∈ FList) = inF z := beq_iff_eq.mp h
  rw [← heq, decide_eq_true_eq]

/-- Base 1024-block step graphon `W_{1024}(p)` of `VO^-(10,2) + F`. -/
def W1024 (p : ℝ) (x y : Fin 1024) : ℝ :=
  if inF (xor10 x y) then p else if Q10 (xor10 x y) then 1 else 0

lemma W1024_symm (p : ℝ) (x y : Fin 1024) : W1024 p x y = W1024 p y x := by
  unfold W1024; rw [xor10_comm]

lemma W1024_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin 1024) :
    0 ≤ W1024 p x y ∧ W1024 p x y ≤ 1 := by
  unfold W1024; split_ifs <;> constructor <;> linarith

/-- The 3 single-bit linear functionals `(A, B, C)` defining the rank-3 Jordan-block bilinear form `K_3`. -/
@[inline] def featA (z : Fin 1024) : Bool :=
  xor (bit10 z 1) (xor (bit10 z 3) (xor (bit10 z 5) (bit10 z 7)))
@[inline] def featB (z : Fin 1024) : Bool := bit10 z 8
@[inline] def featC (z : Fin 1024) : Bool := bit10 z 9

/-- Upper-bidiagonal rank-3 Jordan-block bilinear form `betaK3 x y = (A,B,C)_x K_3 (A,B,C)_y^T (mod 2)`. -/
def betaK3 (x y : Fin 1024) : Bool :=
  xor (featA x && featA y)
  (xor (featA x && featB y)
  (xor (featB x && featB y)
  (xor (featB x && featC y)
       (featC x && featC y))))

/-- Symmetric bipartite sign perturbation `E2048 d` on `Fin 1024`, oriented `L → R` (where `L = {part10 = false}`). -/
def E2048 (d : ℝ) (x y : Fin 1024) : ℝ :=
  if inF (xor10 x y) then
    let b := if !part10 x then betaK3 x y else betaK3 y x
    if b then -d else d
  else 0

lemma E2048_symm (d : ℝ) (x y : Fin 1024) : E2048 d x y = E2048 d y x := by
  unfold E2048
  rw [xor10_comm]
  by_cases hF : inF (xor10 y x) = true
  · have hne : part10 y ≠ part10 x := inF_imp_part10_ne y x hF
    rw [if_pos hF, if_pos hF]
    cases hx : part10 x <;> cases hy : part10 y
    · exact False.elim (hne (hy.trans hx.symm))
    · simp
    · simp
    · exact False.elim (hne (hy.trans hx.symm))
  · rw [if_neg hF, if_neg hF]

lemma E2048_bip (d : ℝ) (x y : Fin 1024) (h : part10 x = part10 y) : E2048 d x y = 0 := by
  unfold E2048
  by_cases hF : inF (xor10 x y) = true
  · exact False.elim (inF_imp_part10_ne x y hF h)
  · rw [if_neg hF]

/-- The new 2048-block step graphon `W_{2048}(p, d)` on `Bool × Fin 1024`. -/
def W2048 (p d : ℝ) : (Bool × Fin 1024) → (Bool × Fin 1024) → ℝ :=
  liftedGraphon (W1024 p) (E2048 d)

lemma W2048_symm (p d : ℝ) (u v : Bool × Fin 1024) : W2048 p d u v = W2048 p d v u :=
  liftedGraphon_symm (W1024_symm p) (E2048_symm d) u v

lemma W2048_unit {p d : ℝ} (h1 : 0 ≤ p - d) (h2 : p + d ≤ 1) (hd : 0 ≤ d) (u v : Bool × Fin 1024) :
    0 ≤ W2048 p d u v ∧ W2048 p d u v ≤ 1 := by
  unfold W2048 liftedGraphon boolSign W1024 E2048
  dsimp only
  split_ifs <;> constructor <;> linarith

/-- Linear orthogonal reflection `refl10 w x = x ⊕ B(x, w) · w` along an anisotropic vector `w` (`Q10 w = true`). -/
def refl10 (w x : Fin 1024) : Fin 1024 :=
  if B10 x w then xor10 x w else x

lemma refl10_linear (w x y : Fin 1024) : refl10 w (xor10 x y) = xor10 (refl10 w x) (refl10 w y) := by
  unfold refl10
  rw [B10_xor_left]
  cases hx : B10 x w <;> cases hy : B10 y w <;> simp
  · rw [xor10_assoc]
  · rw [xor10_comm x y, xor10_assoc, xor10_comm y (xor10 x w)]
  · rw [xor10_assoc, xor10_comm w (xor10 y w), xor10_assoc, xor10_self, xor10_zero]

lemma refl10_invol (w : Fin 1024) (x : Fin 1024) : refl10 w (refl10 w x) = x := by
  unfold refl10
  by_cases h : B10 x w = true
  · simp [h, B10_xor_left, B10_self, xor10_assoc, xor10_self, xor10_zero]
  · simp [h]

lemma refl10_Q10 (w : Fin 1024) (hw : Q10 w = true) (x : Fin 1024) : Q10 (refl10 w x) = Q10 x := by
  unfold refl10
  by_cases h : B10 x w = true
  · simp [h, Q10_xor, hw]
  · simp [h]

/-- Pair swap `swapPair p` swaps coordinate pairs `(2p, 2p+1) ↔ (2p+2, 2p+3)` for `p ∈ {0, 1, 2}`. -/
def swapPair (p : Nat) (x : Fin 1024) : Fin 1024 :=
  let a := (x.val >>> (2 * p)) &&& 3
  let b := (x.val >>> (2 * p + 2)) &&& 3
  let cleared := x.val &&& (mask1024 ^^^ (3 <<< (2 * p)) ^^^ (3 <<< (2 * p + 2)))
  let v := cleared ||| (b <<< (2 * p)) ||| (a <<< (2 * p + 2))
  ⟨v % 1024, Nat.mod_lt _ (by norm_num)⟩

/-- Pair flip `flipPair p` swaps bits `2p ↔ 2p+1` for `p ∈ {0, 1, 2, 3}`. -/
def flipPair (p : Nat) (x : Fin 1024) : Fin 1024 :=
  let b0 := (x.val >>> (2 * p)) &&& 1
  let b1 := (x.val >>> (2 * p + 1)) &&& 1
  let cleared := x.val &&& (mask1024 ^^^ (3 <<< (2 * p)))
  let v := cleared ||| (b0 <<< (2 * p + 1)) ||| (b1 <<< (2 * p))
  ⟨v % 1024, Nat.mod_lt _ (by norm_num)⟩

/-! ### Verified On-the-Fly 1024-bit Adjacency Masks -/

/-- Base mask of `{y : Q10 y = false}` (explicit hexadecimal literal). -/
def maskQ0 : Nat := 0x7888877787778777877778887888788887777888788878888777788878887888788887778777877787777888788878888777788878887888877778887888788878888777877787778777788878887888877778887888788887777888788878888777788878887888788887778777877778888777877787777888877787778777
def maskB0 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
def maskB1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def maskB2 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def maskB3 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def maskB4 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def maskB5 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
def maskB6 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
def maskB7 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
def maskB8 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def maskB9 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000

/-- Linear mask whose bit `y` is `B10 x y`, computed in at most 10 GMP `Nat.xor` ops! -/
def maskBOf (x : Fin 1024) : Nat :=
  let m := if bit10 x 0 then maskB0 else 0
  let m := if bit10 x 1 then m ^^^ maskB1 else m
  let m := if bit10 x 2 then m ^^^ maskB2 else m
  let m := if bit10 x 3 then m ^^^ maskB3 else m
  let m := if bit10 x 4 then m ^^^ maskB4 else m
  let m := if bit10 x 5 then m ^^^ maskB5 else m
  let m := if bit10 x 6 then m ^^^ maskB6 else m
  let m := if bit10 x 7 then m ^^^ maskB7 else m
  let m := if bit10 x 8 then m ^^^ maskB8 else m
  if bit10 x 9 then m ^^^ maskB9 else m

/-- 1024-bit mask of `{y : Q10 (xor10 x y) = false}`. -/
def blueMask (x : Fin 1024) : Nat :=
  maskQ0 ^^^ maskBOf x ^^^ (if Q10 x then mask1024 else 0)

/-- 1024-bit mask of `{y : Q10 (xor10 x y) = true}`. -/
def redAllMask (x : Fin 1024) : Nat :=
  mask1024 ^^^ blueMask x

/-- 1024-bit mask of `{y : inF (xor10 x y) = true}`. -/
def fMask (x : Fin 1024) : Nat :=
  FList.foldl (fun acc f => acc ||| (1 <<< (x.val ^^^ f.val))) 0

/-- 1024-bit mask of `{y : Q10 (xor10 x y) = true ∧ inF (xor10 x y) = false}`. -/
def redNoFMask (x : Fin 1024) : Nat :=
  redAllMask x ^^^ fMask x

/-- 1024-bit mask of `{y : Q10 (xor10 x y) = false ∨ inF (xor10 x y) = true}`. -/
def blueAllMask (x : Fin 1024) : Nat :=
  blueMask x ||| fMask x

lemma maskQ0_lt : maskQ0 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB0_lt : maskB0 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB1_lt : maskB1 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB2_lt : maskB2 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB3_lt : maskB3 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB4_lt : maskB4 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB5_lt : maskB5 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB6_lt : maskB6 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB7_lt : maskB7 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB8_lt : maskB8 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma maskB9_lt : maskB9 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl

lemma testBit_maskQ0 : ∀ y : Fin 1024, maskQ0.testBit y.val = !Q10 y := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskQ0.testBit i.val == !Q10 i) (by decide) y)
lemma testBit_maskB0 : ∀ y : Fin 1024, maskB0.testBit y.val = bit10 y 1 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB0.testBit i.val == bit10 i 1) (by decide) y)
lemma testBit_maskB1 : ∀ y : Fin 1024, maskB1.testBit y.val = bit10 y 0 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB1.testBit i.val == bit10 i 0) (by decide) y)
lemma testBit_maskB2 : ∀ y : Fin 1024, maskB2.testBit y.val = bit10 y 3 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB2.testBit i.val == bit10 i 3) (by decide) y)
lemma testBit_maskB3 : ∀ y : Fin 1024, maskB3.testBit y.val = bit10 y 2 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB3.testBit i.val == bit10 i 2) (by decide) y)
lemma testBit_maskB4 : ∀ y : Fin 1024, maskB4.testBit y.val = bit10 y 5 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB4.testBit i.val == bit10 i 5) (by decide) y)
lemma testBit_maskB5 : ∀ y : Fin 1024, maskB5.testBit y.val = bit10 y 4 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB5.testBit i.val == bit10 i 4) (by decide) y)
lemma testBit_maskB6 : ∀ y : Fin 1024, maskB6.testBit y.val = bit10 y 7 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB6.testBit i.val == bit10 i 7) (by decide) y)
lemma testBit_maskB7 : ∀ y : Fin 1024, maskB7.testBit y.val = bit10 y 6 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB7.testBit i.val == bit10 i 6) (by decide) y)
lemma testBit_maskB8 : ∀ y : Fin 1024, maskB8.testBit y.val = bit10 y 9 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB8.testBit i.val == bit10 i 9) (by decide) y)
lemma testBit_maskB9 : ∀ y : Fin 1024, maskB9.testBit y.val = bit10 y 8 := fun y =>
  beq_iff_eq.mp (forall_fin1024 (fun i => maskB9.testBit i.val == bit10 i 8) (by decide) y)
lemma testBit_mask1024 : ∀ y : Fin 1024, mask1024.testBit y.val = true := fun y =>
  forall_fin1024 (fun i => mask1024.testBit i.val) (by decide) y

lemma testBit_maskBOf (x y : Fin 1024) : (maskBOf x).testBit y.val = B10 x y := by
  unfold maskBOf B10
  have hstep : ∀ (b : Bool) (m k : Nat),
      (if b then m ^^^ k else m).testBit y.val = xor (m.testBit y.val) (b && k.testBit y.val) := by
    intro b m k; cases b <;> simp [Nat.testBit_xor]
  have h0 : (if bit10 x 0 then maskB0 else 0).testBit y.val = (bit10 x 0 && bit10 y 1) := by
    cases bit10 x 0 <;> simp [testBit_maskB0]
  simp only [hstep, h0, testBit_maskB1, testBit_maskB2, testBit_maskB3, testBit_maskB4,
    testBit_maskB5, testBit_maskB6, testBit_maskB7, testBit_maskB8, testBit_maskB9]
  generalize (bit10 x 0 && bit10 y 1) = c0; generalize (bit10 x 1 && bit10 y 0) = c1
  generalize (bit10 x 2 && bit10 y 3) = c2; generalize (bit10 x 3 && bit10 y 2) = c3
  generalize (bit10 x 4 && bit10 y 5) = c4; generalize (bit10 x 5 && bit10 y 4) = c5
  generalize (bit10 x 6 && bit10 y 7) = c6; generalize (bit10 x 7 && bit10 y 6) = c7
  generalize (bit10 x 8 && bit10 y 9) = c8; generalize (bit10 x 9 && bit10 y 8) = c9
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
  cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> cases c9 <;> rfl

lemma testBit_blueMask (x y : Fin 1024) : (blueMask x).testBit y.val = !Q10 (xor10 x y) := by
  unfold blueMask
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_maskQ0, testBit_maskBOf, Q10_xor]
  cases Q10 x <;> cases Q10 y <;> cases B10 x y <;> simp [testBit_mask1024]

lemma testBit_redAllMask (x y : Fin 1024) : (redAllMask x).testBit y.val = Q10 (xor10 x y) := by
  unfold redAllMask
  rw [Nat.testBit_xor, testBit_mask1024, testBit_blueMask]
  cases Q10 (xor10 x y) <;> rfl

lemma testBit_fMask (x y : Fin 1024) : (fMask x).testBit y.val = inF (xor10 x y) := by
  unfold fMask
  have hfold : ∀ (l : List (Fin 1024)) (acc : Nat),
      (l.foldl (fun a f => a ||| (1 <<< (x.val ^^^ f.val))) acc).testBit y.val =
      (acc.testBit y.val || (xor10 x y ∈ l)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons f tl ih =>
      intro acc
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hbit : (decide (x.val ^^^ f.val ≤ y.val) && (1 : Nat).testBit (y.val - (x.val ^^^ f.val))) =
          decide (xor10 x y = f) := by
        have hiff : (x.val ^^^ f.val = y.val) ↔ (xor10 x y = f) := by
          constructor
          · intro h; ext; calc (xor10 x y).val = x.val ^^^ y.val := rfl
              _ = x.val ^^^ (x.val ^^^ f.val) := by rw [← h]
              _ = f.val := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          · intro h; rw [← h]; change x.val ^^^ (x.val ^^^ y.val) = y.val
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        by_cases heq : x.val ^^^ f.val = y.val
        · simp [heq, hiff.mp heq]
        · by_cases hle : x.val ^^^ f.val ≤ y.val
          · have htb : (1 : Nat).testBit (y.val - (x.val ^^^ f.val)) = false := by
              rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
            simp [hle, htb, show xor10 x y ≠ f from fun h => heq (hiff.mpr h)]
          · simp [hle, show xor10 x y ≠ f from fun h => heq (hiff.mpr h)]
      rw [hbit]
      simp [Bool.or_assoc, List.mem_cons]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  cases h : inF (xor10 x y)
  · simp [mem_FList_iff, h]
  · simp [mem_FList_iff, h]

lemma testBit_redNoFMask (x y : Fin 1024) :
    (redNoFMask x).testBit y.val = (Q10 (xor10 x y) && !inF (xor10 x y)) := by
  unfold redNoFMask
  rw [Nat.testBit_xor, testBit_redAllMask, testBit_fMask]
  by_cases hF : inF (xor10 x y) = true
  · simp [hF, inF_imp_Q10 _ hF]
  · simp [hF]

lemma testBit_blueAllMask (x y : Fin 1024) :
    (blueAllMask x).testBit y.val = (!Q10 (xor10 x y) || inF (xor10 x y)) := by
  unfold blueAllMask
  rw [Nat.testBit_or, testBit_blueMask, testBit_fMask]

lemma blueMask_lt (x : Fin 1024) : blueMask x < 2 ^ 1024 := by
  unfold blueMask
  have h1 : maskBOf x < 2 ^ 1024 := by
    unfold maskBOf
    have hstep : ∀ (b : Bool) (m k : Nat), m < 2 ^ 1024 → k < 2 ^ 1024 → (if b then m ^^^ k else m) < 2 ^ 1024 := by
      intro b m k hm hk; cases b
      · exact hm
      · exact Nat.xor_lt_two_pow hm hk
    apply hstep _ _ _ _ maskB9_lt; apply hstep _ _ _ _ maskB8_lt
    apply hstep _ _ _ _ maskB7_lt; apply hstep _ _ _ _ maskB6_lt
    apply hstep _ _ _ _ maskB5_lt; apply hstep _ _ _ _ maskB4_lt
    apply hstep _ _ _ _ maskB3_lt; apply hstep _ _ _ _ maskB2_lt
    apply hstep _ _ _ _ maskB1_lt
    cases bit10 x 0
    · exact Nat.two_pow_pos 1024
    · exact maskB0_lt
  have h2 : (if Q10 x then mask1024 else 0) < 2 ^ 1024 := by
    cases Q10 x
    · exact Nat.two_pow_pos 1024
    · exact mask1024_lt
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow maskQ0_lt h1) h2

lemma redAllMask_lt (x : Fin 1024) : redAllMask x < 2 ^ 1024 :=
  Nat.xor_lt_two_pow mask1024_lt (blueMask_lt x)

lemma fMask_lt (x : Fin 1024) : fMask x < 2 ^ 1024 := by
  unfold fMask
  have hfold : ∀ (l : List (Fin 1024)) (acc : Nat), acc < 2 ^ 1024 →
      l.foldl (fun a f => a ||| (1 <<< (x.val ^^^ f.val))) acc < 2 ^ 1024 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons f tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      have hlt : 1 <<< (x.val ^^^ f.val) < 2 ^ 1024 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.xor_lt_two_pow (n := 10) x.isLt f.isLt)
      exact Nat.or_lt_two_pow hacc hlt
  exact hfold FList 0 (Nat.two_pow_pos 1024)

lemma redNoFMask_lt (x : Fin 1024) : redNoFMask x < 2 ^ 1024 :=
  Nat.xor_lt_two_pow (redAllMask_lt x) (fMask_lt x)

lemma blueAllMask_lt (x : Fin 1024) : blueAllMask x < 2 ^ 1024 :=
  Nat.or_lt_two_pow (blueMask_lt x) (fMask_lt x)

/-! ### General Orbit-Reduction Lemma for Finite Sets -/

/-- If `S : Finset α`, `f : α → β` (with `AddCommMonoid β`), `reps : List (α × ℕ)`, and every `x ∈ S`
is mapped to a representative `repOf x` with `f x = f (repOf x)` such that the count of `x ∈ S`
having `repOf x = r` matches `m` in `reps` (with distinct keys in `reps` covering all `repOf x`),
then `∑ x ∈ S, f x = (reps.map fun (r, m) => m • f r).sum`. -/
lemma sum_eq_of_repMap {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (f : α → β) (repOf : α → α) (reps : List (α × ℕ))
    (hinv : ∀ x ∈ S, f x = f (repOf x))
    (hnodup : (reps.map Prod.fst).Nodup)
    (hcov : ∀ x ∈ S, repOf x ∈ reps.map Prod.fst)
    (hcnt : ∀ p ∈ reps, (S.filter fun x => repOf x = p.1).card = p.2) :
    ∑ x ∈ S, f x = (reps.map fun p => p.2 • f p.1).sum := by
  have h1 : ∑ x ∈ S, f x = ∑ x ∈ S, f (repOf x) := Finset.sum_congr rfl hinv
  rw [h1]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := S) (t := (reps.map Prod.fst).toFinset)
    (g := repOf) (fun x hx => List.mem_toFinset.mpr (hcov x hx)) (fun x => f (repOf x))).symm
  rw [hfib]
  have hinner : ∀ r ∈ (reps.map Prod.fst).toFinset,
      (∑ x ∈ S.filter (fun x => repOf x = r), f (repOf x)) =
      (S.filter (fun x => repOf x = r)).card • f r := by
    intro r _
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const]
  rw [Finset.sum_congr rfl hinner, List.sum_toFinset _ hnodup]
  -- Now compare `((reps.map Prod.fst).map fun r => (S.filter ...).card • f r).sum` with `(reps.map fun p => p.2 • f p.1).sum`
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p hp => by simp [hcnt p hp]

end RamseyK6
