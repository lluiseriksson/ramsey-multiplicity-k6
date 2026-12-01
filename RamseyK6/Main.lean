import RamseyK6.BridgeBase
import RamseyK6.BridgeDelta
import RamseyK6.BridgeDelta6
import RamseyK6.BridgeDelta8
import Mathlib.Tactic

/-!
# New All-Time World Record for the $K_6$ Ramsey Multiplicity Constant $c_6$

This module combines:
1. The finite product-Bernoulli first-moment bound `graphon_isRamseyMultUpperBound`
   (`RamseyK6.FirstMoment`),
2. The exact 6-clique bipartite Eulerian lift identity `cliqueSum_liftedGraphon`
   (`RamseyK6.EulerianLift`),
3. The kernel-verified 1024-block base polynomial `cliqueSum_W1024_plus_compl`
   (`RamseyK6.BridgeBase`), and
4. The kernel-verified bilinear perturbation sums `c4Sum_W1024_plus_compl`,
   `c6Sum_W1024_plus_compl`, and `k24Sum_W1024_plus_compl`
   (`RamseyK6.BridgeDelta`, `RamseyK6.BridgeDelta6`, `RamseyK6.BridgeDelta8`),

to establish the exact 2-variable closed-form polynomial upper bound `Phi6_2048 p d`
for the 2048-block rank-3 Jordan-block bilinear sign-refined graphon `W2048 p d`
and deduce the new all-time world record:

  `c_6 ≤ 289494370849637042598350378209237 / 6403610278647325900800000000000000000`
      `= 0.740687762935249... * 2^{-14} < 0.740687763 * 2^{-14}`,

beating Jacob's 26 Nov 2026 record (`0.740698319066 * 2^{-14}`) on `VO^-(10,2)+F`.
-/

namespace RamseyK6

/-- Exact closed-form 2-variable monochromatic `K_6` density polynomial `Φ_6(W_{2048}(p, d))`. -/
noncomputable def Phi6_2048 (p d : ℝ) : ℝ :=
  ((931698 - 439335 * p + 332640 * p ^ 2 - 48990 * p ^ 3 + 31500 * p ^ 4
    - 8667 * p ^ 5 + 3180 * p ^ 6 - 960 * p ^ 7 + 210 * p ^ 8 - 20 * p ^ 9)
   + (810 - 6075 * p + 4860 * p ^ 2 - 2520 * p ^ 3 + 1080 * p ^ 4 - 180 * p ^ 5) * d ^ 4
   + 120 * (1 - p) ^ 3 * d ^ 6
   + 30 * d ^ 8) / (2 : ℝ) ^ 34

private lemma E2048_bipartite_eq (d : ℝ) (x y : Fin 1024) (h : part10 x = part10 y) :
    E2048 d x y = 0 := by
  unfold E2048
  have hf : inF (xor10 x y) = false := by
    cases hF : inF (xor10 x y)
    · rfl
    · have hp := inF_imp_part10 _ hF
      rw [part10_xor, h, Bool.xor_self] at hp
      exact absurd hp (by decide)
  simp [hf]

private lemma W2048_bounds (p d : ℝ) (h1 : 0 ≤ p - d) (h2 : p + d ≤ 1) (hd : 0 ≤ d)
    (u v : Bool × Fin 1024) : 0 ≤ W2048 p d u v ∧ W2048 p d u v ≤ 1 := by
  unfold W2048 liftedGraphon W1024 E2048 boolSign
  by_cases hF : inF (xor10 u.2 v.2) = true
  · simp only [hF, ↓reduceIte]
    cases u.1 <;> cases v.1 <;>
      cases (if !part10 u.2 then betaK3 u.2 v.2 else betaK3 v.2 u.2) <;>
      simp <;> constructor <;> linarith
  · simp only [hF, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    cases Q10 (xor10 u.2 v.2) <;> simp

/-- Exact closed-form evaluation of `monoPhi 6 (W2048 p d)`. -/
theorem monoPhi_W2048 (p d : ℝ) : monoPhi 6 (W2048 p d) = Phi6_2048 p d := by
  unfold monoPhi cliqueDensity W2048
  have hcard : (Fintype.card (Bool × Fin 1024) : ℝ) = 2048 := by norm_num
  rw [hcard, ← add_div]
  have hcompl : (fun u v : Bool × Fin 1024 => 1 - liftedGraphon (W1024 p) (E2048 d) u v) =
      liftedGraphon (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) := by
    funext u v; exact liftedGraphon_compl (W1024 p) (E2048 d) u v
  rw [hcompl]
  have hR := cliqueSum_liftedGraphon part10 (W1024_symm p) (E2048_symm d) (E2048_bipartite_eq d)
  have hB := cliqueSum_liftedGraphon (W := fun x y => 1 - W1024 p x y) (E := fun x y => -E2048 d x y) part10
    (fun x y => by rw [W1024_symm])
    (fun x y => by rw [E2048_symm])
    (fun x y h => by rw [E2048_bipartite_eq d x y h, neg_zero])
  rw [hR, hB]
  have hsum :
      64 * (cliqueSum 6 (W1024 p) + 45 * c4Sum (W1024 p) (E2048 d) +
            60 * c6Sum (W1024 p) (E2048 d) + 15 * k24Sum (W1024 p) (E2048 d)) +
      64 * (cliqueSum 6 (fun x y => 1 - W1024 p x y) +
            45 * c4Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) +
            60 * c6Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) +
            15 * k24Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y)) =
      64 * ((cliqueSum 6 (W1024 p) + cliqueSum 6 (fun x y => 1 - W1024 p x y)) +
            45 * (c4Sum (W1024 p) (E2048 d) + c4Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y)) +
            60 * (c6Sum (W1024 p) (E2048 d) + c6Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y)) +
            15 * (k24Sum (W1024 p) (E2048 d) + k24Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y))) := by
    ring
  rw [hsum, cliqueSum_W1024_plus_compl p, c4Sum_W1024_plus_compl p d,
      c6Sum_W1024_plus_compl p d, k24Sum_W1024_plus_compl p d]
  unfold Phi6_2048
  ring

/-- Master two-parameter polynomial upper bound for the `K_6` Ramsey multiplicity constant `c_6`. -/
theorem ramsey_k6_vo10_bilinear_poly (p d : ℝ) (h1 : 0 ≤ p - d) (h2 : p + d ≤ 1) (hd : 0 ≤ d) :
    IsRamseyMultUpperBound 6 (Phi6_2048 p d) := by
  rw [← monoPhi_W2048 p d]
  exact graphon_isRamseyMultUpperBound (by norm_num) 6 (W2048 p d)
    (W2048_bounds p d h1 h2 hd) (W2048_symm p d)

/-- Exact rational all-time world record for `c_6` at `(p, d) = (1129/1575, 446/1575)`:
`c_6 ≤ 289494370849637042598350378209237 / 6403610278647325900800000000000000000`
(`= 0.740687762935249... * 2^{-14}`). -/
theorem ramsey_k6_world_record_exact :
    IsRamseyMultUpperBound 6
      (289494370849637042598350378209237 / 6403610278647325900800000000000000000 : ℝ) := by
  have h := ramsey_k6_vo10_bilinear_poly (1129 / 1575) (446 / 1575)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : Phi6_2048 (1129 / 1575) (446 / 1575) =
      289494370849637042598350378209237 / 6403610278647325900800000000000000000 := by
    unfold Phi6_2048; norm_num
  rwa [heq] at h

/-- Clean decimal world record for `c_6`: `c_6 ≤ 0.740687763 * 2^{-14}`
(improving Jacob's 26 Nov 2026 record `0.740698319066 * 2^{-14}`). -/
theorem ramsey_k6_world_record :
    IsRamseyMultUpperBound 6 (740687763 / 1000000000 * (1 / 2 ^ 14 : ℝ)) :=
  ramsey_k6_world_record_exact.mono (by norm_num)

/-- Clean dyadic 3-value graphon record at `(p, d) = (367/512, 145/512)`:
`c_6 ≤ 0.740687764 * 2^{-14}`. -/
theorem ramsey_k6_dyadic_record :
    IsRamseyMultUpperBound 6 (740687764 / 1000000000 * (1 / 2 ^ 14 : ℝ)) := by
  have h := ramsey_k6_vo10_bilinear_poly (367 / 512) (145 / 512)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.mono (by unfold Phi6_2048; norm_num)

end RamseyK6
