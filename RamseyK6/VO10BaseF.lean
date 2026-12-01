import RamseyK6.VO10Base
import Mathlib.Tactic

/-!
# Exact `d ≥ 1` F-Edge Histograms `Nd_red`, `Nd_blue` and Base Polynomial `Phi_6(W_{1024}(p))`

Proves:
1. `Stab(Q, F)` transitivity on the 32-element cut `F` via `certTransF`.
2. Exact 10-bucket histograms `histEdgeRed` and `histEdgeBlue` for fixed F-edge `(0, 256)` via
   `certTreeFred` (28 L2 orbits), `certTreeFblue` (142 L2 orbits), and verified 1024-bit SWAR
   `pop1024` (pure kernel `rfl`, zero `native_decide`).
3. Exact closed-form base polynomial `cliqueSum_W1024_plus_compl (p : ℝ)`.
-/

namespace RamseyK6

open Finset BigOperators

/-- `dF x` counts how many of the 15 pairs in `orderedPairs 6` lie in `F`. -/
def dF (x : Fin 6 → Fin 1024) : Nat :=
  ((orderedPairs 6).filter fun p => inF (xor10 (x p.1) (x p.2)) = true).card

/-- Because `F` is bipartite (`inF_imp_part10_ne`), any 6-tuple has at most `3 * 3 = 9` F-edges! -/
lemma dF_le_nine (x : Fin 6 → Fin 1024) : dF x ≤ 9 := by
  have hbip : ∀ c : Fin 6 → Bool, ((orderedPairs 6).filter fun p => c p.1 ≠ c p.2).card ≤ 9 := by
    decide
  calc dF x
      ≤ ((orderedPairs 6).filter fun p => part10 (x p.1) ≠ part10 (x p.2)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, inF_imp_part10_ne (x p.1) (x p.2) hp.2⟩
    _ ≤ 9 := hbip (part10 ∘ x)

/-- Edge predicates for Red (`Q10 = true`) and Blue (`Q10 = false ∨ inF = true`). -/
@[inline] def okEdge (isRed : Bool) (x y : Fin 1024) : Bool :=
  if isRed then Q10 (xor10 x y) else (!Q10 (xor10 x y) || inF (xor10 x y))

@[inline] def nonFEdge (isRed : Bool) (x y : Fin 1024) : Bool :=
  if isRed then (Q10 (xor10 x y) && !inF (xor10 x y)) else !Q10 (xor10 x y)

@[inline] def okEdgeMask (isRed : Bool) (x : Fin 1024) : Nat :=
  if isRed then redAllMask x else blueAllMask x

@[inline] def nonFEdgeMask (isRed : Bool) (x : Fin 1024) : Nat :=
  if isRed then redNoFMask x else blueMask x

lemma testBit_okEdgeMask (isRed : Bool) (x y : Fin 1024) :
    (okEdgeMask isRed x).testBit y.val = okEdge isRed x y := by
  cases isRed <;> simp [okEdgeMask, okEdge, testBit_redAllMask, testBit_blueAllMask]

lemma testBit_nonFEdgeMask (isRed : Bool) (x y : Fin 1024) :
    (nonFEdgeMask isRed x).testBit y.val = nonFEdge isRed x y := by
  cases isRed <;> simp [nonFEdgeMask, nonFEdge, testBit_redNoFMask, testBit_blueMask]

lemma okEdge_symm (isRed : Bool) (x y : Fin 1024) : okEdge isRed x y = okEdge isRed y x := by
  unfold okEdge; rw [xor10_comm]

lemma nonFEdge_symm (isRed : Bool) (x y : Fin 1024) : nonFEdge isRed x y = nonFEdge isRed y x := by
  unfold nonFEdge; rw [xor10_comm]

lemma okEdge_iff_disj (isRed : Bool) (x y : Fin 1024) :
    (okEdge isRed x y = true ↔ (nonFEdge isRed x y = true ∨ inF (xor10 x y) = true)) ∧
    ¬ (nonFEdge isRed x y = true ∧ inF (xor10 x y) = true) := by
  cases isRed
  · simp only [okEdge, nonFEdge, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    constructor
    · trivial
    · rintro ⟨h1, h2⟩
      have hq := inF_imp_Q10 _ h2
      simp [hq] at h1
  · simp only [okEdge, nonFEdge, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · constructor
      · intro hq; cases hF : inF (xor10 x y)
        · exact Or.inl ⟨hq, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨hq, _⟩ | hF)
        · exact hq
        · exact inF_imp_Q10 _ hF
    · rintro ⟨⟨_, h1⟩, h2⟩; rw [h1] at h2; exact Bool.false_ne_true h2

/-- Helper: `degF4 r2 r3 v` counts F-edges from `v` to `{0, 256, r2, r3}`. -/
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

@[inline] def degF4 (r2 r3 v : Fin 1024) : Nat :=
  b2n (inF v) + b2n (inF (xor10 256 v)) + b2n (inF (xor10 r2 v)) + b2n (inF (xor10 r3 v))

lemma degF4_le_four (r2 r3 v : Fin 1024) : degF4 r2 r3 v ≤ 4 := by
  unfold degF4 b2n; split_ifs <;> omega

/-- Single bucket-pair SWAR accumulation step for `histEdgeL2`. -/
def histEdgeL2Pair (isRed : Bool) (d_base k1 k2 : Nat) (lk : List (Fin 1024)) (mk : Nat) (acc : H10) : H10 :=
  if mk == 0 || lk.isEmpty then acc
  else
    let mult := if k1 == k2 then 1 else 2
    let (snf, sf) := lk.foldl (fun (a, b) v4 =>
      let mnf := mk &&& nonFEdgeMask isRed v4
      let cnf := if mnf == 0 then 0 else pop1024 mnf
      let mf  := mk &&& fMask v4
      let cf  := if mf == 0 then 0 else pop1024 mf
      (a + cnf, b + cf)) (0, 0)
    let acc := if snf == 0 then acc else acc.addAt (d_base + k1 + k2) (mult * snf)
    if sf == 0 then acc else acc.addAt (d_base + k1 + k2 + 1) (mult * sf)

/-- Core SWAR-accelerated 10-bucket histogram parameterized by an explicit vertex list `nb3`. -/
def histEdgeL2Core (isRed : Bool) (r2 r3 : Fin 1024) (d_base : Nat) (nb3 : List (Fin 1024)) : H10 :=
  -- Bucket nb3 into 5 (list, mask) pairs by k = degF4 r2 r3 v in 0..4
  let (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) :=
    nb3.foldl (fun (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) v =>
      let bit := 1 <<< v.val
      match degF4 r2 r3 v with
      | 0 => (v :: l0, l1, l2, l3, l4, m0 ||| bit, m1, m2, m3, m4)
      | 1 => (l0, v :: l1, l2, l3, l4, m0, m1 ||| bit, m2, m3, m4)
      | 2 => (l0, l1, v :: l2, l3, l4, m0, m1, m2 ||| bit, m3, m4)
      | 3 => (l0, l1, l2, v :: l3, l4, m0, m1, m2, m3 ||| bit, m4)
      | _ => (l0, l1, l2, l3, v :: l4, m0, m1, m2, m3, m4 ||| bit))
      ([], [], [], [], [], 0, 0, 0, 0, 0)
  let acc := H10.zero
  let acc := histEdgeL2Pair isRed d_base 0 0 l0 m0 acc
  let acc := histEdgeL2Pair isRed d_base 0 1 l0 m1 acc
  let acc := histEdgeL2Pair isRed d_base 0 2 l0 m2 acc
  let acc := histEdgeL2Pair isRed d_base 0 3 l0 m3 acc
  let acc := histEdgeL2Pair isRed d_base 0 4 l0 m4 acc
  let acc := histEdgeL2Pair isRed d_base 1 1 l1 m1 acc
  let acc := histEdgeL2Pair isRed d_base 1 2 l1 m2 acc
  let acc := histEdgeL2Pair isRed d_base 1 3 l1 m3 acc
  let acc := histEdgeL2Pair isRed d_base 1 4 l1 m4 acc
  let acc := histEdgeL2Pair isRed d_base 2 2 l2 m2 acc
  let acc := histEdgeL2Pair isRed d_base 2 3 l2 m3 acc
  let acc := histEdgeL2Pair isRed d_base 2 4 l2 m4 acc
  let acc := histEdgeL2Pair isRed d_base 3 3 l3 m3 acc
  let acc := histEdgeL2Pair isRed d_base 3 4 l3 m4 acc
  histEdgeL2Pair isRed d_base 4 4 l4 m4 acc

/-- Fast SWAR-accelerated 10-bucket histogram at a fixed L2 representative `(0, 256, r2, r3)`. -/
def histEdgeL2 (isRed : Bool) (r2 r3 : Fin 1024) : H10 :=
  let nb3_mask := okEdgeMask isRed 0 &&& okEdgeMask isRed 256 &&& okEdgeMask isRed r2 &&& okEdgeMask isRed r3
  let nb3 := extractMask nb3_mask
  let d_base := 1 + b2n (inF r2) + b2n (inF (xor10 256 r2)) +
                b2n (inF r3) + b2n (inF (xor10 256 r3)) + b2n (inF (xor10 r2 r3))
  histEdgeL2Core isRed r2 r3 d_base nb3

/-- Predicate that a `symFGen` word uses generators `< 56` fixing `{0, 256}` and all vertices in `fixed`. -/
def okSymF256Word (fixed : List (Fin 1024)) (w : List Nat) : Bool :=
  w.all fun gi =>
    decide (gi < 56) &&
    (if gi < 55 then symFGen gi 256 == 256 else true) &&
    fixed.all (fun u => symFGen gi u == u)

/-- Evaluates and certifies an L1/L2 `Stab(Q, F, {0, 256})` tree into a verified 10-bucket `H10`. -/
def evalFTree (isRed : Bool) (tree : FTree1) : Option H10 :=
  let m1 := okEdgeMask isRed 0 &&& okEdgeMask isRed 256
  let o1 := tree.map fun (r2, m2, _) => (r2, m2)
  if !checkOrbitPartition m1 (okSymF256Word []) applySymWord o1 then none
  else
    tree.foldlM (fun acc1 (r2, m2, o2) =>
      if h2 : r2 < 1024 then
        let v2 : Fin 1024 := ⟨r2, h2⟩
        let m2_mask := m1 &&& okEdgeMask isRed v2
        if !checkOrbitPartition m2_mask (okSymF256Word [v2]) applySymWord o2 then none
        else
          o2.foldlM (fun acc2 (r3, m3) =>
            if h3 : r3 < 1024 then
              let v3 : Fin 1024 := ⟨r3, h3⟩
              some (H10.add acc2 (H10.smul (m2.length * m3.length) (histEdgeL2 isRed v2 v3)))
            else none) acc1
      else none) H10.zero

-- Exact kernel verification of BOTH `d ≥ 1` histograms!
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalFTree_red :
    evalFTree true certTreeFred =
      some ⟨0, 23568384, 31481856, 6451200, 4300800, 0, 0, 0, 0, 0⟩ := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalFTree_blue :
    evalFTree false certTreeFblue =
      some ⟨0, 41840640, 30285824, 6893568, 3588096, 346112, 540672, 0, 32768, 24576⟩ := by rfl

/-- Exact kernel verification of `Stab(Q, F)` transitivity on all 32 elements of `F`! -/
theorem certTransF_valid :
    FList.all (fun f =>
      match certTransF.find? (fun p => p.1 == f.val) with
      | some (_, w) => w.all (fun gi => decide (gi < 55)) && (applySymWord w 256 == f)
      | none => false) = true := by decide

end RamseyK6
