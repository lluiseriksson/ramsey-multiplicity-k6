import RamseyK6.VO10BaseF
import RamseyK6.CertDelta
import Mathlib.Tactic

/-!
# Kernel-Verified Exact Evaluation of `Delta_4`, `Delta_6`, and `Delta_8`

Evaluates the exact integer histograms of the 3 surviving bipartite Eulerian subgraphs (`C_4`, `C_6`, `K_{2,4}`)
for BOTH Red (`W_{1024}(p), E_{2048}(d)`) and Blue (`1 - W_{1024}(p), -E_{2048}(d)`) via `G19` orbit trees
(`CertDelta.lean`) and verified 1024-bit SWAR popcounts (`pop1024`) — purely in the Lean 4 kernel (`rfl`,
zero `native_decide`).
-/

namespace RamseyK6

open Finset BigOperators

/-- 6-bucket signed integer histogram for `d ∈ 0..5` (with `AddCommMonoid` instance). -/
structure Z6 where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  deriving DecidableEq, Repr

namespace Z6
def zero : Z6 := ⟨0, 0, 0, 0, 0, 0⟩
def add (a b : Z6) : Z6 :=
  ⟨a.h0 + b.h0, a.h1 + b.h1, a.h2 + b.h2, a.h3 + b.h3, a.h4 + b.h4, a.h5 + b.h5⟩
def zsmul (m : Int) (a : Z6) : Z6 :=
  ⟨m * a.h0, m * a.h1, m * a.h2, m * a.h3, m * a.h4, m * a.h5⟩
def nsmul (m : Nat) (a : Z6) : Z6 := zsmul (m : Int) a
def addAt (a : Z6) (d : Nat) (c : Int) : Z6 :=
  match d with
  | 0 => { a with h0 := a.h0 + c }
  | 1 => { a with h1 := a.h1 + c }
  | 2 => { a with h2 := a.h2 + c }
  | 3 => { a with h3 := a.h3 + c }
  | 4 => { a with h4 := a.h4 + c }
  | 5 => { a with h5 := a.h5 + c }
  | _ => a
def single (d : Nat) (c : Int) : Z6 := zero.addAt d c
def get (a : Z6) (d : Fin 6) : Int :=
  match d.val with
  | 0 => a.h0 | 1 => a.h1 | 2 => a.h2 | 3 => a.h3 | 4 => a.h4 | _ => a.h5

instance : AddCommMonoid Z6 where
  zero := Z6.zero
  add := Z6.add
  nsmul := Z6.nsmul
  add_assoc a b c := by
    cases a; cases b; cases c
    change Z6.add (Z6.add _ _) _ = Z6.add _ (Z6.add _ _)
    simp [Z6.add, Int.add_assoc]
  zero_add a := by
    cases a; change Z6.add Z6.zero _ = _; simp [Z6.zero, Z6.add]
  add_zero a := by
    cases a; change Z6.add _ Z6.zero = _; simp [Z6.zero, Z6.add]
  add_comm a b := by
    cases a; cases b; change Z6.add _ _ = Z6.add _ _; simp [Z6.add, Int.add_comm]
  nsmul_zero a := by
    cases a; change Z6.nsmul 0 _ = Z6.zero; simp [Z6.nsmul, Z6.zsmul, Z6.zero]
  nsmul_succ n a := by
    cases a; change Z6.nsmul (n + 1) _ = Z6.add (Z6.nsmul n _) _
    simp [Z6.nsmul, Z6.zsmul, Z6.add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
end Z6

/-- Predicate that a `symFGen` word uses ONLY `G19` generators fixing `fixed`. -/
def okG19Word (fixed : List (Fin 1024)) (w : List Nat) : Bool :=
  w.all fun gi => (gi ∈ g19GenIndices) && fixed.all (fun u => symFGen gi u == u)

/-- Bitmask of `U = F ⊕ F` (56 elements). -/
def maskU : Nat := UListNat.foldl (fun acc u => acc ||| (1 <<< u)) 0

@[inline] def popInt (m : Nat) : Int := if m == 0 then 0 else (pop1024 m : Int)

/-! ### 1. Exact `Delta_4` Evaluator -/

@[inline] def degF4Cycle (x1 x2 x3 v : Fin 1024) : Nat :=
  b2n (inF v) + b2n (inF (xor10 x1 v)) + b2n (inF (xor10 x2 v)) + b2n (inF (xor10 x3 v))

def evalD4Pair (isRed : Bool) (kd : Nat) (s2 : Int) (k1 k2 : Nat) (lk : List (Fin 1024)) (mk : Nat) (acc : Z6) : Z6 :=
  if mk == 0 || lk.isEmpty then acc
  else
    let mult : Int := if k1 == k2 then s2 else 2 * s2
    let (snf, sf) := lk.foldl (fun (a, b) y =>
      let mnf := mk &&& nonFEdgeMask isRed y
      let cnf := if mnf == 0 then 0 else pop1024 mnf
      let mf  := mk &&& fMask y
      let cf  := if mf == 0 then 0 else pop1024 mf
      (a + cnf, b + cf)) (0, 0)
    let acc := if snf == 0 then acc else acc.addAt (kd + k1 + k2) (mult * (snf : Int))
    if sf == 0 then acc else acc.addAt (kd + k1 + k2 + 1) (mult * (sf : Int))

def evalD4L3Core (isRed : Bool) (x1 x2 x3 : Fin 1024) (kd : Nat) (s2 : Int) (ok_list : List (Fin 1024)) : Z6 :=
  let (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) :=
    ok_list.foldl (fun (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) y =>
      let bit := 1 <<< y.val
      match degF4Cycle x1 x2 x3 y with
      | 0 => (y :: l0, l1, l2, l3, l4, m0 ||| bit, m1, m2, m3, m4)
      | 1 => (l0, y :: l1, l2, l3, l4, m0, m1 ||| bit, m2, m3, m4)
      | 2 => (l0, l1, y :: l2, l3, l4, m0, m1, m2 ||| bit, m3, m4)
      | 3 => (l0, l1, l2, y :: l3, l4, m0, m1, m2, m3 ||| bit, m4)
      | _ => (l0, l1, l2, l3, y :: l4, m0, m1, m2, m3, m4 ||| bit))
      ([], [], [], [], [], 0, 0, 0, 0, 0)
  let acc := Z6.zero
  let acc := evalD4Pair isRed kd s2 0 0 l0 m0 acc
  let acc := evalD4Pair isRed kd s2 0 1 l0 m1 acc
  let acc := evalD4Pair isRed kd s2 0 2 l0 m2 acc
  let acc := evalD4Pair isRed kd s2 0 3 l0 m3 acc
  let acc := evalD4Pair isRed kd s2 0 4 l0 m4 acc
  let acc := evalD4Pair isRed kd s2 1 1 l1 m1 acc
  let acc := evalD4Pair isRed kd s2 1 2 l1 m2 acc
  let acc := evalD4Pair isRed kd s2 1 3 l1 m3 acc
  let acc := evalD4Pair isRed kd s2 1 4 l1 m4 acc
  let acc := evalD4Pair isRed kd s2 2 2 l2 m2 acc
  let acc := evalD4Pair isRed kd s2 2 3 l2 m3 acc
  let acc := evalD4Pair isRed kd s2 2 4 l2 m4 acc
  let acc := evalD4Pair isRed kd s2 3 3 l3 m3 acc
  let acc := evalD4Pair isRed kd s2 3 4 l3 m4 acc
  evalD4Pair isRed kd s2 4 4 l4 m4 acc

def evalD4L3 (isRed : Bool) (x1 x2 x3 : Fin 1024) : Z6 :=
  let u := x2
  let v := xor10 x1 x3
  let s2 : Int := (if betaK3 u v then -1 else 1) + (if betaK3 v u then -1 else 1)
  if s2 == 0 || !(okEdge isRed 0 x2 && okEdge isRed x1 x3) then Z6.zero
  else
    let kd := b2n (inF x2) + b2n (inF (xor10 x1 x3))
    let ok_mask := okEdgeMask isRed 0 &&& okEdgeMask isRed x1 &&& okEdgeMask isRed x2 &&& okEdgeMask isRed x3
    evalD4L3Core isRed x1 x2 x3 kd s2 (extractMask ok_mask)

def evalD4Tree (isRed : Bool) (tree : D4Tree1) : Option Z6 :=
  let o1 := tree.map fun (r1, m1, _) => (r1, m1)
  if !checkOrbitPartition (fMask 0) (okG19Word []) applySymWord o1 then none
  else
    tree.foldlM (fun acc1 (r1, m1, t2) =>
      if h1 : r1 < 1024 then
        let x1 : Fin 1024 := ⟨r1, h1⟩
        let o2 := t2.map fun (r2, m2, _) => (r2, m2)
        if !checkOrbitPartition (fMask x1) (okG19Word [x1]) applySymWord o2 then none
        else
          t2.foldlM (fun acc2 (r2, m2, o3) =>
            if h2 : r2 < 1024 then
              let x2 : Fin 1024 := ⟨r2, h2⟩
              let m3_mask := fMask 0 &&& fMask x2
              if !checkOrbitPartition m3_mask (okG19Word [x1, x2]) applySymWord o3 then none
              else
                o3.foldlM (fun acc3 (r3, m3) =>
                  if h3 : r3 < 1024 then
                    let x3 : Fin 1024 := ⟨r3, h3⟩
                    let mult : Int := ((m1.length * m2.length * m3.length : Nat) : Int)
                    some (Z6.add acc3 (Z6.zsmul mult (evalD4L3 isRed x1 x2 x3)))
                  else none) acc2
            else none) acc1
      else none) Z6.zero

/-! ### 2. Exact `Delta_6` Evaluator -/

def evalD6L2Core (isRed : Bool) (x1 x2 : Fin 1024) (kL : Nat)
    (y0_list y1_list y2_list : List (Fin 1024)) : Z6 :=
  if y0_list.isEmpty || y1_list.isEmpty || y2_list.isEmpty then Z6.zero
  else
    -- Split y2_list into 8 masks: (mL0p, mL0n, mL1p, mL1n, mR0p, mR0n, mR1p, mR1n)
    let (mL0p, mL0n, mL1p, mL1n, mR0p, mR0n, mR1p, mR1n) :=
      y2_list.foldl (fun (a0, a1, a2, a3, b0, b1, b2, b3) y2 =>
        let bit := 1 <<< y2.val
        let k2 := inF (xor10 x1 y2)
        let bL := betaK3 x2 y2
        let bR := betaK3 y2 x2
        let (a0, a1, a2, a3) :=
          if !k2 then (if !bL then (a0 ||| bit, a1, a2, a3) else (a0, a1 ||| bit, a2, a3))
          else        (if !bL then (a0, a1, a2 ||| bit, a3) else (a0, a1, a2, a3 ||| bit))
        let (b0, b1, b2, b3) :=
          if !k2 then (if !bR then (b0 ||| bit, b1, b2, b3) else (b0, b1 ||| bit, b2, b3))
          else        (if !bR then (b0, b1, b2 ||| bit, b3) else (b0, b1, b2, b3 ||| bit))
        (a0, a1, a2, a3, b0, b1, b2, b3)) (0, 0, 0, 0, 0, 0, 0, 0)
    y0_list.foldl (fun acc0 y0 =>
      let m0 := okEdgeMask isRed y0
      let ky0 := kL + b2n (inF (xor10 x2 y0))
      y1_list.foldl (fun acc1 y1 =>
        if !okEdge isRed y0 y1 then acc1
        else
          let m01 := m0 &&& okEdgeMask isRed y1
          let k01 := ky0 + b2n (inF y1)
          let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
          let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
          let d0 := sL01 * (popInt (mL0p &&& m01) - popInt (mL0n &&& m01)) +
                    sR01 * (popInt (mR0p &&& m01) - popInt (mR0n &&& m01))
          let d1 := sL01 * (popInt (mL1p &&& m01) - popInt (mL1n &&& m01)) +
                    sR01 * (popInt (mR1p &&& m01) - popInt (mR1n &&& m01))
          let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
          if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) acc0) Z6.zero

def evalD6L2 (isRed : Bool) (x1 x2 : Fin 1024) : Z6 :=
  if !(okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) then Z6.zero
  else
    let y0_list := extractMask (fMask 0 &&& fMask x1 &&& okEdgeMask isRed x2)
    let y1_list := extractMask (fMask x1 &&& fMask x2 &&& okEdgeMask isRed 0)
    let y2_list := extractMask (fMask 0 &&& fMask x2 &&& okEdgeMask isRed x1)
    let kL := b2n (inF x1) + b2n (inF x2) + b2n (inF (xor10 x1 x2))
    evalD6L2Core isRed x1 x2 kL y0_list y1_list y2_list

def evalD6Tree (isRed : Bool) (tree : D6Tree1) : Option Z6 :=
  let o1 := tree.map fun (r1, m1, _) => (r1, m1)
  if !checkOrbitPartition maskU (okG19Word []) applySymWord o1 then none
  else
    tree.foldlM (fun acc1 (r1, m1, o2) =>
      if h1 : r1 < 1024 then
        let x1 : Fin 1024 := ⟨r1, h1⟩
        if !checkOrbitPartition maskU (okG19Word [x1]) applySymWord o2 then none
        else
          o2.foldlM (fun acc2 (r2, m2) =>
            if h2 : r2 < 1024 then
              let x2 : Fin 1024 := ⟨r2, h2⟩
              let mult : Int := ((m1.length * m2.length : Nat) : Int)
              some (Z6.add acc2 (Z6.zsmul mult (evalD6L2 isRed x1 x2)))
            else none) acc1
      else none) Z6.zero

/-! ### 3. Exact `Delta_8` Evaluator -/

def evalD8L1Core (isRed : Bool) (u : Fin 1024) (nu : List (Fin 1024)) : Int :=
  let (mLp, mLn, mRp, mRn) :=
    nu.foldl (fun (a0, a1, b0, b1) y =>
      let bit := 1 <<< y.val
      let (a0, a1) := if !betaK3 u y then (a0 ||| bit, a1) else (a0, a1 ||| bit)
      let (b0, b1) := if !betaK3 y u then (b0 ||| bit, b1) else (b0, b1 ||| bit)
      (a0, a1, b0, b1)) (0, 0, 0, 0)
  nu.foldl (fun accA a =>
    let ma := okEdgeMask isRed a
    let bLa := betaK3 u a
    let bRa := betaK3 a u
    nu.foldl (fun accB b =>
      if !ma.testBit b.val then accB
      else
        let mab := ma &&& okEdgeMask isRed b
        let bLab := xor bLa (betaK3 u b)
        let bRab := xor bRa (betaK3 b u)
        nu.foldl (fun accC c =>
          if !mab.testBit c.val then accC
          else
            let mabc := mab &&& okEdgeMask isRed c
            let sL : Int := if xor bLab (betaK3 u c) then -1 else 1
            let sR : Int := if xor bRab (betaK3 c u) then -1 else 1
            let dL := popInt (mLp &&& mabc) - popInt (mLn &&& mabc)
            let dR := popInt (mRp &&& mabc) - popInt (mRn &&& mabc)
            accC + sL * dL + sR * dR) accB) accA) 0

def evalD8L1 (isRed : Bool) (u : Fin 1024) : Int :=
  if !okEdge isRed 0 u then 0
  else evalD8L1Core isRed u (extractMask (fMask 0 &&& fMask u))

def evalD8Tree (isRed : Bool) (tree : D6Tree1) : Option Int :=
  let o1 := tree.map fun (r1, m1, _) => (r1, m1)
  if !checkOrbitPartition maskU (okG19Word []) applySymWord o1 then none
  else
    tree.foldlM (fun acc (r1, m1, _) =>
      if h1 : r1 < 1024 then
        some (acc + (m1.length : Int) * evalD8L1 isRed ⟨r1, h1⟩)
      else none) 0

-- Exact kernel `rfl` verification of ALL SIX perturbation histograms!
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD4_red  : evalD4Tree true  certTreeD4 = some ⟨-19267584, 0, 0, 0, 0, 0⟩ := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD4_blue : evalD4Tree false certTreeD4 = some ⟨13369344, 1441792, 5767168, 0, 524288, 524288⟩ := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD6_red  : evalD6Tree true  certTreeD6 = some ⟨0, 0, 0, 0, 0, 0⟩ := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD6_blue : evalD6Tree false certTreeD6 = some ⟨0, 0, 0, 262144, 0, 0⟩ := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD8_red  : evalD8Tree true  certTreeD6 = some 0 := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem evalD8_blue : evalD8Tree false certTreeD6 = some 262144 := by rfl

end RamseyK6
