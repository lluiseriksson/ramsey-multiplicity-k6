import RamseyK6.BridgeDelta6
import Mathlib.Tactic

namespace RamseyK6
open Finset BigOperators

/-! ### Part 4: Exact `Delta_8` Soundness (`k24Sum`) -/

def evalD8L1Spec (isRed : Bool) (u : Fin 1024) : Int :=
  if !okEdge isRed 0 u then 0
  else
    let Nu := Finset.univ.filter fun y : Fin 1024 => inF y && inF (xor10 u y)
    ∑ a ∈ Nu, ∑ b ∈ Nu, if okEdge isRed a b then
      ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
        ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
          signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
          signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
        else 0
      else 0
    else 0

private lemma evalD8L1Core_eq (isRed : Bool) (u : Fin 1024)
    (nu : List (Fin 1024)) (Nu : Finset (Fin 1024))
    (hnd : nu.Nodup) (hmem : ∀ v, v ∈ nu ↔ v ∈ Nu) :
    evalD8L1Core isRed u nu =
      ∑ a ∈ Nu, ∑ b ∈ Nu, if okEdge isRed a b then
        ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0
      else 0 := by
  unfold evalD8L1Core
  let step4 (st : Nat × Nat × Nat × Nat) (y : Fin 1024) :=
    match st with
    | (a0, a1, b0, b1) =>
      let bit := 1 <<< y.val
      let (a0, a1) := if !betaK3 u y then (a0 ||| bit, a1) else (a0, a1 ||| bit)
      let (b0, b1) := if !betaK3 y u then (b0 ||| bit, b1) else (b0, b1 ||| bit)
      (a0, a1, b0, b1)
  have hmask4 : ∀ (xs : List (Fin 1024)) (st : Nat × Nat × Nat × Nat) (v : Fin 1024),
        ((xs.foldl step4 st).1.testBit v.val = true ↔ st.1.testBit v.val = true ∨ (v ∈ xs ∧ betaK3 u v = false)) ∧
        ((xs.foldl step4 st).2.1.testBit v.val = true ↔ st.2.1.testBit v.val = true ∨ (v ∈ xs ∧ betaK3 u v = true)) ∧
        ((xs.foldl step4 st).2.2.1.testBit v.val = true ↔ st.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ betaK3 v u = false)) ∧
        ((xs.foldl step4 st).2.2.2.testBit v.val = true ↔ st.2.2.2.testBit v.val = true ∨ (v ∈ xs ∧ betaK3 v u = true)) := by
    intro xs
    induction xs with
    | nil => intro st v; simp
    | cons y tl ih =>
      intro ⟨a0, a1, b0, b1⟩ v
      have hstep := ih (step4 (a0, a1, b0, b1) y) v
      simp only [List.foldl_cons]
      have h4 : ∀ (m : Nat) (P : Fin 1024 → Prop) (c : Bool),
          (c = true ↔ P y) →
          ((if c then m ||| (1 <<< y.val) else m).testBit v.val = true ∨ (v ∈ tl ∧ P v) ↔
           m.testBit v.val = true ∨ (v ∈ y :: tl ∧ P v)) := by
        intro m P c hc
        have h1 : (if c then m ||| (1 <<< y.val) else m).testBit v.val = true ↔
            m.testBit v.val = true ∨ (v = y ∧ c = true) := by
          cases c <;> simp only [↓reduceIte, Bool.false_eq_true, and_false, or_false, and_true,
            testBit_or_single_delta, Bool.or_eq_true, decide_eq_true_eq]
        rw [h1, List.mem_cons]
        constructor
        · rintro ((hm | ⟨rfl, h12⟩) | ⟨htl, hp⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨Or.inl rfl, hc.mp h12⟩
          · exact Or.inr ⟨Or.inr htl, hp⟩
        · rintro (hm | ⟨rfl | htl, hp⟩)
          · exact Or.inl (Or.inl hm)
          · exact Or.inl (Or.inr ⟨rfl, hc.mpr hp⟩)
          · exact Or.inr ⟨htl, hp⟩
      have hp1 : (step4 (a0, a1, b0, b1) y).1 = if !betaK3 u y then a0 ||| (1 <<< y.val) else a0 := by
        dsimp only [step4]; cases betaK3 u y <;> rfl
      have hp2 : (step4 (a0, a1, b0, b1) y).2.1 = if betaK3 u y then a1 ||| (1 <<< y.val) else a1 := by
        dsimp only [step4]; cases betaK3 u y <;> rfl
      have hp3 : (step4 (a0, a1, b0, b1) y).2.2.1 = if !betaK3 y u then b0 ||| (1 <<< y.val) else b0 := by
        dsimp only [step4]; cases betaK3 y u <;> rfl
      have hp4 : (step4 (a0, a1, b0, b1) y).2.2.2 = if betaK3 y u then b1 ||| (1 <<< y.val) else b1 := by
        dsimp only [step4]; cases betaK3 y u <;> rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep.1, hp1]; exact h4 a0 (fun v => betaK3 u v = false) (!betaK3 u y) (by simp)
      · rw [hstep.2.1, hp2]; exact h4 a1 (fun v => betaK3 u v = true) (betaK3 u y) Iff.rfl
      · rw [hstep.2.2.1, hp3]; exact h4 b0 (fun v => betaK3 v u = false) (!betaK3 y u) (by simp)
      · rw [hstep.2.2.2, hp4]; exact h4 b1 (fun v => betaK3 v u = true) (betaK3 y u) Iff.rfl
  set ms := nu.foldl step4 (0, 0, 0, 0)
  have hms := hmask4 nu (0, 0, 0, 0)
  have hfold_add : ∀ (l : List (Fin 1024)) (g : Fin 1024 → Int) (init : Int),
      l.foldl (fun a x => a + g x) init = init + (l.map g).sum := by
    intro l g
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp [List.foldl_cons, ih, add_assoc]
  have hinner_c : ∀ (a b c : Fin 1024) (accC : Int),
      (if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
       else
         let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
         let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
         let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
         let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
         let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
         accC + sL * dL + sR * dR) =
      accC +
        if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0 := by
    intro a b c accC
    have htest : (okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val =
        (okEdge isRed a c && okEdge isRed b c) := by
      simp [Nat.testBit_and, testBit_okEdgeMask]
    rw [htest]
    by_cases hc : (okEdge isRed a c && okEdge isRed b c) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
      have hmabc : ∀ v : Fin 1024, mabc.testBit v.val =
          (okEdge isRed a v && okEdge isRed b v && okEdge isRed c v) := fun v => by
        simp [mabc, Nat.testBit_and, testBit_okEdgeMask]
      have hL := popInt_diff_eq_sum ms.1 ms.2.1 mabc Nu (fun _ => true) (fun v => betaK3 u v)
        (fun v => by simpa [Nat.zero_testBit, hmem] using (hms v).1)
        (fun v => by simpa [Nat.zero_testBit, hmem] using (hms v).2.1) _ hmabc
      have hR := popInt_diff_eq_sum ms.2.2.1 ms.2.2.2 mabc Nu (fun _ => true) (fun v => betaK3 v u)
        (fun v => by simpa [Nat.zero_testBit, hmem] using (hms v).2.2.1)
        (fun v => by simpa [Nat.zero_testBit, hmem] using (hms v).2.2.2) _ hmabc
      rw [hL, hR, add_assoc]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : (okEdge isRed a e && okEdge isRed b e && okEdge isRed c e) = true
      · have hmul_s : ∀ p q : Bool, (if p then (-1 : Int) else 1) * (if q then -1 else 1) = if xor p q then -1 else 1 := by decide
        simp only [he, Bool.and_true, ↓reduceIte, signInt, hmul_s]
      · have hef : (okEdge isRed a e && okEdge isRed b e && okEdge isRed c e) = false := Bool.eq_false_iff.mpr he
        simp [hef]
    · have hcf : (okEdge isRed a c && okEdge isRed b c) = false := Bool.eq_false_iff.mpr hc
      simp [hcf]
  have hfoldC : ∀ (a b : Fin 1024) (init : Int),
      nu.foldl (fun accC c =>
        if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
        else
          let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
          let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
          let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
          let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
          let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
          accC + sL * dL + sR * dR) init =
      init + ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
        ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
          signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
          signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
        else 0
      else 0 := by
    intro a b init
    have hfn : (fun accC c =>
        if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
        else
          let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
          let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
          let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
          let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
          let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
          accC + sL * dL + sR * dR) =
        (fun accC c => accC + if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0) := by funext accC c; exact hinner_c a b c accC
    rw [hfn, hfold_add]
    congr 1
    rw [← List.sum_toFinset _ hnd]
    apply Finset.sum_congr (by ext v; simp [hmem]) (fun _ _ => rfl)
  have hfoldB : ∀ (a : Fin 1024) (init : Int),
      nu.foldl (fun accB b =>
        if !(okEdgeMask isRed a).testBit b.val then accB
        else
          nu.foldl (fun accC c =>
            if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
            else
              let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
              let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
              let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
              let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
              let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
              accC + sL * dL + sR * dR) accB) init =
      init + ∑ b ∈ Nu, if okEdge isRed a b then
        ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0
      else 0 := by
    intro a init
    have hfn : (fun accB b =>
        if !(okEdgeMask isRed a).testBit b.val then accB
        else
          nu.foldl (fun accC c =>
            if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
            else
              let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
              let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
              let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
              let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
              let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
              accC + sL * dL + sR * dR) accB) =
        (fun accB b => accB + if okEdge isRed a b then
          ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
            ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
              signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
              signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
            else 0
          else 0
        else 0) := by
      funext accB b
      rw [testBit_okEdgeMask]
      by_cases hab : okEdge isRed a b = true
      · simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hfoldC a b accB
      · have habf : okEdge isRed a b = false := Bool.eq_false_iff.mpr hab
        simp [habf]
    rw [hfn, hfold_add]
    congr 1
    rw [← List.sum_toFinset _ hnd]
    apply Finset.sum_congr (by ext v; simp [hmem]) (fun _ _ => rfl)
  have hfnA : (fun accA a =>
      nu.foldl (fun accB b =>
        if !(okEdgeMask isRed a).testBit b.val then accB
        else
          nu.foldl (fun accC c =>
            if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
            else
              let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
              let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
              let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
              let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
              let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
              accC + sL * dL + sR * dR) accB) accA) =
      (fun accA a => accA + ∑ b ∈ Nu, if okEdge isRed a b then
        ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0
      else 0) := by funext accA a; exact hfoldB a accA
  have hres : nu.foldl (fun accA a =>
      nu.foldl (fun accB b =>
        if !(okEdgeMask isRed a).testBit b.val then accB
        else
          nu.foldl (fun accC c =>
            if !(okEdgeMask isRed a &&& okEdgeMask isRed b).testBit c.val then accC
            else
              let mabc := okEdgeMask isRed a &&& okEdgeMask isRed b &&& okEdgeMask isRed c
              let sL : Int := if xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c) then -1 else 1
              let sR : Int := if xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u) then -1 else 1
              let dL := popInt (ms.1 &&& mabc) - popInt (ms.2.1 &&& mabc)
              let dR := popInt (ms.2.2.1 &&& mabc) - popInt (ms.2.2.2 &&& mabc)
              accC + sL * dL + sR * dR) accB) accA) 0 =
      ∑ a ∈ Nu, ∑ b ∈ Nu, if okEdge isRed a b then
        ∑ c ∈ Nu, if okEdge isRed a c && okEdge isRed b c then
          ∑ e ∈ Nu, if okEdge isRed a e && okEdge isRed b e && okEdge isRed c e then
            signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
            signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u))
          else 0
        else 0
      else 0 := by
    rw [hfnA, hfold_add, zero_add, ← List.sum_toFinset _ hnd]
    apply Finset.sum_congr (by ext v; simp [hmem]) (fun _ _ => rfl)
  exact hres

theorem evalD8L1_eq_spec (isRed : Bool) (u : Fin 1024) :
    evalD8L1 isRed u = evalD8L1Spec isRed u := by
  unfold evalD8L1 evalD8L1Spec
  by_cases hok : okEdge isRed 0 u = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact evalD8L1Core_eq isRed u _ _ (extractMask_nodup _) (fun v => by
      rw [mem_extractMask_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_fMask, zero_xor10])
  · have hokf : okEdge isRed 0 u = false := Bool.eq_false_iff.mpr hok
    simp [hokf]

def d8Spec (isRed : Bool) : Int :=
  ∑ u ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val), evalD8L1Spec isRed u

theorem d8Spec_eq_of_evalD8Tree (isRed : Bool) (tree : D6Tree1) (res : Int)
    (heval : evalD8Tree isRed tree = some res) :
    d8Spec isRed = res := by
  let f1 (u : Fin 1024) : Int := if maskU.testBit u.val then evalD8L1Spec isRed u else 0
  have hinv_f1 : ∀ (w : List Nat) (hw : okG19Word [] w = true) (u : Fin 1024),
      f1 u = f1 (applySymWord w u) := by
    intro w hw u
    have hlt55 := okG19Word_lt55 [] w hw
    have hlt56 := okG19Word_lt56 [] w hw
    have h0 := applySymWord_zero w hlt55
    dsimp only [f1]
    rw [applyG19Word_maskU [] w hw u]
    by_cases hm : maskU.testBit u.val = true
    · simp only [hm, ↓reduceIte]
      have hspu : inSpanU u = true := maskU_imp_inSpanU u hm
      dsimp only [evalD8L1Spec]
      have hok0u : okEdge isRed 0 (applySymWord w u) = okEdge isRed 0 u := by
        simpa [h0] using applySymWord_okEdge isRed w hlt56 0 u
      rw [hok0u]
      by_cases hok : okEdge isRed 0 u = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hNu : ∀ y, (inF (applySymWord w y) && inF (xor10 (applySymWord w u) (applySymWord w y))) =
            (inF y && inF (xor10 u y)) := fun y => by
          rw [applyG19Word_inF [] w hw, applySymWord_xor_inF w hlt56]
        refine sum_bij_G19 w _ _ _ _ hNu fun a ha => ?_
        refine (sum_bij_G19 w _ _ _ _ hNu fun b hb => ?_).symm
        rw [applySymWord_okEdge isRed w hlt56]
        by_cases hab : okEdge isRed a b = true
        · simp only [hab, ↓reduceIte]
          refine (sum_bij_G19 w _ _ _ _ hNu fun c hc => ?_).symm
          rw [applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56]
          by_cases hacb : (okEdge isRed a c && okEdge isRed b c) = true
          · simp only [hacb, ↓reduceIte]
            refine (sum_bij_G19 w _ _ _ _ hNu fun e he => ?_).symm
            rw [applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56]
            simp only [Bool.and_eq_true] at ha hb hc he
            have hsp4 : inSpanU (xor10 (xor10 a b) (xor10 c e)) = true :=
              inSpanU_xor _ _ (inF_xor_inSpanU a b ha.1 hb.1) (inF_xor_inSpanU c e hc.1 he.1)
            have hLrew : ∀ u' a' b' c' e',
                xor (xor (xor (betaK3 u' a') (betaK3 u' b')) (betaK3 u' c')) (betaK3 u' e') =
                betaK3 u' (xor10 (xor10 a' b') (xor10 c' e')) := fun u' a' b' c' e' => by
              rw [Bool.xor_assoc (xor (betaK3 u' a') (betaK3 u' b')),
                  ← betaK3_xor_right u' a' b', ← betaK3_xor_right u' c' e', ← betaK3_xor_right]
            have hRrew : ∀ u' a' b' c' e',
                xor (xor (xor (betaK3 a' u') (betaK3 b' u')) (betaK3 c' u')) (betaK3 e' u') =
                betaK3 (xor10 (xor10 a' b') (xor10 c' e')) u' := fun u' a' b' c' e' => by
              rw [Bool.xor_assoc (xor (betaK3 a' u') (betaK3 b' u')),
                  ← betaK3_xor_left a' b' u', ← betaK3_xor_left c' e' u', ← betaK3_xor_left]
            by_cases heok : (okEdge isRed a e && okEdge isRed b e && okEdge isRed c e) = true
            · simp only [heok, ↓reduceIte]
              rw [hLrew, hRrew, hLrew, hRrew,
                  ← applySymWord_linear w hlt55 a b, ← applySymWord_linear w hlt55 c e,
                  ← applySymWord_linear w hlt55 (xor10 a b) (xor10 c e)]
              rcases applyG19Word_betaK3 [] w hw with hpres | htrans
              · rw [hpres u _ hspu hsp4, hpres _ u hsp4 hspu]
              · rw [htrans u _ hspu hsp4, htrans _ u hsp4 hspu, add_comm]
            · simp [heok]
          · simp [hacb]
        · simp [hab]
      · have hokf : okEdge isRed 0 u = false := Bool.eq_false_iff.mpr hok
        simp [hokf]
    · simp [hm]
  have hspec_eq : d8Spec isRed = ∑ u ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val), f1 u := by
    unfold d8Spec
    refine Finset.sum_congr rfl fun u hu => by dsimp only [f1]; simp [(Finset.mem_filter.mp hu).2]
  unfold evalD8Tree at heval
  by_cases hc1 : checkOrbitPartition maskU (okG19Word []) applySymWord
      (tree.map fun (r1, m1, _) => (r1, m1)) = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hred1 := sum_mask_eq_of_checkOrbits maskU (okG19Word []) applySymWord _ f1
      (fun w x hw => hinv_f1 w hw x) hc1
    have hrep1 := orbit_rep_mem_or_zero maskU (okG19Word []) applySymWord _
      (fun w x hw => applyG19Word_maskU [] w hw x) hc1
    have hfold1 : ∀ (t1 : D6Tree1) (init acc : Int),
        (∀ p ∈ t1.map (fun (r1, m1, _) => (r1, m1)), p.1 < 1024 → p.2.length = 0 ∨ maskU.testBit p.1 = true) →
        t1.foldlM (fun acc (r1, m1, _) =>
          if h1 : r1 < 1024 then some (acc + (m1.length : Int) * evalD8L1 isRed ⟨r1, h1⟩) else none) init = some acc →
        acc = init + ((t1.map fun (r1, m1, _) => (r1, m1)).map fun p => if h : p.1 < 1024 then p.2.length • f1 ⟨p.1, h⟩ else 0).sum := by
      intro t1 init acc hrep hf
      induction t1 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r1, m1, o2⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h1
        · simp only [bind, Option.bind_some] at hf
          have hih := ih _ (fun p hp => hrep p (List.mem_cons_of_mem _ hp)) hf
          rw [hih, List.map_cons, List.map_cons, List.sum_cons, add_assoc]
          simp only [h1, ↓reduceDIte, nsmul_eq_mul]
          apply congrArg (init + ·)
          apply congrArg (· + _)
          by_cases hmz : m1.length = 0
          · simp [hmz]
          · have hm1 := (hrep (r1, m1) (by simp) h1).resolve_left hmz
            have hf1eq : f1 ⟨r1, h1⟩ = evalD8L1 isRed ⟨r1, h1⟩ := by
              dsimp only [f1]; rw [hm1]; simp [evalD8L1_eq_spec]
            rw [hf1eq]
        · simp at hf
    have hres := hfold1 tree 0 res hrep1 heval
    rw [hspec_eq, hred1, hres, zero_add]
  · have hcf : checkOrbitPartition maskU (okG19Word []) applySymWord
        (tree.map fun (r1, m1, _) => (r1, m1)) = false := Bool.eq_false_iff.mpr hc1
    simp [hcf] at heval

private lemma k24_E_sum_z (isRed : Bool) (d : ℝ) (u a b c e : Fin 1024)
    (ha : inF a = true) (hb : inF b = true) (hc : inF c = true) (he : inF e = true)
    (hua : inF (xor10 u a) = true) (hub : inF (xor10 u b) = true)
    (huc : inF (xor10 u c) = true) (hue : inF (xor10 u e) = true) :
    ∑ z : Fin 1024,
      Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
      Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
      Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
      Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) =
    512 * d ^ 8 * ((signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
                    signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u)) : Int) : ℝ) := by
  have hpa : part10 a = true := inF_imp_part10 a ha
  have hpb : part10 b = true := inF_imp_part10 b hb
  have hpc : part10 c = true := inF_imp_part10 c hc
  have hpe : part10 e = true := inF_imp_part10 e he
  have hpu : part10 u = false := by
    have := inF_imp_part10 _ hua; rw [part10_xor, hpa] at this; cases h : part10 u <;> simp_all
  have hxor : ∀ z x y : Fin 1024, xor10 (xor10 z x) (xor10 z y) = xor10 x y := fun z x y => by
    rw [xor10_assoc, xor10_comm x (xor10 z y), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hterm : ∀ z : Fin 1024,
      Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
      Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
      Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
      Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) =
      d ^ 8 * if part10 z = false then
        (signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) : ℝ)
      else
        (signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u)) : ℝ) := by
    intro z
    rw [Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq,
        xor10_cancel_left, xor10_cancel_left, xor10_cancel_left, xor10_cancel_left,
        hxor, hxor, hxor, hxor, ha, hb, hc, he, hua, hub, huc, hue]
    simp only [↓reduceIte]
    have hpm8 : ((if isRed then (1 : ℝ) else -1) ^ 8) = 1 := by cases isRed <;> norm_num
    have hmul : ∀ (s1 s2 s3 s4 s5 s6 s7 s8 : Int),
        ((if isRed then (1 : ℝ) else -1) * d * (s1 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s2 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s3 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s4 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s5 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s6 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s7 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s8 : ℝ)) =
        d ^ 8 * ((s1 * s2 * s3 * s4 * s5 * s6 * s7 * s8 : Int) : ℝ) := by
      intro s1 s2 s3 s4 s5 s6 s7 s8
      push_cast
      calc _ = ((if isRed then (1 : ℝ) else -1) ^ 8) * d ^ 8 * ((s1 : ℝ) * s2 * s3 * s4 * s5 * s6 * s7 * s8) := by ring
        _ = d ^ 8 * ((s1 : ℝ) * s2 * s3 * s4 * s5 * s6 * s7 * s8) := by rw [hpm8, one_mul]
    rw [hmul]; congr 1
    have hpair8 : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Bool,
        xor (xor (xor (xor (xor (xor (xor x1 x2) x3) x4) y1) y2) y3) y4 =
        xor (xor (xor (xor x1 y1) (xor x2 y2)) (xor x3 y3)) (xor x4 y4) := by
      decide
    have hcan4 : ∀ t x1 x2 x3 x4 : Bool,
        xor (xor (xor (xor t x1) (xor t x2)) (xor t x3)) (xor t x4) =
        xor (xor (xor x1 x2) x3) x4 := by
      decide
    cases hpz : part10 z
    · have pzu : part10 (xor10 z u) = false := by rw [part10_xor, hpz, hpu]; rfl
      simp only [pzu, Bool.not_false, ↓reduceIte]
      repeat rw [← signInt_xor]
      congr 1; congr 1
      rw [hpair8, ← betaK3_xor_left, ← betaK3_xor_left, ← betaK3_xor_left, ← betaK3_xor_left,
          xor10_cancel_left, betaK3_xor_right, betaK3_xor_right, betaK3_xor_right, betaK3_xor_right, hcan4]
    · have pzu : part10 (xor10 z u) = true := by rw [part10_xor, hpz, hpu]; rfl
      simp only [pzu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat rw [← signInt_xor]
      congr 1; congr 1
      rw [hpair8, ← betaK3_xor_right, ← betaK3_xor_right, ← betaK3_xor_right, ← betaK3_xor_right,
          xor10_cancel_left, betaK3_xor_left, betaK3_xor_left, betaK3_xor_left, betaK3_xor_left, hcan4]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsplit : (∑ z : Fin 1024,
      if part10 z = false then
        (signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) : ℝ)
      else
        (signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u)) : ℝ)) =
      512 * ((signInt (xor (xor (xor (betaK3 u a) (betaK3 u b)) (betaK3 u c)) (betaK3 u e)) +
              signInt (xor (xor (xor (betaK3 a u) (betaK3 b u)) (betaK3 c u)) (betaK3 e u)) : Int) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card = 512 := part10_card_false
    have hc2 : (Finset.univ.filter fun z : Fin 1024 => ¬ part10 z = false).card = 512 := by
      convert part10_card_true using 2; ext z; cases part10 z <;> simp
    rw [hc1, hc2]; push_cast; ring
  rw [hsplit]; ring

theorem k24Sum_Wcol_Ecol (isRed : Bool) (p d : ℝ) :
    k24Sum (Wcol isRed p) (Ecol isRed d) =
      512 * d ^ 8 * (d8Spec isRed : ℝ) := by
  unfold k24Sum k24Term
  rw [sum_fin6_shift (fun v0 v1 v2 v3 v4 v5 =>
    Ecol isRed d v0 v2 * Ecol isRed d v0 v3 * Ecol isRed d v0 v4 * Ecol isRed d v0 v5 *
    Ecol isRed d v1 v2 * Ecol isRed d v1 v3 * Ecol isRed d v1 v4 * Ecol isRed d v1 v5 *
    Wcol isRed p v0 v1 *
    Wcol isRed p v2 v3 * Wcol isRed p v2 v4 * Wcol isRed p v2 v5 *
    Wcol isRed p v3 v4 * Wcol isRed p v3 v5 * Wcol isRed p v4 v5)]
  unfold d8Spec
  rw [Int.cast_sum, Finset.mul_sum]
  have hxor : ∀ z x y : Fin 1024, xor10 (xor10 z x) (xor10 z y) = xor10 x y := fun z x y => by
    rw [xor10_assoc, xor10_comm x (xor10 z y), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hE0_of : ∀ (u a b c e z : Fin 1024),
      ¬ (inF a = true ∧ inF (xor10 u a) = true ∧
         inF b = true ∧ inF (xor10 u b) = true ∧
         inF c = true ∧ inF (xor10 u c) = true ∧
         inF e = true ∧ inF (xor10 u e) = true) →
      Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
      Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
      Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
      Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) = 0 := by
    intro u a b c e z hnot
    by_cases ha : inF a = true
    · by_cases hua : inF (xor10 u a) = true
      · by_cases hb : inF b = true
        · by_cases hub : inF (xor10 u b) = true
          · by_cases hc : inF c = true
            · by_cases huc : inF (xor10 u c) = true
              · by_cases he : inF e = true
                · have hue : inF (xor10 u e) ≠ true := fun h => hnot ⟨ha, hua, hb, hub, hc, huc, he, h⟩
                  rw [Ecol_eq isRed d (xor10 z u) (xor10 z e), hxor, if_neg hue]; ring
                · rw [Ecol_eq isRed d z (xor10 z e), xor10_cancel_left, if_neg he]; ring
              · rw [Ecol_eq isRed d (xor10 z u) (xor10 z c), hxor, if_neg huc]; ring
            · rw [Ecol_eq isRed d z (xor10 z c), xor10_cancel_left, if_neg hc]; ring
          · rw [Ecol_eq isRed d (xor10 z u) (xor10 z b), hxor, if_neg hub]; ring
        · rw [Ecol_eq isRed d z (xor10 z b), xor10_cancel_left, if_neg hb]; ring
      · rw [Ecol_eq isRed d (xor10 z u) (xor10 z a), hxor, if_neg hua]; ring
    · rw [Ecol_eq isRed d z (xor10 z a), xor10_cancel_left, if_neg ha]; ring
  rw [← Finset.sum_subset (Finset.filter_subset (fun v : Fin 1024 => maskU.testBit v.val) Finset.univ)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hmu : maskU.testBit u.val = true := (Finset.mem_filter.mp hu).2
    have hpu : part10 u = false := maskU_imp_part10_false u hmu
    have hWshift : ∀ z a b c e,
        Wcol isRed p z (xor10 z u) *
        Wcol isRed p (xor10 z a) (xor10 z b) * Wcol isRed p (xor10 z a) (xor10 z c) *
        Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z c) *
        Wcol isRed p (xor10 z b) (xor10 z e) * Wcol isRed p (xor10 z c) (xor10 z e) =
        Wcol isRed p 0 u * Wcol isRed p a b * Wcol isRed p a c * Wcol isRed p a e *
        Wcol isRed p b c * Wcol isRed p b e * Wcol isRed p c e := fun z a b c e => by
      have h0 : ∀ x, Wcol isRed p z (xor10 z x) = Wcol isRed p 0 x := fun x => by
        simpa [xor10_zero] using Wcol_xor isRed p z 0 x
      simp only [Wcol_xor, h0]
    unfold evalD8L1Spec
    by_cases hok0u : okEdge isRed 0 u = true
    · simp only [hok0u, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Int.cast_sum, Finset.mul_sum]
      have hzero_abce : ∀ (a b c e : Fin 1024),
          ¬ ((inF a && inF (xor10 u a)) = true ∧ (inF b && inF (xor10 u b)) = true ∧
             (inF c && inF (xor10 u c)) = true ∧ (inF e && inF (xor10 u e)) = true) →
          (∑ z : Fin 1024,
            Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
            Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
            Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
            Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) *
            Wcol isRed p z (xor10 z u) *
            Wcol isRed p (xor10 z a) (xor10 z b) * Wcol isRed p (xor10 z a) (xor10 z c) *
            Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z c) *
            Wcol isRed p (xor10 z b) (xor10 z e) * Wcol isRed p (xor10 z c) (xor10 z e)) = 0 := by
        intro a b c e hnot
        refine Finset.sum_eq_zero fun z _ => ?_
        have hE0 := hE0_of u a b c e z (fun ⟨ha, hua, hb, hub, hc, huc, he, hue⟩ =>
          hnot ⟨by simp [ha, hua], by simp [hb, hub], by simp [hc, huc], by simp [he, hue]⟩)
        linear_combination (Wcol isRed p z (xor10 z u) *
          Wcol isRed p (xor10 z a) (xor10 z b) * Wcol isRed p (xor10 z a) (xor10 z c) *
          Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z c) *
          Wcol isRed p (xor10 z b) (xor10 z e) * Wcol isRed p (xor10 z c) (xor10 z e)) * hE0
      rw [← Finset.sum_subset (Finset.filter_subset (fun y : Fin 1024 => inF y && inF (xor10 u y)) Finset.univ)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        rw [Int.cast_sum, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.filter_subset (fun y : Fin 1024 => inF y && inF (xor10 u y)) Finset.univ)]
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hb' := (Finset.mem_filter.mp hb).2
          by_cases hab : okEdge isRed a b = true
          · simp only [hab, ↓reduceIte, Int.cast_sum, Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.filter_subset (fun y : Fin 1024 => inF y && inF (xor10 u y)) Finset.univ)]
            · refine Finset.sum_congr rfl fun c hc => ?_
              have hc' := (Finset.mem_filter.mp hc).2
              by_cases hacb : (okEdge isRed a c && okEdge isRed b c) = true
              · simp only [hacb, ↓reduceIte, Int.cast_sum, Finset.mul_sum]
                rw [← Finset.sum_subset (Finset.filter_subset (fun y : Fin 1024 => inF y && inF (xor10 u y)) Finset.univ)]
                · refine Finset.sum_congr rfl fun e he => ?_
                  have he' := (Finset.mem_filter.mp he).2
                  have hpull : ∀ z,
                      Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
                      Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
                      Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
                      Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) *
                      Wcol isRed p z (xor10 z u) *
                      Wcol isRed p (xor10 z a) (xor10 z b) * Wcol isRed p (xor10 z a) (xor10 z c) *
                      Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z c) *
                      Wcol isRed p (xor10 z b) (xor10 z e) * Wcol isRed p (xor10 z c) (xor10 z e) =
                      (Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
                       Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
                       Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
                       Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e)) *
                      (Wcol isRed p 0 u * Wcol isRed p a b * Wcol isRed p a c * Wcol isRed p a e *
                       Wcol isRed p b c * Wcol isRed p b e * Wcol isRed p c e) := fun z => by
                    have := hWshift z a b c e
                    linear_combination (Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
                      Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
                      Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
                      Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e)) * this
                  simp only [Bool.and_eq_true] at ha' hb' hc' he' hacb
                  simp_rw [hpull, ← Finset.sum_mul,
                    k24_E_sum_z isRed d u a b c e ha'.1 hb'.1 hc'.1 he'.1 ha'.2 hb'.2 hc'.2 he'.2]
                  have hnoF : ∀ x : Fin 1024, part10 x = false → inF x = false := fun x hx => by
                    cases h : inF x
                    · rfl
                    · have := inF_imp_part10 x h; rw [hx] at this; exact absurd this (by decide)
                  have hpa := inF_imp_part10 a ha'.1
                  have hpb := inF_imp_part10 b hb'.1
                  have hpc := inF_imp_part10 c hc'.1
                  have hpe := inF_imp_part10 e he'.1
                  have hfu := hnoF u hpu
                  have hfab : inF (xor10 a b) = false := hnoF (xor10 a b) (by rw [part10_xor, hpa, hpb]; rfl)
                  have hfac : inF (xor10 a c) = false := hnoF (xor10 a c) (by rw [part10_xor, hpa, hpc]; rfl)
                  have hfae : inF (xor10 a e) = false := hnoF (xor10 a e) (by rw [part10_xor, hpa, hpe]; rfl)
                  have hfbc : inF (xor10 b c) = false := hnoF (xor10 b c) (by rw [part10_xor, hpb, hpc]; rfl)
                  have hfbe : inF (xor10 b e) = false := hnoF (xor10 b e) (by rw [part10_xor, hpb, hpe]; rfl)
                  have hfce : inF (xor10 c e) = false := hnoF (xor10 c e) (by rw [part10_xor, hpc, hpe]; rfl)
                  rw [Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq]
                  simp only [hok0u, hab, hacb.1, hacb.2, zero_xor10, hfu, hfab, hfac, hfae, hfbc, hfbe, hfce,
                    Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
                  by_cases eae : okEdge isRed a e = true
                  · by_cases ebe : okEdge isRed b e = true
                    · by_cases ece : okEdge isRed c e = true
                      · simp [eae, ebe, ece]
                      · simp [eae, ebe, ece]
                    · simp [eae, ebe]
                  · simp [eae]
                · intro e _ he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
                  exact hzero_abce a b c e fun h => he h.2.2.2
              · have hacbf : (okEdge isRed a c && okEdge isRed b c) = false := Bool.eq_false_iff.mpr hacb
                simp only [hacbf, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
                have hW0 : Wcol isRed p a c * Wcol isRed p b c = 0 := by
                  simp only [Bool.and_eq_true, not_and] at hacb
                  by_cases eac : okEdge isRed a c = true
                  · rw [Wcol_eq isRed p b c, if_neg (hacb eac), mul_zero]
                  · rw [Wcol_eq isRed p a c, if_neg eac, zero_mul]
                refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
                have hW0z : Wcol isRed p (xor10 z a) (xor10 z c) * Wcol isRed p (xor10 z b) (xor10 z c) = 0 := by
                  rw [Wcol_xor, Wcol_xor]; exact hW0
                linear_combination (Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
                  Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
                  Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
                  Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) *
                  Wcol isRed p z (xor10 z u) * Wcol isRed p (xor10 z a) (xor10 z b) *
                  Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z e) *
                  Wcol isRed p (xor10 z c) (xor10 z e)) * hW0z
            · intro c _ hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact Finset.sum_eq_zero fun e _ => hzero_abce a b c e fun h => hc h.2.2.1
          · have habf : okEdge isRed a b = false := Bool.eq_false_iff.mpr hab
            simp only [habf, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
            have hW0 : Wcol isRed p (xor10 z a) (xor10 z b) = 0 := by rw [Wcol_xor, Wcol_eq, habf]; simp
            rw [hW0]; ring
        · intro b _ hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => hzero_abce a b c e fun h => hb h.2.1
      · intro a _ ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun e _ => hzero_abce a b c e fun h => ha h.1
    · have hokf : okEdge isRed 0 u = false := Bool.eq_false_iff.mpr hok0u
      simp only [hokf, Bool.not_false, ↓reduceIte, Int.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
      have hW0 : Wcol isRed p z (xor10 z u) = 0 := by
        have h := Wcol_xor isRed p z 0 u; rw [xor10_zero] at h
        rw [h, Wcol_eq, hokf]; simp
      rw [hW0]; ring
  · intro u _ hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun z _ => ?_
    have hE0 : Ecol isRed d z (xor10 z a) * Ecol isRed d z (xor10 z b) *
        Ecol isRed d z (xor10 z c) * Ecol isRed d z (xor10 z e) *
        Ecol isRed d (xor10 z u) (xor10 z a) * Ecol isRed d (xor10 z u) (xor10 z b) *
        Ecol isRed d (xor10 z u) (xor10 z c) * Ecol isRed d (xor10 z u) (xor10 z e) = 0 := by
      apply hE0_of; rintro ⟨ha, hua, _⟩
      apply hu
      have := inF_xor_mem_maskU a (xor10 u a) ha hua
      rwa [xor10_comm u a, xor10_cancel_left] at this
    linear_combination (Wcol isRed p z (xor10 z u) *
      Wcol isRed p (xor10 z a) (xor10 z b) * Wcol isRed p (xor10 z a) (xor10 z c) *
      Wcol isRed p (xor10 z a) (xor10 z e) * Wcol isRed p (xor10 z b) (xor10 z c) *
      Wcol isRed p (xor10 z b) (xor10 z e) * Wcol isRed p (xor10 z c) (xor10 z e)) * hE0

/-- Combined exact `K_{2,4}` perturbation sum for `(W1024 p, E2048 d)` and its complement! -/
theorem k24Sum_W1024_plus_compl (p d : ℝ) :
    k24Sum (W1024 p) (E2048 d) + k24Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      2 * (2 : ℝ) ^ 26 * d ^ 8 := by
  have hWt : Wcol true p = W1024 p := by funext x y; rfl
  have hEt : Ecol true d = E2048 d := by funext x y; rfl
  have hWf : Wcol false p = fun x y => 1 - W1024 p x y := by funext x y; rfl
  have hEf : Ecol false d = fun x y => -E2048 d x y := by funext x y; rfl
  have hR : k24Sum (W1024 p) (E2048 d) = 512 * d ^ 8 * (d8Spec true : ℝ) := by
    rw [← hWt, ← hEt]; exact k24Sum_Wcol_Ecol true p d
  have hB : k24Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      512 * d ^ 8 * (d8Spec false : ℝ) := by
    rw [← hWf, ← hEf]; exact k24Sum_Wcol_Ecol false p d
  have hvR : d8Spec true = 0 := d8Spec_eq_of_evalD8Tree true certTreeD6 _ evalD8_red
  have hvB : d8Spec false = 262144 := d8Spec_eq_of_evalD8Tree false certTreeD6 _ evalD8_blue
  rw [hR, hB, hvR, hvB]
  norm_num
  ring

end RamseyK6
