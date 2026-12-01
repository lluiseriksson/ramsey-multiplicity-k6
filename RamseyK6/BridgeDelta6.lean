import RamseyK6.BridgeDelta
import Mathlib.Tactic

namespace RamseyK6
open Finset BigOperators

/-! ### Part 3: Exact `Delta_6` Soundness (`c6Sum`) -/

def evalD6L2Spec (isRed : Bool) (x1 x2 : Fin 1024) : Z6 :=
  if !(okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) then 0
  else
    let kL := b2n (inF x1) + b2n (inF x2) + b2n (inF (xor10 x1 x2))
    let Y0 := Finset.univ.filter fun y : Fin 1024 => inF y && inF (xor10 x1 y) && okEdge isRed x2 y
    let Y1 := Finset.univ.filter fun y : Fin 1024 => inF (xor10 x1 y) && inF (xor10 x2 y) && okEdge isRed 0 y
    let Y2 := Finset.univ.filter fun y : Fin 1024 => inF y && inF (xor10 x2 y) && okEdge isRed x1 y
    ∑ y0 ∈ Y0, ∑ y1 ∈ Y1, if okEdge isRed y0 y1 then
      ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
        let s : Int :=
          signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
          signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
        Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
      else 0
    else 0

lemma popInt_diff_eq_sum (mp mn m : Nat) (S : Finset (Fin 1024)) (P : Fin 1024 → Bool) (b : Fin 1024 → Bool)
    (hp : ∀ v : Fin 1024, mp.testBit v.val = true ↔ v ∈ S ∧ P v = true ∧ b v = false)
    (hn : ∀ v : Fin 1024, mn.testBit v.val = true ↔ v ∈ S ∧ P v = true ∧ b v = true)
    (hm : Fin 1024 → Bool) (hm_eq : ∀ v : Fin 1024, m.testBit v.val = hm v) :
    popInt (mp &&& m) - popInt (mn &&& m) =
      ∑ v ∈ S, if (hm v && P v) = true then signInt (b v) else 0 := by
  rw [popInt_eq, popInt_eq, pop1024_eq, pop1024_eq]
  have hc1 : (Finset.univ.filter fun v : Fin 1024 => (mp &&& m).testBit v.val).card =
      (S.filter fun v => hm v && P v && !b v).card := by
    apply congrArg Finset.card; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
      hp, hm_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hS, hP, hb⟩, hhm⟩; exact ⟨hS, ⟨hhm, hP⟩, hb⟩
    · rintro ⟨hS, ⟨hhm, hP⟩, hb⟩; exact ⟨⟨hS, hP, hb⟩, hhm⟩
  have hc2 : (Finset.univ.filter fun v : Fin 1024 => (mn &&& m).testBit v.val).card =
      (S.filter fun v => hm v && P v && b v).card := by
    apply congrArg Finset.card; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
      hn, hm_eq]
    constructor
    · rintro ⟨⟨hS, hP, hb⟩, hhm⟩; exact ⟨hS, ⟨hhm, hP⟩, hb⟩
    · rintro ⟨hS, ⟨hhm, hP⟩, hb⟩; exact ⟨⟨hS, hP, hb⟩, hhm⟩
  rw [hc1, hc2, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hm v <;> cases P v <;> cases b v <;> simp [signInt]

private lemma evalD6L2Core_eq (isRed : Bool) (x1 x2 : Fin 1024) (kL : Nat)
    (y0_list y1_list y2_list : List (Fin 1024))
    (Y0 Y1 Y2 : Finset (Fin 1024))
    (hnd0 : y0_list.Nodup) (hmem0 : ∀ v, v ∈ y0_list ↔ v ∈ Y0)
    (hnd1 : y1_list.Nodup) (hmem1 : ∀ v, v ∈ y1_list ↔ v ∈ Y1)
    (hmem2 : ∀ v, v ∈ y2_list ↔ v ∈ Y2) :
    evalD6L2Core isRed x1 x2 kL y0_list y1_list y2_list =
      ∑ y0 ∈ Y0, ∑ y1 ∈ Y1, if okEdge isRed y0 y1 then
        ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
          let s : Int :=
            signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
            signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
          Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
        else 0
      else 0 := by
  unfold evalD6L2Core
  by_cases hemp : (y0_list.isEmpty || y1_list.isEmpty || y2_list.isEmpty) = true
  · rw [if_pos hemp]
    simp only [Bool.or_eq_true, List.isEmpty_iff] at hemp
    rcases hemp with (h0 | h1) | h2
    · have hY0 : Y0 = ∅ := by ext v; rw [← hmem0, h0]; simp
      rw [hY0, Finset.sum_empty]; rfl
    · have hY1 : Y1 = ∅ := by ext v; rw [← hmem1, h1]; simp
      simp [hY1]; rfl
    · have hY2 : Y2 = ∅ := by ext v; rw [← hmem2, h2]; simp
      simp [hY2]; rfl
  · rw [if_neg hemp]
    -- Step 1: 8-mask fold invariant over `y2_list`
    let step8 (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) (y2 : Fin 1024) :=
      match st with
      | (a0, a1, a2, a3, b0, b1, b2, b3) =>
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
        (a0, a1, a2, a3, b0, b1, b2, b3)
    have hmask8 : ∀ (xs : List (Fin 1024)) (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) (v : Fin 1024),
          ((xs.foldl step8 st).1.testBit v.val = true ↔ st.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = false ∧ betaK3 x2 v = false)) ∧
          ((xs.foldl step8 st).2.1.testBit v.val = true ↔ st.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = false ∧ betaK3 x2 v = true)) ∧
          ((xs.foldl step8 st).2.2.1.testBit v.val = true ↔ st.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = true ∧ betaK3 x2 v = false)) ∧
          ((xs.foldl step8 st).2.2.2.1.testBit v.val = true ↔ st.2.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = true ∧ betaK3 x2 v = true)) ∧
          ((xs.foldl step8 st).2.2.2.2.1.testBit v.val = true ↔ st.2.2.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = false ∧ betaK3 v x2 = false)) ∧
          ((xs.foldl step8 st).2.2.2.2.2.1.testBit v.val = true ↔ st.2.2.2.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = false ∧ betaK3 v x2 = true)) ∧
          ((xs.foldl step8 st).2.2.2.2.2.2.1.testBit v.val = true ↔ st.2.2.2.2.2.2.1.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = true ∧ betaK3 v x2 = false)) ∧
          ((xs.foldl step8 st).2.2.2.2.2.2.2.testBit v.val = true ↔ st.2.2.2.2.2.2.2.testBit v.val = true ∨ (v ∈ xs ∧ inF (xor10 x1 v) = true ∧ betaK3 v x2 = true)) := by
      intro xs
      induction xs with
      | nil => intro st v; simp
      | cons y tl ih =>
        intro ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ v
        have hstep := ih (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y) v
        simp only [List.foldl_cons]
        have h1 : ∀ (c1 c2 : Bool) (m : Nat),
            ((if c1 then (if c2 then m ||| (1 <<< y.val) else m) else m).testBit v.val = true ↔
              m.testBit v.val = true ∨ (v = y ∧ c1 = true ∧ c2 = true)) := by
          intro c1 c2 m
          cases c1 <;> cases c2 <;>
            simp only [↓reduceIte, Bool.false_eq_true, and_false, or_false, and_true,
              testBit_or_single_delta, Bool.or_eq_true, decide_eq_true_eq]
        have hcomb : ∀ (P Q R : Prop), (P ∨ Q) ∨ R ↔ P ∨ (Q ∨ R) := fun _ _ _ => or_assoc
        have h8 : ∀ (m : Nat) (P : Fin 1024 → Prop) (c1 c2 : Bool),
            (c1 = true ∧ c2 = true ↔ P y) →
            ((if c1 then (if c2 then m ||| (1 <<< y.val) else m) else m).testBit v.val = true ∨ (v ∈ tl ∧ P v) ↔
             m.testBit v.val = true ∨ (v ∈ y :: tl ∧ P v)) := by
          intro m P c1 c2 hc
          rw [h1 c1 c2 m, List.mem_cons]
          constructor
          · rintro ((hm | ⟨rfl, h12⟩) | ⟨htl, hp⟩)
            · exact Or.inl hm
            · exact Or.inr ⟨Or.inl rfl, hc.mp h12⟩
            · exact Or.inr ⟨Or.inr htl, hp⟩
          · rintro (hm | ⟨rfl | htl, hp⟩)
            · exact Or.inl (Or.inl hm)
            · exact Or.inl (Or.inr ⟨rfl, hc.mpr hp⟩)
            · exact Or.inr ⟨htl, hp⟩
        -- Express each of the 8 projections of `step8` as a simple nested `if`!
        have hp1 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).1 =
            if !inF (xor10 x1 y) then (if !betaK3 x2 y then a0 ||| (1 <<< y.val) else a0) else a0 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 x2 y <;> rfl
        have hp2 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.1 =
            if !inF (xor10 x1 y) then (if betaK3 x2 y then a1 ||| (1 <<< y.val) else a1) else a1 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 x2 y <;> rfl
        have hp3 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.1 =
            if inF (xor10 x1 y) then (if !betaK3 x2 y then a2 ||| (1 <<< y.val) else a2) else a2 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 x2 y <;> rfl
        have hp4 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.2.1 =
            if inF (xor10 x1 y) then (if betaK3 x2 y then a3 ||| (1 <<< y.val) else a3) else a3 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 x2 y <;> rfl
        have hp5 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.2.2.1 =
            if !inF (xor10 x1 y) then (if !betaK3 y x2 then b0 ||| (1 <<< y.val) else b0) else b0 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 y x2 <;> rfl
        have hp6 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.2.2.2.1 =
            if !inF (xor10 x1 y) then (if betaK3 y x2 then b1 ||| (1 <<< y.val) else b1) else b1 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 y x2 <;> rfl
        have hp7 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.2.2.2.2.1 =
            if inF (xor10 x1 y) then (if !betaK3 y x2 then b2 ||| (1 <<< y.val) else b2) else b2 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 y x2 <;> rfl
        have hp8 : (step8 (a0, a1, a2, a3, b0, b1, b2, b3) y).2.2.2.2.2.2.2 =
            if inF (xor10 x1 y) then (if betaK3 y x2 then b3 ||| (1 <<< y.val) else b3) else b3 := by
          dsimp only [step8]; cases inF (xor10 x1 y) <;> cases betaK3 y x2 <;> rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hstep.1, hp1]; exact h8 a0 (fun v => inF (xor10 x1 v) = false ∧ betaK3 x2 v = false) (!inF (xor10 x1 y)) (!betaK3 x2 y) (by simp)
        · rw [hstep.2.1, hp2]; exact h8 a1 (fun v => inF (xor10 x1 v) = false ∧ betaK3 x2 v = true) (!inF (xor10 x1 y)) (betaK3 x2 y) (by simp)
        · rw [hstep.2.2.1, hp3]; exact h8 a2 (fun v => inF (xor10 x1 v) = true ∧ betaK3 x2 v = false) (inF (xor10 x1 y)) (!betaK3 x2 y) (by simp)
        · rw [hstep.2.2.2.1, hp4]; exact h8 a3 (fun v => inF (xor10 x1 v) = true ∧ betaK3 x2 v = true) (inF (xor10 x1 y)) (betaK3 x2 y) Iff.rfl
        · rw [hstep.2.2.2.2.1, hp5]; exact h8 b0 (fun v => inF (xor10 x1 v) = false ∧ betaK3 v x2 = false) (!inF (xor10 x1 y)) (!betaK3 y x2) (by simp)
        · rw [hstep.2.2.2.2.2.1, hp6]; exact h8 b1 (fun v => inF (xor10 x1 v) = false ∧ betaK3 v x2 = true) (!inF (xor10 x1 y)) (betaK3 y x2) (by simp)
        · rw [hstep.2.2.2.2.2.2.1, hp7]; exact h8 b2 (fun v => inF (xor10 x1 v) = true ∧ betaK3 v x2 = false) (inF (xor10 x1 y)) (!betaK3 y x2) (by simp)
        · rw [hstep.2.2.2.2.2.2.2, hp8]; exact h8 b3 (fun v => inF (xor10 x1 v) = true ∧ betaK3 v x2 = true) (inF (xor10 x1 y)) (betaK3 y x2) Iff.rfl
    set ms := y2_list.foldl step8 (0, 0, 0, 0, 0, 0, 0, 0)
    have hms := hmask8 y2_list (0, 0, 0, 0, 0, 0, 0, 0)
    -- Step 2: Inner (y0, y1) step equals the exact `∑ y2 ∈ Y2` term!
    have hinner_y1 : ∀ (y0 y1 : Fin 1024) (acc1 : Z6),
        (if !okEdge isRed y0 y1 then acc1
         else
           let m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
           let k01 := kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1)
           let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
           let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
           let d0 := sL01 * (popInt (ms.1 &&& m01) - popInt (ms.2.1 &&& m01)) +
                     sR01 * (popInt (ms.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.1 &&& m01))
           let d1 := sL01 * (popInt (ms.2.2.1 &&& m01) - popInt (ms.2.2.2.1 &&& m01)) +
                     sR01 * (popInt (ms.2.2.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.2.2 &&& m01))
           let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
           if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) =
        acc1 +
          if okEdge isRed y0 y1 then
            ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
              let s : Int :=
                signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
                signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
              Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
            else 0
          else 0 := by
      intro y0 y1 acc1
      by_cases h01 : okEdge isRed y0 y1 = true
      · simp only [h01, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hadd0 : ∀ (x : Z6) (k : Nat) (c : Int), (if c == 0 then x else x.addAt k c) = x + Z6.single k c := by
          intro x k c; by_cases hc : c = 0
          · subst hc; simp [Z6.single_zero]
          · simp [hc, Z6.addAt_eq_add_single]
        rw [hadd0, hadd0]
        set m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
        have hm01 : ∀ v : Fin 1024, m01.testBit v.val = (okEdge isRed y0 v && okEdge isRed y1 v) := fun v => by
          simp [m01, Nat.testBit_and, testBit_okEdgeMask]
        have hL0 := popInt_diff_eq_sum ms.1 ms.2.1 m01 Y2 (fun v => !inF (xor10 x1 v)) (fun v => betaK3 x2 v)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).1)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.1) _ hm01
        have hR0 := popInt_diff_eq_sum ms.2.2.2.2.1 ms.2.2.2.2.2.1 m01 Y2 (fun v => !inF (xor10 x1 v)) (fun v => betaK3 v x2)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.2.2.1)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.2.2.2.1) _ hm01
        have hL1 := popInt_diff_eq_sum ms.2.2.1 ms.2.2.2.1 m01 Y2 (fun v => inF (xor10 x1 v)) (fun v => betaK3 x2 v)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.1)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.2.1) _ hm01
        have hR1 := popInt_diff_eq_sum ms.2.2.2.2.2.2.1 ms.2.2.2.2.2.2.2 m01 Y2 (fun v => inF (xor10 x1 v)) (fun v => betaK3 v x2)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.2.2.2.2.1)
          (fun v => by simpa [Nat.zero_testBit, hmem2] using (hms v).2.2.2.2.2.2.2) _ hm01
        rw [hL0, hR0, hL1, hR1, add_assoc]
        congr 1
        apply Z6.ext_get; intro d
        rw [Z6.get_add, Z6.get_single, Z6.get_single, Z6.get_sum]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have hite_sum : ∀ (k : Nat) (g : Fin 1024 → Int),
            (if k = d.val then ∑ y2 ∈ Y2, g y2 else 0) = ∑ y2 ∈ Y2, if k = d.val then g y2 else 0 := by
          intro k g; by_cases hk : k = d.val <;> simp [hk]
        rw [hite_sum, hite_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y2 _ => ?_
        by_cases hok2 : (okEdge isRed y0 y2 && okEdge isRed y1 y2) = true
        · simp only [hok2, Bool.true_and, ↓reduceIte, Z6.get_single]
          have hmul_s : ∀ a b : Bool, (if a then (-1 : Int) else 1) * (if b then -1 else 1) = if xor a b then -1 else 1 := by decide
          cases hk2 : inF (xor10 x1 y2)
          · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, b2n, add_zero, mul_zero,
              ite_self, signInt, hmul_s]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, b2n, mul_zero, add_zero,
              zero_add, ite_self, signInt, hmul_s]
        · have hok2f : (okEdge isRed y0 y2 && okEdge isRed y1 y2) = false := Bool.eq_false_iff.mpr hok2
          simp [hok2f, Z6.get_zero]
      · have h01f : okEdge isRed y0 y1 = false := Bool.eq_false_iff.mpr h01
        simp [h01f]
    -- Step 3: Fold over `y1_list` and `y0_list`!
    have hfold_add : ∀ (l : List (Fin 1024)) (g : Fin 1024 → Z6) (init : Z6),
        l.foldl (fun a x => a + g x) init = init + (l.map g).sum := by
      intro l g
      induction l with
      | nil => intro init; simp
      | cons hd tl ih => intro init; simp [List.foldl_cons, ih, add_assoc]
    have hfold1 : ∀ (y0 : Fin 1024) (init : Z6),
        y1_list.foldl (fun acc1 y1 =>
          if !okEdge isRed y0 y1 then acc1
          else
            let m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
            let k01 := kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1)
            let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
            let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
            let d0 := sL01 * (popInt (ms.1 &&& m01) - popInt (ms.2.1 &&& m01)) +
                      sR01 * (popInt (ms.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.1 &&& m01))
            let d1 := sL01 * (popInt (ms.2.2.1 &&& m01) - popInt (ms.2.2.2.1 &&& m01)) +
                      sR01 * (popInt (ms.2.2.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.2.2 &&& m01))
            let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
            if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) init =
        init + ∑ y1 ∈ Y1, if okEdge isRed y0 y1 then
          ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
            let s : Int :=
              signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
              signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
            Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
          else 0
        else 0 := by
      intro y0 init
      have hfn : (fun acc1 y1 =>
          if !okEdge isRed y0 y1 then acc1
          else
            let m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
            let k01 := kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1)
            let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
            let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
            let d0 := sL01 * (popInt (ms.1 &&& m01) - popInt (ms.2.1 &&& m01)) +
                      sR01 * (popInt (ms.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.1 &&& m01))
            let d1 := sL01 * (popInt (ms.2.2.1 &&& m01) - popInt (ms.2.2.2.1 &&& m01)) +
                      sR01 * (popInt (ms.2.2.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.2.2 &&& m01))
            let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
            if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) =
          (fun acc1 y1 => acc1 +
            if okEdge isRed y0 y1 then
              ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
                let s : Int :=
                  signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
                  signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
                Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
              else 0
            else 0) := by
        funext acc1 y1; exact hinner_y1 y0 y1 acc1
      rw [hfn, hfold_add]
      congr 1
      rw [← List.sum_toFinset _ hnd1]
      apply Finset.sum_congr (by ext v; simp [hmem1]) (fun _ _ => rfl)
    have hfold0 : ∀ (init : Z6),
        y0_list.foldl (fun acc0 y0 =>
          y1_list.foldl (fun acc1 y1 =>
            if !okEdge isRed y0 y1 then acc1
            else
              let m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
              let k01 := kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1)
              let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
              let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
              let d0 := sL01 * (popInt (ms.1 &&& m01) - popInt (ms.2.1 &&& m01)) +
                        sR01 * (popInt (ms.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.1 &&& m01))
              let d1 := sL01 * (popInt (ms.2.2.1 &&& m01) - popInt (ms.2.2.2.1 &&& m01)) +
                        sR01 * (popInt (ms.2.2.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.2.2 &&& m01))
              let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
              if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) acc0) init =
        init + ∑ y0 ∈ Y0, ∑ y1 ∈ Y1, if okEdge isRed y0 y1 then
          ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
            let s : Int :=
              signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
              signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
            Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
          else 0
        else 0 := by
      intro init
      have hfn : (fun acc0 y0 =>
          y1_list.foldl (fun acc1 y1 =>
            if !okEdge isRed y0 y1 then acc1
            else
              let m01 := okEdgeMask isRed y0 &&& okEdgeMask isRed y1
              let k01 := kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1)
              let sL01 : Int := if xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1) then -1 else 1
              let sR01 : Int := if xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2) then -1 else 1
              let d0 := sL01 * (popInt (ms.1 &&& m01) - popInt (ms.2.1 &&& m01)) +
                        sR01 * (popInt (ms.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.1 &&& m01))
              let d1 := sL01 * (popInt (ms.2.2.1 &&& m01) - popInt (ms.2.2.2.1 &&& m01)) +
                        sR01 * (popInt (ms.2.2.2.2.2.2.1 &&& m01) - popInt (ms.2.2.2.2.2.2.2 &&& m01))
              let acc1 := if d0 == 0 then acc1 else acc1.addAt k01 d0
              if d1 == 0 then acc1 else acc1.addAt (k01 + 1) d1) acc0) =
          (fun acc0 y0 => acc0 + ∑ y1 ∈ Y1, if okEdge isRed y0 y1 then
            ∑ y2 ∈ Y2, if okEdge isRed y0 y2 && okEdge isRed y1 y2 then
              let s : Int :=
                signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
                signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2))
              Z6.single (kL + b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2))) s
            else 0
          else 0) := by
        funext acc0 y0; exact hfold1 y0 acc0
      rw [hfn, hfold_add]
      congr 1
      rw [← List.sum_toFinset _ hnd0]
      apply Finset.sum_congr (by ext v; simp [hmem0]) (fun _ _ => rfl)
    have hres := hfold0 Z6.zero
    change _ = 0 + _ at hres
    rw [zero_add] at hres
    exact hres

theorem evalD6L2_eq_spec (isRed : Bool) (x1 x2 : Fin 1024) :
    evalD6L2 isRed x1 x2 = evalD6L2Spec isRed x1 x2 := by
  unfold evalD6L2 evalD6L2Spec
  by_cases hok : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact evalD6L2Core_eq isRed x1 x2 _ _ _ _ _ _ _
      (extractMask_nodup _) (fun v => by
        rw [mem_extractMask_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_fMask,
          zero_xor10, testBit_okEdgeMask])
      (extractMask_nodup _) (fun v => by
        rw [mem_extractMask_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_fMask,
          testBit_okEdgeMask])
      (fun v => by
        rw [mem_extractMask_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_fMask,
          zero_xor10, testBit_okEdgeMask])
  · have hokf : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = false := Bool.eq_false_iff.mpr hok
    simp [hokf]; rfl

def d6HistSpec (isRed : Bool) : Z6 :=
  ∑ x1 ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val),
  ∑ x2 ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val),
    evalD6L2Spec isRed x1 x2

theorem d6HistSpec_eq_of_evalD6Tree (isRed : Bool) (tree : D6Tree1) (res : Z6)
    (heval : evalD6Tree isRed tree = some res) :
    d6HistSpec isRed = res := by
  let f2 (x1 x2 : Fin 1024) : Z6 :=
    if maskU.testBit x1.val && maskU.testBit x2.val then evalD6L2Spec isRed x1 x2 else 0
  let f1 (x1 : Fin 1024) : Z6 :=
    ∑ x2 ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val), f2 x1 x2
  have hinv_f2 : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
      (x1 x2 : Fin 1024), f2 x1 x2 = f2 (applySymWord w x1) (applySymWord w x2) := by
    intro fixed w hw x1 x2
    have hlt55 := okG19Word_lt55 fixed w hw
    have hlt56 := okG19Word_lt56 fixed w hw
    have h0 := applySymWord_zero w hlt55
    dsimp only [f2]
    rw [applyG19Word_maskU fixed w hw x1, applyG19Word_maskU fixed w hw x2]
    by_cases hm : (maskU.testBit x1.val && maskU.testBit x2.val) = true
    · simp only [hm, ↓reduceIte]
      simp only [Bool.and_eq_true] at hm
      have hsp1 : inSpanU x1 = true := maskU_imp_inSpanU x1 hm.1
      have hsp2 : inSpanU x2 = true := maskU_imp_inSpanU x2 hm.2
      dsimp only [evalD6L2Spec]
      have hok01 : okEdge isRed 0 (applySymWord w x1) = okEdge isRed 0 x1 := by
        simpa [h0] using applySymWord_okEdge isRed w hlt56 0 x1
      have hok02 : okEdge isRed 0 (applySymWord w x2) = okEdge isRed 0 x2 := by
        simpa [h0] using applySymWord_okEdge isRed w hlt56 0 x2
      have hok12 : okEdge isRed (applySymWord w x1) (applySymWord w x2) = okEdge isRed x1 x2 :=
        applySymWord_okEdge isRed w hlt56 x1 x2
      rw [hok01, hok02, hok12]
      by_cases hok : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hkL : b2n (inF (applySymWord w x1)) + b2n (inF (applySymWord w x2)) +
                   b2n (inF (xor10 (applySymWord w x1) (applySymWord w x2))) =
                   b2n (inF x1) + b2n (inF x2) + b2n (inF (xor10 x1 x2)) := by
          rw [applyG19Word_inF fixed w hw, applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56]
        refine sum_bij_G19 w _ _ _ _ (fun y => by
          rw [applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56, applySymWord_okEdge isRed w hlt56])
          fun y0 hy0 => ?_
        refine (sum_bij_G19 w _ _ _ _ (fun y => by
          have e0 : okEdge isRed 0 (applySymWord w y) = okEdge isRed 0 y := by
            simpa [h0] using applySymWord_okEdge isRed w hlt56 0 y
          rw [applySymWord_xor_inF w hlt56, applySymWord_xor_inF w hlt56, e0])
          fun y1 hy1 => ?_).symm
        rw [applySymWord_okEdge isRed w hlt56]
        by_cases h01' : okEdge isRed y0 y1 = true
        · simp only [h01', ↓reduceIte]
          refine (sum_bij_G19 w _ _ _ _ (fun y => by
            rw [applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56, applySymWord_okEdge isRed w hlt56])
            fun y2 hy2 => ?_).symm
          rw [applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56, hkL,
              applySymWord_xor_inF w hlt56, applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56]
          congr 1
          simp only [Bool.and_eq_true] at hy0 hy1 hy2
          have hsp01 : inSpanU (xor10 y0 y1) = true := by
            have h1 := inF_xor_inSpanU y0 (xor10 x1 y1) hy0.1.1 hy1.1.1
            have h2 := inSpanU_xor x1 (xor10 y0 (xor10 x1 y1)) hsp1 h1
            have heq : xor10 x1 (xor10 y0 (xor10 x1 y1)) = xor10 y0 y1 := by
              rw [xor10_comm y0 (xor10 x1 y1), xor10_assoc, xor10_cancel_left, xor10_comm]
            rwa [heq] at h2
          have hsp12 : inSpanU (xor10 y1 y2) = true := by
            have h1 := inF_xor_inSpanU (xor10 x2 y1) y2 hy1.1.2 hy2.1.1
            have h2 := inSpanU_xor x2 (xor10 (xor10 x2 y1) y2) hsp2 h1
            have heq : xor10 x2 (xor10 (xor10 x2 y1) y2) = xor10 y1 y2 := by
              rw [← xor10_assoc, xor10_cancel_left]
            rwa [heq] at h2
          have hLrew : ∀ a1 a2 b0 b1 b2,
              xor (xor (betaK3 a1 (xor10 b0 b1)) (betaK3 a2 b1)) (betaK3 a2 b2) =
              xor (betaK3 a1 (xor10 b0 b1)) (betaK3 a2 (xor10 b1 b2)) := fun a1 a2 b0 b1 b2 => by
            rw [Bool.xor_assoc, ← betaK3_xor_right]
          have hRrew : ∀ a1 a2 b0 b1 b2,
              xor (xor (betaK3 (xor10 b0 b1) a1) (betaK3 b1 a2)) (betaK3 b2 a2) =
              xor (betaK3 (xor10 b0 b1) a1) (betaK3 (xor10 b1 b2) a2) := fun a1 a2 b0 b1 b2 => by
            rw [Bool.xor_assoc, ← betaK3_xor_left]
          rw [hLrew, hRrew, hLrew, hRrew,
              ← applySymWord_linear w hlt55 y0 y1, ← applySymWord_linear w hlt55 y1 y2]
          rcases applyG19Word_betaK3 fixed w hw with hpres | htrans
          · rw [hpres x1 (xor10 y0 y1) hsp1 hsp01, hpres x2 (xor10 y1 y2) hsp2 hsp12,
                hpres (xor10 y0 y1) x1 hsp01 hsp1, hpres (xor10 y1 y2) x2 hsp12 hsp2]
          · rw [htrans x1 (xor10 y0 y1) hsp1 hsp01, htrans x2 (xor10 y1 y2) hsp2 hsp12,
                htrans (xor10 y0 y1) x1 hsp01 hsp1, htrans (xor10 y1 y2) x2 hsp12 hsp2]
            rw [add_comm (signInt _)]
        · have h01f : okEdge isRed y0 y1 = false := Bool.eq_false_iff.mpr h01'
          simp [h01f]
      · have hokf : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = false := Bool.eq_false_iff.mpr hok
        simp [hokf]
    · simp [hm]
  have hinv_f1 : ∀ (w : List Nat) (hw : okG19Word [] w = true) (x1 : Fin 1024),
      f1 x1 = f1 (applySymWord w x1) := by
    intro w hw x1
    dsimp only [f1]
    refine sum_bij_G19 w _ _ _ _ (fun y => applyG19Word_maskU [] w hw y)
      (fun x2 _ => (hinv_f2 [] w hw x1 x2).symm)
  have hspec_eq : d6HistSpec isRed =
      ∑ x1 ∈ Finset.univ.filter (fun v : Fin 1024 => maskU.testBit v.val), f1 x1 := by
    unfold d6HistSpec
    refine Finset.sum_congr rfl fun x1 hx1 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2
    dsimp only [f1]
    refine Finset.sum_congr rfl fun x2 hx2 => ?_
    have h2 := (Finset.mem_filter.mp hx2).2
    dsimp only [f2]; simp [h1, h2]
  unfold evalD6Tree at heval
  by_cases hc1 : checkOrbitPartition maskU (okG19Word []) applySymWord
      (tree.map fun (r1, m1, _) => (r1, m1)) = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hred1 := sum_mask_eq_of_checkOrbits maskU (okG19Word []) applySymWord _ f1
      (fun w x hw => hinv_f1 w hw x) hc1
    have hrep1 := orbit_rep_mem_or_zero maskU (okG19Word []) applySymWord _
      (fun w x hw => applyG19Word_maskU [] w hw x) hc1
    have hfold2 : ∀ (x1 : Fin 1024) (m1 : List (Nat × List Nat)) (o2 : OrbList) (init acc : Z6),
        (∀ p ∈ o2, ∀ (h : p.1 < 1024), p.2.length = 0 ∨ maskU.testBit p.1 = true) →
        (m1.length = 0 ∨ maskU.testBit x1.val = true) →
        o2.foldlM (fun acc2 (r2, m2) =>
          if h2 : r2 < 1024 then
            some (Z6.add acc2 (Z6.zsmul ((m1.length * m2.length : Nat) : Int) (evalD6L2 isRed x1 ⟨r2, h2⟩)))
          else none) init = some acc →
        acc = init + m1.length • (o2.map fun p => if h : p.1 < 1024 then p.2.length • f2 x1 ⟨p.1, h⟩ else 0).sum := by
      intro x1 m1 o2 init acc hrep2 hm1 hf
      induction o2 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r2, m2⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h2
        · simp only [bind, Option.bind_some] at hf
          have hih := ih _ (fun p hp => hrep2 p (List.mem_cons_of_mem _ hp)) hf
          rw [hih, List.map_cons, List.sum_cons, smul_add]
          simp only [h2, ↓reduceDIte]
          change (init + _) + _ = init + _
          rw [add_assoc]
          apply congrArg (init + ·)
          apply congrArg (· + _)
          rw [Z6.zsmul_natCast, mul_smul]
          by_cases hm1z : m1.length = 0
          · simp [hm1z]
          · by_cases hm2z : m2.length = 0
            · simp [hm2z]
            · have h1 := hm1.resolve_left hm1z
              have h2m := (hrep2 (r2, m2) (List.mem_cons_self) h2).resolve_left hm2z
              have hf2eq : f2 x1 ⟨r2, h2⟩ = evalD6L2 isRed x1 ⟨r2, h2⟩ := by
                dsimp only [f2]; rw [h1, h2m]; simp [evalD6L2_eq_spec]
              rw [hf2eq]
        · simp at hf
    have hfold1 : ∀ (t1 : D6Tree1) (init acc : Z6),
        (∀ p ∈ t1.map (fun (r1, m1, _) => (r1, m1)), ∀ (h : p.1 < 1024), p.2.length = 0 ∨ maskU.testBit p.1 = true) →
        t1.foldlM (fun acc1 (r1, m1, o2) =>
          if h1 : r1 < 1024 then
            let x1 : Fin 1024 := ⟨r1, h1⟩
            if !checkOrbitPartition maskU (okG19Word [x1]) applySymWord o2 then none
            else
              o2.foldlM (fun acc2 (r2, m2) =>
                if h2 : r2 < 1024 then
                  some (Z6.add acc2 (Z6.zsmul ((m1.length * m2.length : Nat) : Int) (evalD6L2 isRed x1 ⟨r2, h2⟩)))
                else none) acc1
          else none) init = some acc →
        acc = init + ((t1.map fun (r1, m1, _) => (r1, m1)).map fun p => if h : p.1 < 1024 then p.2.length • f1 ⟨p.1, h⟩ else 0).sum := by
      intro t1 init acc hrep hf
      induction t1 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r1, m1, o2⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h1 hc2
        · simp at hf
        · have hc2' : checkOrbitPartition maskU (okG19Word [⟨r1, h1⟩]) applySymWord o2 = true := by simpa using hc2
          rw [show (bind : Option Z6 → (Z6 → Option Z6) → Option Z6) = Option.bind from rfl, Option.bind_eq_some_iff] at hf
          obtain ⟨mid, ho2, hf⟩ := hf
          have hrep2 := orbit_rep_mem_or_zero maskU (okG19Word [⟨r1, h1⟩]) applySymWord o2
            (fun w y hw => applyG19Word_maskU [⟨r1, h1⟩] w hw y) hc2'
          have hm1 : m1.length = 0 ∨ maskU.testBit (⟨r1, h1⟩ : Fin 1024).val = true :=
            hrep (r1, m1) (by simp) h1
          have hmid := hfold2 ⟨r1, h1⟩ m1 o2 init mid hrep2 hm1 ho2
          have hred2 := sum_mask_eq_of_checkOrbits maskU (okG19Word [⟨r1, h1⟩]) applySymWord o2
            (f2 ⟨r1, h1⟩) (fun w y hw => by
              have hfix1 : applySymWord w ⟨r1, h1⟩ = ⟨r1, h1⟩ := applyG19Word_fixes [⟨r1, h1⟩] w hw _ (by simp)
              simpa [hfix1] using hinv_f2 [⟨r1, h1⟩] w hw ⟨r1, h1⟩ y) hc2'
          have hih := ih mid (fun p hp => hrep p (List.mem_cons_of_mem _ hp)) hf
          rw [hih, hmid, ← hred2, List.map_cons, List.map_cons, List.sum_cons]
          simp only [h1, ↓reduceDIte, add_assoc]; rfl
        · simp at hf
    have hres := hfold1 tree Z6.zero res hrep1 heval
    rw [hspec_eq, hred1, hres]
    change _ = 0 + _; rw [zero_add]
  · have hcf : checkOrbitPartition maskU (okG19Word []) applySymWord
        (tree.map fun (r1, m1, _) => (r1, m1)) = false := Bool.eq_false_iff.mpr hc1
    simp [hcf] at heval

private lemma c6_E_sum_z (isRed : Bool) (d : ℝ) (x1 x2 y0 y1 y2 : Fin 1024)
    (h0 : inF y0 = true) (h01 : inF (xor10 x1 y0) = true)
    (h11 : inF (xor10 x1 y1) = true) (h21 : inF (xor10 x2 y1) = true)
    (h22 : inF (xor10 x2 y2) = true) (h2 : inF y2 = true) :
    ∑ z : Fin 1024,
      Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
      Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
      Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z =
    512 * d ^ 6 * ((signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
                    signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2)) : Int) : ℝ) := by
  have hpy0 : part10 y0 = true := inF_imp_part10 y0 h0
  have hpy01 : part10 (xor10 x1 y0) = true := inF_imp_part10 _ h01
  have hpx1 : part10 x1 = false := by rw [part10_xor, hpy0] at hpy01; cases h : part10 x1 <;> simp_all
  have hpy11 : part10 (xor10 x1 y1) = true := inF_imp_part10 _ h11
  have hpy1 : part10 y1 = true := by rw [part10_xor, hpx1] at hpy11; cases h : part10 y1 <;> simp_all
  have hpy21 : part10 (xor10 x2 y1) = true := inF_imp_part10 _ h21
  have hpx2 : part10 x2 = false := by rw [part10_xor, hpy1] at hpy21; cases h : part10 x2 <;> simp_all
  have hpy2 : part10 y2 = true := inF_imp_part10 y2 h2
  have hxor : ∀ z a b : Fin 1024, xor10 (xor10 z a) (xor10 z b) = xor10 a b := fun z a b => by
    rw [xor10_assoc, xor10_comm a (xor10 z b), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hterm : ∀ z : Fin 1024,
      Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
      Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
      Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z =
      d ^ 6 * if part10 z = false then
        (signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) : ℝ)
      else
        (signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2)) : ℝ) := by
    intro z
    rw [Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq,
        xor10_cancel_left, hxor, xor10_comm y0 x1, hxor, hxor, xor10_comm y1 x2, hxor,
        xor10_comm (xor10 z y2) z, xor10_cancel_left, h0, h01, h11, h21, h22, h2]
    simp only [↓reduceIte]
    have hpm6 : ((if isRed then (1 : ℝ) else -1) ^ 6) = 1 := by cases isRed <;> norm_num
    have hmul : ∀ (s1 s2 s3 s4 s5 s6 : Int),
        ((if isRed then (1 : ℝ) else -1) * d * (s1 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s2 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s3 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s4 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s5 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s6 : ℝ)) =
        d ^ 6 * ((s1 * s2 * s3 * s4 * s5 * s6 : Int) : ℝ) := by
      intro s1 s2 s3 s4 s5 s6
      push_cast
      calc _ = ((if isRed then (1 : ℝ) else -1) ^ 6) * d ^ 6 * ((s1 : ℝ) * s2 * s3 * s4 * s5 * s6) := by ring
        _ = d ^ 6 * ((s1 : ℝ) * s2 * s3 * s4 * s5 * s6) := by rw [hpm6, one_mul]
    rw [hmul]; congr 1
    cases hpz : part10 z
    · have pz0 : part10 (xor10 z y0) = true := by rw [part10_xor, hpz, hpy0]; rfl
      have px1 : part10 (xor10 z x1) = false := by rw [part10_xor, hpz, hpx1]; rfl
      have pz1 : part10 (xor10 z y1) = true := by rw [part10_xor, hpz, hpy1]; rfl
      have px2 : part10 (xor10 z x2) = false := by rw [part10_xor, hpz, hpx2]; rfl
      have pz2 : part10 (xor10 z y2) = true := by rw [part10_xor, hpz, hpy2]; rfl
      simp only [pz0, px1, pz1, px2, pz2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat rw [← signInt_xor]
      congr 1; congr 1
      have h1 : xor (betaK3 z (xor10 z y0)) (betaK3 (xor10 z x1) (xor10 z y0)) = betaK3 x1 (xor10 z y0) := by
        rw [← betaK3_xor_left, xor10_cancel_left]
      have h2 : xor (betaK3 (xor10 z x1) (xor10 z y1)) (betaK3 (xor10 z x2) (xor10 z y1)) =
          betaK3 (xor10 x1 x2) (xor10 z y1) := by
        rw [← betaK3_xor_left, hxor]
      have h3 : xor (betaK3 (xor10 z x2) (xor10 z y2)) (betaK3 z (xor10 z y2)) = betaK3 x2 (xor10 z y2) := by
        rw [← betaK3_xor_left, xor10_comm (xor10 z x2) z, xor10_cancel_left]
      have hgrp : ∀ a b c d e f : Bool, xor (xor (xor (xor (xor a b) c) d) e) f = xor (xor (xor a b) (xor c d)) (xor e f) := by
        decide
      rw [hgrp, h1, h2, h3, betaK3_xor_right, betaK3_xor_right, betaK3_xor_right, betaK3_xor_left, betaK3_xor_left]
      have hcan : ∀ a1 a2 b1 b2 c1 c2 : Bool,
          xor (xor (xor a1 b1) (xor (xor a1 a2) (xor b2 c1))) (xor a2 c2) =
          xor (xor (xor b1 b2) c1) c2 := by
        decide
      rw [hcan, ← betaK3_xor_right]
    · have pz0 : part10 (xor10 z y0) = false := by rw [part10_xor, hpz, hpy0]; rfl
      have px1 : part10 (xor10 z x1) = true := by rw [part10_xor, hpz, hpx1]; rfl
      have pz1 : part10 (xor10 z y1) = false := by rw [part10_xor, hpz, hpy1]; rfl
      have px2 : part10 (xor10 z x2) = true := by rw [part10_xor, hpz, hpx2]; rfl
      have pz2 : part10 (xor10 z y2) = false := by rw [part10_xor, hpz, hpy2]; rfl
      simp only [pz0, px1, pz1, px2, pz2, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      repeat rw [← signInt_xor]
      congr 1; congr 1
      have h1 : xor (betaK3 (xor10 z y0) z) (betaK3 (xor10 z y0) (xor10 z x1)) = betaK3 (xor10 z y0) x1 := by
        rw [← betaK3_xor_right, xor10_cancel_left]
      have h2 : xor (betaK3 (xor10 z y1) (xor10 z x1)) (betaK3 (xor10 z y1) (xor10 z x2)) =
          betaK3 (xor10 z y1) (xor10 x1 x2) := by
        rw [← betaK3_xor_right, hxor]
      have h3 : xor (betaK3 (xor10 z y2) (xor10 z x2)) (betaK3 (xor10 z y2) z) = betaK3 (xor10 z y2) x2 := by
        rw [← betaK3_xor_right, xor10_comm (xor10 z x2) z, xor10_cancel_left]
      have hgrp : ∀ a b c d e f : Bool, xor (xor (xor (xor (xor a b) c) d) e) f = xor (xor (xor a b) (xor c d)) (xor e f) := by
        decide
      rw [hgrp, h1, h2, h3, betaK3_xor_left, betaK3_xor_left, betaK3_xor_left, betaK3_xor_right, betaK3_xor_right]
      have hcan : ∀ a1 a2 b1 b2 c1 c2 : Bool,
          xor (xor (xor a1 b1) (xor (xor a1 a2) (xor b2 c1))) (xor a2 c2) =
          xor (xor (xor b1 b2) c1) c2 := by
        decide
      rw [hcan, ← betaK3_xor_left]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsplit : (∑ z : Fin 1024,
      if part10 z = false then
        (signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) : ℝ)
      else
        (signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2)) : ℝ)) =
      512 * ((signInt (xor (xor (betaK3 x1 (xor10 y0 y1)) (betaK3 x2 y1)) (betaK3 x2 y2)) +
              signInt (xor (xor (betaK3 (xor10 y0 y1) x1) (betaK3 y1 x2)) (betaK3 y2 x2)) : Int) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card = 512 := part10_card_false
    have hc2 : (Finset.univ.filter fun z : Fin 1024 => ¬ part10 z = false).card = 512 := by
      convert part10_card_true using 2; ext z; cases part10 z <;> simp
    rw [hc1, hc2]; push_cast; ring
  rw [hsplit]; ring

theorem c6Sum_Wcol_Ecol (isRed : Bool) (p d : ℝ) :
    c6Sum (Wcol isRed p) (Ecol isRed d) =
      512 * d ^ 6 * Z6.evalPoly (d6HistSpec isRed) (rcol isRed p) := by
  unfold c6Sum c6Term
  -- Re-index `(x 0, x 1, x 2, x 3, x 4, x 5) = (z, z⊕y0, z⊕x1, z⊕y1, z⊕x2, z⊕y2)`
  let e : (Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024) ≃ (Fin 6 → Fin 1024) :=
    { toFun := fun ⟨x1, x2, y0, y1, y2, z⟩ =>
        ![z, xor10 z y0, xor10 z x1, xor10 z y1, xor10 z x2, xor10 z y2]
      invFun := fun x =>
        (xor10 (x 0) (x 2), xor10 (x 0) (x 4), xor10 (x 0) (x 1), xor10 (x 0) (x 3), xor10 (x 0) (x 5), x 0)
      left_inv := fun ⟨x1, x2, y0, y1, y2, z⟩ => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, xor10_cancel_left]
      right_inv := fun x => by
        funext i; fin_cases i <;> simp [xor10_cancel_left] }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold d6HistSpec
  rw [Z6.evalPoly_sum]; simp_rw [Z6.evalPoly_sum, Finset.mul_sum]
  have hxor : ∀ z a b : Fin 1024, xor10 (xor10 z a) (xor10 z b) = xor10 a b := fun z a b => by
    rw [xor10_assoc, xor10_comm a (xor10 z b), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hE0_of : ∀ (x1 x2 y0 y1 y2 z : Fin 1024),
      ¬ (inF y0 = true ∧ inF (xor10 x1 y0) = true ∧ inF (xor10 x1 y1) = true ∧
         inF (xor10 x2 y1) = true ∧ inF (xor10 x2 y2) = true ∧ inF y2 = true) →
      Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
      Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
      Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z = 0 := by
    intro x1 x2 y0 y1 y2 z hnot
    by_cases h0 : inF y0 = true
    · by_cases h01 : inF (xor10 x1 y0) = true
      · by_cases h11 : inF (xor10 x1 y1) = true
        · by_cases h21 : inF (xor10 x2 y1) = true
          · by_cases h22 : inF (xor10 x2 y2) = true
            · have h2 : inF y2 ≠ true := fun h => hnot ⟨h0, h01, h11, h21, h22, h⟩
              rw [Ecol_eq isRed d (xor10 z y2) z, xor10_comm (xor10 z y2) z, xor10_cancel_left, if_neg h2]; ring
            · rw [Ecol_eq isRed d (xor10 z x2) (xor10 z y2), hxor, if_neg h22]; ring
          · rw [Ecol_eq isRed d (xor10 z y1) (xor10 z x2), hxor, xor10_comm y1 x2, if_neg h21]; ring
        · rw [Ecol_eq isRed d (xor10 z x1) (xor10 z y1), hxor, if_neg h11]; ring
      · rw [Ecol_eq isRed d (xor10 z y0) (xor10 z x1), hxor, xor10_comm y0 x1, if_neg h01]; ring
    · rw [Ecol_eq isRed d z (xor10 z y0), xor10_cancel_left, if_neg h0]; ring
  have hzero_x1x2 : ∀ (x1 x2 : Fin 1024),
      ¬ (maskU.testBit x1.val = true ∧ maskU.testBit x2.val = true) →
      (∑ y0 : Fin 1024, ∑ y1 : Fin 1024, ∑ y2 : Fin 1024, ∑ z : Fin 1024,
        Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
        Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
        Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z *
        Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
        Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
        Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
        Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2)) = 0 := by
    intro x1 x2 hnot
    refine Finset.sum_eq_zero fun y0 _ => Finset.sum_eq_zero fun y1 _ =>
      Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun z _ => ?_
    have hE0 : Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
        Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
        Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z = 0 := by
      apply hE0_of; rintro ⟨h0, h01, _, _, h22, h2⟩
      apply hnot; constructor
      · have := inF_xor_mem_maskU y0 (xor10 x1 y0) h0 h01
        rwa [xor10_comm x1 y0, xor10_cancel_left] at this
      · have := inF_xor_mem_maskU y2 (xor10 x2 y2) h2 h22
        rwa [xor10_comm x2 y2, xor10_cancel_left] at this
    rw [show Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
          Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
          Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z *
          Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
          Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2) =
        (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
          Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
          Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) *
        (Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
          Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2)) by ring,
        hE0, zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun v : Fin 1024 => maskU.testBit v.val) Finset.univ)]
  · refine Finset.sum_congr rfl fun x1 hx1 => ?_
    have hm1 : maskU.testBit x1.val = true := (Finset.mem_filter.mp hx1).2
    rw [← Finset.sum_subset (Finset.filter_subset (fun v : Fin 1024 => maskU.testBit v.val) Finset.univ)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have hm2 : maskU.testBit x2.val = true := (Finset.mem_filter.mp hx2).2
      have hWshift : ∀ z y0 y1 y2,
          Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
          Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
          Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2) =
          Wcol isRed p 0 x1 * Wcol isRed p 0 y1 * Wcol isRed p 0 x2 *
          Wcol isRed p y0 y1 * Wcol isRed p y0 x2 * Wcol isRed p y0 y2 *
          Wcol isRed p x1 x2 * Wcol isRed p x1 y2 * Wcol isRed p y1 y2 := fun z y0 y1 y2 => by
        have h0 : ∀ a, Wcol isRed p z (xor10 z a) = Wcol isRed p 0 a := fun a => by
          simpa [xor10_zero] using Wcol_xor isRed p z 0 a
        simp only [Wcol_xor, h0]
      unfold evalD6L2Spec
      by_cases hokL : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = true
      · simp only [hokL, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Z6.evalPoly_sum]; simp_rw [Z6.evalPoly_sum, Finset.mul_sum]
        have hzero_y : ∀ (y0 y1 y2 : Fin 1024),
            ¬ ((inF y0 && inF (xor10 x1 y0) && okEdge isRed x2 y0) = true ∧
               (inF (xor10 x1 y1) && inF (xor10 x2 y1) && okEdge isRed 0 y1) = true ∧
               (inF y2 && inF (xor10 x2 y2) && okEdge isRed x1 y2) = true) →
            (∑ z : Fin 1024,
              Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
              Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
              Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z *
              Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
              Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
              Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
              Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2)) = 0 := by
          intro y0 y1 y2 hnot
          refine Finset.sum_eq_zero fun z _ => ?_
          have hpull :
              Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
              Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
              Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z *
              Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
              Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
              Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
              Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2) =
              (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
               Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
               Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) *
              (Wcol isRed p 0 x1 * Wcol isRed p 0 y1 * Wcol isRed p 0 x2 *
               Wcol isRed p y0 y1 * Wcol isRed p y0 x2 * Wcol isRed p y0 y2 *
               Wcol isRed p x1 x2 * Wcol isRed p x1 y2 * Wcol isRed p y1 y2) := by
            have := hWshift z y0 y1 y2
            linear_combination (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
              Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
              Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) * this
          rw [hpull]
          by_cases hE : inF y0 = true ∧ inF (xor10 x1 y0) = true ∧ inF (xor10 x1 y1) = true ∧
                        inF (xor10 x2 y1) = true ∧ inF (xor10 x2 y2) = true ∧ inF y2 = true
          · simp only [Bool.and_eq_true] at hnot
            by_cases e0 : okEdge isRed x2 y0 = true
            · by_cases e1 : okEdge isRed 0 y1 = true
              · have e2 : okEdge isRed x1 y2 ≠ true := fun h =>
                  hnot ⟨⟨⟨hE.1, hE.2.1⟩, e0⟩, ⟨⟨hE.2.2.1, hE.2.2.2.1⟩, e1⟩, ⟨⟨hE.2.2.2.2.2, hE.2.2.2.2.1⟩, h⟩⟩
                rw [Wcol_eq isRed p x1 y2, if_neg e2]; ring
              · rw [Wcol_eq isRed p 0 y1, if_neg e1]; ring
            · rw [Wcol_eq isRed p y0 x2, okEdge_symm, if_neg e0]; ring
          · rw [hE0_of x1 x2 y0 y1 y2 z hE, zero_mul]
        rw [← Finset.sum_subset (Finset.filter_subset
          (fun y : Fin 1024 => inF y && inF (xor10 x1 y) && okEdge isRed x2 y) Finset.univ)]
        · refine Finset.sum_congr rfl fun y0 hy0 => ?_
          have hy0' := (Finset.mem_filter.mp hy0).2
          rw [← Finset.sum_subset (Finset.filter_subset
            (fun y : Fin 1024 => inF (xor10 x1 y) && inF (xor10 x2 y) && okEdge isRed 0 y) Finset.univ)]
          · refine Finset.sum_congr rfl fun y1 hy1 => ?_
            have hy1' := (Finset.mem_filter.mp hy1).2
            by_cases h01 : okEdge isRed y0 y1 = true
            · simp only [h01, ↓reduceIte]
              rw [Z6.evalPoly_sum, Finset.mul_sum]
              rw [← Finset.sum_subset (Finset.filter_subset
                (fun y : Fin 1024 => inF y && inF (xor10 x2 y) && okEdge isRed x1 y) Finset.univ)]
              · refine Finset.sum_congr rfl fun y2 hy2 => ?_
                have hy2' := (Finset.mem_filter.mp hy2).2
                have hpull : ∀ z,
                    Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
                    Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
                    Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z *
                    Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
                    Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
                    Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
                    Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2) =
                    (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
                     Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
                     Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) *
                    (Wcol isRed p 0 x1 * Wcol isRed p 0 y1 * Wcol isRed p 0 x2 *
                     Wcol isRed p y0 y1 * Wcol isRed p y0 x2 * Wcol isRed p y0 y2 *
                     Wcol isRed p x1 x2 * Wcol isRed p x1 y2 * Wcol isRed p y1 y2) := fun z => by
                  have := hWshift z y0 y1 y2
                  linear_combination (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
                    Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
                    Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) * this
                simp only [Bool.and_eq_true] at hokL hy0' hy1' hy2'
                simp_rw [hpull, ← Finset.sum_mul,
                  c6_E_sum_z isRed d x1 x2 y0 y1 y2 hy0'.1.1 hy0'.1.2 hy1'.1.1 hy1'.1.2 hy2'.1.2 hy2'.1.1]
                -- Evaluate the 9 `Wcol` factors!
                have hpx1 : part10 x1 = false := maskU_imp_part10_false x1 hm1
                have hpx2 : part10 x2 = false := maskU_imp_part10_false x2 hm2
                have hpy0 : part10 y0 = true := inF_imp_part10 y0 hy0'.1.1
                have hpy1 : part10 y1 = true := by
                  have := inF_imp_part10 _ hy1'.1.1; rw [part10_xor, hpx1] at this; cases h : part10 y1 <;> simp_all
                have hpy2 : part10 y2 = true := inF_imp_part10 y2 hy2'.1.1
                have hnoF : ∀ u : Fin 1024, part10 u = false → inF u = false := fun u hu => by
                  cases h : inF u
                  · rfl
                  · have := inF_imp_part10 u h; rw [hu] at this; exact absurd this (by decide)
                have hf01 : inF (xor10 y0 y1) = false := hnoF _ (by rw [part10_xor, hpy0, hpy1]; rfl)
                have hf02 : inF (xor10 y0 y2) = false := hnoF _ (by rw [part10_xor, hpy0, hpy2]; rfl)
                have hf12 : inF (xor10 y1 y2) = false := hnoF _ (by rw [part10_xor, hpy1, hpy2]; rfl)
                have hfx1 : inF x1 = false := hnoF _ hpx1
                have hfx2 : inF x2 = false := hnoF _ hpx2
                have hfx12 : inF (xor10 x1 x2) = false := hnoF _ (by rw [part10_xor, hpx1, hpx2]; rfl)
                have hW9 : Wcol isRed p 0 x1 * Wcol isRed p 0 y1 * Wcol isRed p 0 x2 *
                    Wcol isRed p y0 y1 * Wcol isRed p y0 x2 * Wcol isRed p y0 y2 *
                    Wcol isRed p x1 x2 * Wcol isRed p x1 y2 * Wcol isRed p y1 y2 =
                    if (okEdge isRed y0 y2 && okEdge isRed y1 y2) = true then
                      (rcol isRed p) ^ (b2n (inF x1) + b2n (inF x2) + b2n (inF (xor10 x1 x2)) +
                        b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2)))
                    else 0 := by
                  have hpow : ∀ b : Bool, (if b = true then rcol isRed p else 1) = (rcol isRed p) ^ b2n b := fun b => by
                    cases b <;> simp [b2n]
                  have he_y0x2 : okEdge isRed y0 x2 = true := by rw [okEdge_symm]; exact hy0'.2
                  rw [Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq]
                  simp only [hokL.1.1, hokL.1.2, hokL.2, hy1'.2, h01, he_y0x2, hy2'.2,
                    zero_xor10, hf01, hf02, hf12, hfx1, hfx2, hfx12, xor10_comm y0 x2,
                    Bool.false_eq_true, ↓reduceIte, b2n, hpow]
                  by_cases h02 : okEdge isRed y0 y2 = true
                  · by_cases h12 : okEdge isRed y1 y2 = true
                    · simp only [h02, h12, Bool.and_self, ↓reduceIte, zero_add, pow_add]; ring
                    · simp [h02, h12]
                  · simp [h02]
                rw [hW9]
                by_cases h2ok : (okEdge isRed y0 y2 && okEdge isRed y1 y2) = true
                · simp only [h2ok, ↓reduceIte]
                  have hlt6 : b2n (inF x1) + b2n (inF x2) + b2n (inF (xor10 x1 x2)) +
                      b2n (inF (xor10 x2 y0)) + b2n (inF y1) + b2n (inF (xor10 x1 y2)) < 6 := by
                    simp only [hfx1, hfx2, hfx12, b2n, Bool.false_eq_true, ↓reduceIte]
                    split_ifs <;> omega
                  rw [Z6.evalPoly_single _ hlt6]; ring
                · simp [h2ok, Z6.evalPoly_zero]
              · intro y2 _ hy2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy2
                exact hzero_y y0 y1 y2 fun h => hy2 h.2.2
            · have h01f : okEdge isRed y0 y1 = false := Bool.eq_false_iff.mpr h01
              simp only [h01f, Bool.false_eq_true, ↓reduceIte, Z6.evalPoly_zero, mul_zero]
              refine Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun z _ => ?_
              have hW0 : Wcol isRed p (xor10 z y0) (xor10 z y1) = 0 := by
                rw [Wcol_xor, Wcol_eq, h01f]; simp
              rw [hW0]; ring
          · intro y1 _ hy1; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1
            exact Finset.sum_eq_zero fun y2 _ => hzero_y y0 y1 y2 fun h => hy1 h.2.1
        · intro y0 _ hy0; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy0
          exact Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => hzero_y y0 y1 y2 fun h => hy0 h.1
      · have hokLf : (okEdge isRed 0 x1 && okEdge isRed 0 x2 && okEdge isRed x1 x2) = false := Bool.eq_false_iff.mpr hokL
        simp only [hokLf, Bool.not_false, ↓reduceIte, Z6.evalPoly_zero, mul_zero]
        have hW0 : Wcol isRed p 0 x1 * Wcol isRed p 0 x2 * Wcol isRed p x1 x2 = 0 := by
          simp only [Bool.and_eq_true, not_and] at hokL
          by_cases e01 : okEdge isRed 0 x1 = true
          · by_cases e02 : okEdge isRed 0 x2 = true
            · rw [Wcol_eq isRed p x1 x2, if_neg (hokL ⟨e01, e02⟩)]; ring
            · rw [Wcol_eq isRed p 0 x2, if_neg e02]; ring
          · rw [Wcol_eq isRed p 0 x1, if_neg e01]; ring
        refine Finset.sum_eq_zero fun y0 _ => Finset.sum_eq_zero fun y1 _ =>
          Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun z _ => ?_
        have hpull :
            Wcol isRed p z (xor10 z x1) * Wcol isRed p z (xor10 z y1) * Wcol isRed p z (xor10 z x2) *
            Wcol isRed p (xor10 z y0) (xor10 z y1) * Wcol isRed p (xor10 z y0) (xor10 z x2) *
            Wcol isRed p (xor10 z y0) (xor10 z y2) * Wcol isRed p (xor10 z x1) (xor10 z x2) *
            Wcol isRed p (xor10 z x1) (xor10 z y2) * Wcol isRed p (xor10 z y1) (xor10 z y2) = 0 := by
          rw [hWshift]
          linear_combination (Wcol isRed p 0 y1 * Wcol isRed p y0 y1 * Wcol isRed p y0 x2 *
            Wcol isRed p y0 y2 * Wcol isRed p x1 y2 * Wcol isRed p y1 y2) * hW0
        linear_combination (Ecol isRed d z (xor10 z y0) * Ecol isRed d (xor10 z y0) (xor10 z x1) *
          Ecol isRed d (xor10 z x1) (xor10 z y1) * Ecol isRed d (xor10 z y1) (xor10 z x2) *
          Ecol isRed d (xor10 z x2) (xor10 z y2) * Ecol isRed d (xor10 z y2) z) * hpull
    · intro x2 _ hx2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      exact hzero_x1x2 x1 x2 fun h => hx2 h.2
  · intro x1 _ hx1; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact Finset.sum_eq_zero fun x2 _ => hzero_x1x2 x1 x2 fun h => hx1 h.1

/-- Combined exact `C_6` perturbation sum for `(W1024 p, E2048 d)` and its complement! -/
theorem c6Sum_W1024_plus_compl (p d : ℝ) :
    c6Sum (W1024 p) (E2048 d) + c6Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      2 * (1 - p) ^ 3 * (2 : ℝ) ^ 26 * d ^ 6 := by
  have hWt : Wcol true p = W1024 p := by funext x y; rfl
  have hEt : Ecol true d = E2048 d := by funext x y; rfl
  have hWf : Wcol false p = fun x y => 1 - W1024 p x y := by funext x y; rfl
  have hEf : Ecol false d = fun x y => -E2048 d x y := by funext x y; rfl
  have hR : c6Sum (W1024 p) (E2048 d) = 512 * d ^ 6 * Z6.evalPoly (d6HistSpec true) p := by
    rw [← hWt, ← hEt]; exact c6Sum_Wcol_Ecol true p d
  have hB : c6Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      512 * d ^ 6 * Z6.evalPoly (d6HistSpec false) (1 - p) := by
    rw [← hWf, ← hEf]; exact c6Sum_Wcol_Ecol false p d
  have hvR : d6HistSpec true = ⟨0, 0, 0, 0, 0, 0⟩ :=
    d6HistSpec_eq_of_evalD6Tree true certTreeD6 _ evalD6_red
  have hvB : d6HistSpec false = ⟨0, 0, 0, 262144, 0, 0⟩ :=
    d6HistSpec_eq_of_evalD6Tree false certTreeD6 _ evalD6_blue
  rw [hR, hB, hvR, hvB]
  unfold Z6.evalPoly
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Z6.get]
  norm_num
  ring

end RamseyK6
