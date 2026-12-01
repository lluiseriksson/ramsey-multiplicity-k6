import RamseyK6.VO10BaseF
import Mathlib.Tactic

/-!
# Exact Soundness Bridge for the 1024-Block Base Polynomial `Phi_6(W_{1024}(p))`

Connects the kernel-verified evaluations in `VO10Base.lean` and `VO10BaseF.lean` to the exact
graphon clique sum:

  `cliqueSum 6 (W1024 p) + cliqueSum 6 (fun x y => 1 - W1024 p x y) =`
  `(931698 - 439335 * p + 332640 * p ^ 2 - 48990 * p ^ 3 + 31500 * p ^ 4`
  ` - 8667 * p ^ 5 + 3180 * p ^ 6 - 960 * p ^ 7 + 210 * p ^ 8 - 20 * p ^ 9) * 2 ^ 26`.
-/

namespace RamseyK6

open Finset BigOperators

/-! ### Part 1: Properties of `applySymWord` -/

private lemma applySymWord_rev_cancel : ∀ (w : List Nat) (x : Fin 1024),
    applySymWord w.reverse (applySymWord w x) = x := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons gi tl ih =>
    intro x
    simp only [applySymWord, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    have h1 := ih (symFGen gi x)
    simp only [applySymWord] at h1
    rw [h1, symFGen_invol]

lemma applySymWord_bijective (w : List Nat) : Function.Bijective (applySymWord w) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨applySymWord w.reverse, applySymWord_rev_cancel w, ?_⟩
  intro x
  have h := applySymWord_rev_cancel w.reverse x
  simpa using h

lemma applySymWord_xor_Q10 (w : List Nat) (hw : w.all (fun gi => decide (gi < 56)) = true)
    (x y : Fin 1024) :
    Q10 (xor10 (applySymWord w x) (applySymWord w y)) = Q10 (xor10 x y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons gi tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [applySymWord, List.foldl_cons]
    change Q10 (xor10 (applySymWord tl (symFGen gi x)) (applySymWord tl (symFGen gi y))) = _
    rw [ih hw.2, symFGen_xor_Q10 gi hw.1]

lemma applySymWord_xor_inF (w : List Nat) (hw : w.all (fun gi => decide (gi < 56)) = true)
    (x y : Fin 1024) :
    inF (xor10 (applySymWord w x) (applySymWord w y)) = inF (xor10 x y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons gi tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [applySymWord, List.foldl_cons]
    change inF (xor10 (applySymWord tl (symFGen gi x)) (applySymWord tl (symFGen gi y))) = _
    rw [ih hw.2, symFGen_xor_inF gi hw.1]

lemma applySymWord_linear (w : List Nat) (hw : w.all (fun gi => decide (gi < 55)) = true)
    (x y : Fin 1024) :
    applySymWord w (xor10 x y) = xor10 (applySymWord w x) (applySymWord w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons gi tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [applySymWord, List.foldl_cons]
    change applySymWord tl (symFGen gi (xor10 x y)) = _
    rw [symFGen_linear gi hw.1]; exact ih hw.2 _ _

lemma applySymWord_zero (w : List Nat) (hw : w.all (fun gi => decide (gi < 55)) = true) :
    applySymWord w 0 = 0 := by
  have h := applySymWord_linear w hw 0 0
  rw [xor10_self] at h
  rw [h, xor10_self]

lemma applySymWord_ok256_lt56 (fixed : List (Fin 1024)) (w : List Nat)
    (hw : okSymF256Word fixed w = true) : w.all (fun gi => decide (gi < 56)) = true := by
  rw [List.all_eq_true]
  intro gi hgi
  have h := List.all_eq_true.mp hw gi hgi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact decide_eq_true h.1.1

lemma applySymWord_ok256_fixes (fixed : List (Fin 1024)) (w : List Nat)
    (hw : okSymF256Word fixed w = true) (u : Fin 1024) (hu : u ∈ fixed) :
    applySymWord w u = u := by
  induction w with
  | nil => rfl
  | cons gi tl ih =>
    simp only [okSymF256Word, List.all_cons, Bool.and_eq_true] at hw
    simp only [applySymWord, List.foldl_cons]
    have hfix : symFGen gi u = u := beq_iff_eq.mp (List.all_eq_true.mp hw.1.2 u hu)
    rw [hfix]; exact ih hw.2

lemma applySymWord_ok256_pair (fixed : List (Fin 1024)) (w : List Nat)
    (hw : okSymF256Word fixed w = true) :
    (applySymWord w 0 = 0 ∧ applySymWord w 256 = 256) ∨
    (applySymWord w 0 = 256 ∧ applySymWord w 256 = 0) := by
  -- Prove by induction keeping the invariant `(a, b) ∈ {(0, 256), (256, 0)}`!
  have hgen : ∀ gi, gi ∈ w →
      (symFGen gi 0 = 0 ∧ symFGen gi 256 = 256) ∨
      (symFGen gi 0 = 256 ∧ symFGen gi 256 = 0) := by
    intro gi hgi
    have h := List.all_eq_true.mp hw gi hgi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h55 : gi < 55
    · left
      simp only [h55, ↓reduceIte, beq_iff_eq] at h
      exact ⟨symFGen_zero gi h55, h.1.2⟩
    · right
      have h55eq : gi = 55 := by omega
      subst h55eq
      constructor <;> decide
  have hfold : ∀ (l : List Nat) (a b : Fin 1024),
      (∀ gi ∈ l, (symFGen gi 0 = 0 ∧ symFGen gi 256 = 256) ∨ (symFGen gi 0 = 256 ∧ symFGen gi 256 = 0)) →
      ((a = 0 ∧ b = 256) ∨ (a = 256 ∧ b = 0)) →
      ((l.foldl (fun u gi => symFGen gi u) a = 0 ∧ l.foldl (fun u gi => symFGen gi u) b = 256) ∨
       (l.foldl (fun u gi => symFGen gi u) a = 256 ∧ l.foldl (fun u gi => symFGen gi u) b = 0)) := by
    intro l
    induction l with
    | nil => intro a b _ hab; exact hab
    | cons gi tl ih =>
      intro a b hg hab
      simp only [List.foldl_cons]
      apply ih _ _ (fun g hg' => hg g (by simp [hg']))
      rcases hg gi (by simp) with ⟨h0, h256⟩ | ⟨h0, h256⟩ <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨h0, h256⟩
      · right; exact ⟨h256, h0⟩
      · right; exact ⟨h0, h256⟩
      · left; exact ⟨h256, h0⟩
  exact hfold w 0 256 hgen (Or.inl ⟨rfl, rfl⟩)

lemma applySymWord_okEdge (isRed : Bool) (w : List Nat)
    (hw : w.all (fun gi => decide (gi < 56)) = true) (x y : Fin 1024) :
    okEdge isRed (applySymWord w x) (applySymWord w y) = okEdge isRed x y := by
  unfold okEdge
  rw [applySymWord_xor_Q10 w hw, applySymWord_xor_inF w hw]

/-! ### Part 2: Exact Soundness of `histEdgeL2` and `evalFTree` -/

/-- Exact 10-bucket histogram of `(v4, v5)` for fixed `(0, 256, r2, r3)`. -/
def histEdgeL2Spec (isRed : Bool) (r2 r3 : Fin 1024) : H10 :=
  let nb3 := Finset.univ.filter fun v : Fin 1024 =>
    okEdge isRed 0 v && okEdge isRed 256 v && okEdge isRed r2 v && okEdge isRed r3 v
  let d_base := 1 + b2n (inF r2) + b2n (inF (xor10 256 r2)) +
                b2n (inF r3) + b2n (inF (xor10 256 r3)) + b2n (inF (xor10 r2 r3))
  ∑ v4 ∈ nb3, ∑ v5 ∈ nb3,
    if okEdge isRed v4 v5 then
      H10.single (d_base + degF4 r2 r3 v4 + degF4 r2 r3 v5 + b2n (inF (xor10 v4 v5))) 1
    else 0

/-- Exact 10-bucket histogram of `(v2, v3, v4, v5)` anchored at F-edge `(0, 256)`. -/
def histFrom0256 (isRed : Bool) : H10 :=
  ∑ r2 ∈ Finset.univ.filter (fun v : Fin 1024 => okEdge isRed 0 v && okEdge isRed 256 v),
  ∑ r3 ∈ Finset.univ.filter (fun v : Fin 1024 => okEdge isRed 0 v && okEdge isRed 256 v && okEdge isRed r2 v),
    histEdgeL2Spec isRed r2 r3

/-- Helper: bit test of `m ||| (1 <<< v.val)` on `Fin 1024`. -/
private lemma testBit_or_single (m : Nat) (v i : Fin 1024) :
    (m ||| (1 <<< v.val)).testBit i.val = (m.testBit i.val || decide (i = v)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases heq : i = v
  · subst heq; simp
  · have hne : i.val ≠ v.val := fun h => heq (Fin.ext h)
    by_cases hle : v.val ≤ i.val
    · have htb : (1 : Nat).testBit (i.val - v.val) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
      simp [heq, hle, htb]
    · simp [heq, hle]

-- General soundness lemma for `histEdgeL2Core` parameterized by free `d_base` and `nb3` (O(1) kernel check!).
private lemma histEdgeL2Core_eq (isRed : Bool) (r2 r3 : Fin 1024) (d_base : Nat)
    (nb3 : List (Fin 1024)) (nb3_fin : Finset (Fin 1024))
    (hnd : nb3.Nodup) (hnb3_mem : ∀ v : Fin 1024, v ∈ nb3 ↔ v ∈ nb3_fin) :
    histEdgeL2Core isRed r2 r3 d_base nb3 =
    ∑ v4 ∈ nb3_fin, ∑ v5 ∈ nb3_fin,
      if okEdge isRed v4 v5 then
        H10.single (d_base + degF4 r2 r3 v4 + degF4 r2 r3 v5 + b2n (inF (xor10 v4 v5))) 1
      else 0 := by
  rw [histEdgeL2Core.eq_def]
  -- Characterize the 5-bucket foldl!
  let bucketStep := fun (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                              Nat × Nat × Nat × Nat × Nat) (v : Fin 1024) =>
    let (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) := st
    let bit := 1 <<< v.val
    match degF4 r2 r3 v with
    | 0 => (v :: l0, l1, l2, l3, l4, m0 ||| bit, m1, m2, m3, m4)
    | 1 => (l0, v :: l1, l2, l3, l4, m0, m1 ||| bit, m2, m3, m4)
    | 2 => (l0, l1, v :: l2, l3, l4, m0, m1, m2 ||| bit, m3, m4)
    | 3 => (l0, l1, l2, v :: l3, l4, m0, m1, m2, m3 ||| bit, m4)
    | _ => (l0, l1, l2, l3, v :: l4, m0, m1, m2, m3, m4 ||| bit)
  let getL (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                 Nat × Nat × Nat × Nat × Nat) (k : Fin 5) : List (Fin 1024) :=
    match k.val with | 0 => st.1 | 1 => st.2.1 | 2 => st.2.2.1 | 3 => st.2.2.2.1 | _ => st.2.2.2.2.1
  let getM (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                 Nat × Nat × Nat × Nat × Nat) (k : Fin 5) : Nat :=
    match k.val with | 0 => st.2.2.2.2.2.1 | 1 => st.2.2.2.2.2.2.1 | 2 => st.2.2.2.2.2.2.2.1
                     | 3 => st.2.2.2.2.2.2.2.2.1 | _ => st.2.2.2.2.2.2.2.2.2
  have hbuck : ∀ (xs : List (Fin 1024)) (st0 : _) ,
      xs.Nodup →
      (∀ k : Fin 5, (getL st0 k).Nodup ∧ (∀ v ∈ getL st0 k, v ∉ xs) ∧
        (∀ v : Fin 1024, (getM st0 k).testBit v.val = true ↔ v ∈ getL st0 k)) →
      ∀ k : Fin 5, (getL (xs.foldl bucketStep st0) k).Nodup ∧
        (∀ v : Fin 1024, v ∈ getL (xs.foldl bucketStep st0) k ↔ (v ∈ getL st0 k ∨ (v ∈ xs ∧ degF4 r2 r3 v = k.val))) ∧
        (∀ v : Fin 1024, (getM (xs.foldl bucketStep st0) k).testBit v.val = true ↔ v ∈ getL (xs.foldl bucketStep st0) k) := by
    intro xs
    induction xs with
    | nil =>
      intro st0 _ h0 k
      exact ⟨(h0 k).1, fun v => by simp, (h0 k).2.2⟩
    | cons x tl ih =>
      intro st0 hnd h0
      rw [List.nodup_cons] at hnd
      have hst1 : ∀ k : Fin 5, (getL (bucketStep st0 x) k).Nodup ∧
          (∀ v ∈ getL (bucketStep st0 x) k, v ∉ tl) ∧
          (∀ v : Fin 1024, (getM (bucketStep st0 x) k).testBit v.val = true ↔ v ∈ getL (bucketStep st0 x) k) := by
        intro k
        obtain ⟨hnd0, hnot0, hbit0⟩ := h0 k
        have hdle := degF4_le_four r2 r3 x
        have hcases : degF4 r2 r3 x = 0 ∨ degF4 r2 r3 x = 1 ∨ degF4 r2 r3 x = 2 ∨
                      degF4 r2 r3 x = 3 ∨ degF4 r2 r3 x = 4 := by omega
        rcases hcases with hd | hd | hd | hd | hd <;> fin_cases k <;>
          simp only [bucketStep, getL, getM, hd] at hnd0 hnot0 hbit0 ⊢
        all_goals
          first
          | exact ⟨hnd0, fun v hv htl => hnot0 v hv (List.mem_cons_of_mem x htl), hbit0⟩
          | exact ⟨List.nodup_cons.mpr ⟨fun hx => hnot0 x hx (List.mem_cons_self ..), hnd0⟩,
              fun v hv => (List.mem_cons.mp hv).elim (fun hvx => hvx ▸ hnd.1) (fun h htl => hnot0 v h (List.mem_cons_of_mem x htl)),
              fun v => by rw [testBit_or_single, Bool.or_eq_true, decide_eq_true_eq, hbit0 v, List.mem_cons]; tauto⟩
      have hrec := ih (bucketStep st0 x) hnd.2 hst1
      intro k
      obtain ⟨h1, h2, h3⟩ := hrec k
      refine ⟨h1, fun v => ?_, h3⟩
      rw [List.foldl_cons, h2 v]
      have hmem1 : v ∈ getL (bucketStep st0 x) k ↔ (v ∈ getL st0 k ∨ (v = x ∧ degF4 r2 r3 v = k.val)) := by
        have hdle := degF4_le_four r2 r3 x
        have hcases : degF4 r2 r3 x = 0 ∨ degF4 r2 r3 x = 1 ∨ degF4 r2 r3 x = 2 ∨
                      degF4 r2 r3 x = 3 ∨ degF4 r2 r3 x = 4 := by omega
        rcases hcases with hd | hd | hd | hd | hd <;> fin_cases k <;>
          simp only [bucketStep, getL, hd, List.mem_cons]
        all_goals
          first
          | exact ⟨Or.inl, fun h => h.elim id (fun ⟨hvx, hdeg⟩ => by subst hvx; omega)⟩
          | exact ⟨fun h => h.elim (fun hvx => Or.inr ⟨hvx, hvx ▸ hd⟩) Or.inl,
                   fun h => h.elim Or.inr (fun ⟨hvx, _⟩ => Or.inl hvx)⟩
      rw [hmem1, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, hd⟩) | ⟨htl, hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hd⟩
        · exact Or.inr ⟨Or.inr htl, hd⟩
      · rintro (h | ⟨rfl | htl, hd⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨rfl, hd⟩)
        · exact Or.inr ⟨htl, hd⟩
  set st := nb3.foldl bucketStep ([], [], [], [], [], 0, 0, 0, 0, 0)
  have hst := hbuck nb3 ([], [], [], [], [], 0, 0, 0, 0, 0)
    hnd (fun k => by fin_cases k <;> simp [getL, getM, Nat.zero_testBit])
  -- Define exact Finset buckets S k
  let S (k : Fin 5) : Finset (Fin 1024) := nb3_fin.filter fun v => degF4 r2 r3 v = k.val
  have hL_eq : ∀ k : Fin 5, (getL st k).toFinset = S k := by
    intro k; ext v
    rw [List.mem_toFinset, (hst k).2.1 v]
    have hempty : v ∉ getL ([], [], [], [], [], 0, 0, 0, 0, 0) k := by fin_cases k <;> simp [getL]
    simp only [hempty, false_or, hnb3_mem, S, Finset.mem_filter]
  have hM_eq : ∀ (k : Fin 5) (v : Fin 1024), (getM st k).testBit v.val = true ↔ v ∈ S k := by
    intro k v; rw [(hst k).2.2 v, ← List.mem_toFinset, hL_eq k]
  -- Define exact bucket-pair H10 sum B k1 k2
  let B (k1 k2 : Fin 5) : H10 :=
    ∑ v4 ∈ S k1, ∑ v5 ∈ S k2,
      if okEdge isRed v4 v5 then
        H10.single (d_base + k1.val + k2.val + b2n (inF (xor10 v4 v5))) 1
      else 0
  have hB_symm : ∀ k1 k2 : Fin 5, B k2 k1 = B k1 k2 := by
    intro k1 k2
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v4 _ => Finset.sum_congr rfl fun v5 _ => ?_
    rw [okEdge_symm, xor10_comm]
    have hadd : d_base + k2.val + k1.val = d_base + k1.val + k2.val := by omega
    rw [hadd]
  -- Evaluate `histEdgeL2Pair isRed d_base k1.val k2.val (getL st k1) (getM st k2) acc`!
  have hpop0 : ∀ m : Nat, (if m == 0 then 0 else pop1024 m) = pop1024 m := by
    intro m; by_cases hm : m = 0
    · subst hm; rfl
    · simp [beq_false_of_ne hm]
  have hfold_pair : ∀ (lk : List (Fin 1024)) (mk : Nat) (a0 b0 : Nat),
      lk.foldl (fun (a, b) v4 =>
        let mnf := mk &&& nonFEdgeMask isRed v4
        let cnf := if mnf == 0 then 0 else pop1024 mnf
        let mf  := mk &&& fMask v4
        let cf  := if mf == 0 then 0 else pop1024 mf
        (a + cnf, b + cf)) (a0, b0) =
      (a0 + (lk.map fun v4 => pop1024 (mk &&& nonFEdgeMask isRed v4)).sum,
       b0 + (lk.map fun v4 => pop1024 (mk &&& fMask v4)).sum) := by
    intro lk mk
    induction lk with
    | nil => intro a0 b0; simp
    | cons v tl ih =>
      intro a0 b0
      rw [List.foldl_cons]
      have h := ih (a0 + pop1024 (mk &&& nonFEdgeMask isRed v)) (b0 + pop1024 (mk &&& fMask v))
      simp only [hpop0] at h ⊢
      rw [h]
      simp only [List.map_cons, List.sum_cons]
      ext <;> omega
  have hB_split : ∀ k1 k2 : Fin 5,
      B k1 k2 =
        H10.single (d_base + k1.val + k2.val)
          (((getL st k1).map fun v4 => pop1024 (getM st k2 &&& nonFEdgeMask isRed v4)).sum) +
        H10.single (d_base + k1.val + k2.val + 1)
          (((getL st k1).map fun v4 => pop1024 (getM st k2 &&& fMask v4)).sum) := by
    intro k1 k2
    -- Prove pointwise for each `d : Fin 10`!
    have hpt : ∀ (a b : H10), (∀ d : Fin 10, a.get d = b.get d) → a = b := by
      intro a b h; cases a; cases b
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
      simp only [H10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      congr
    apply hpt; intro d
    rw [H10.get_add, H10.get_single, H10.get_single]
    rw [← List.sum_toFinset _ (hst k1).1, ← List.sum_toFinset _ (hst k1).1, hL_eq k1]
    dsimp only [B]
    rw [H10.get_sum]
    simp_rw [H10.get_sum]
    have hinner : ∀ v4 ∈ S k1,
        (∑ v5 ∈ S k2, (if okEdge isRed v4 v5 then
          H10.single (d_base + k1.val + k2.val + b2n (inF (xor10 v4 v5))) 1 else 0).get d) =
        (if d_base + k1.val + k2.val = d.val then pop1024 (getM st k2 &&& nonFEdgeMask isRed v4) else 0) +
        (if d_base + k1.val + k2.val + 1 = d.val then pop1024 (getM st k2 &&& fMask v4) else 0) := by
      intro v4 _
      rw [pop1024_eq, pop1024_eq]
      have hc1 : (Finset.univ.filter fun i : Fin 1024 => (getM st k2 &&& nonFEdgeMask isRed v4).testBit i.val).card =
          ((S k2).filter (fun v5 => nonFEdge isRed v4 v5 = true)).card := by
        apply congrArg Finset.card; ext v5
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
          hM_eq k2 v5, testBit_nonFEdgeMask]
      have hc2 : (Finset.univ.filter fun i : Fin 1024 => (getM st k2 &&& fMask v4).testBit i.val).card =
          ((S k2).filter (fun v5 => inF (xor10 v4 v5) = true)).card := by
        apply congrArg Finset.card; ext v5
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
          hM_eq k2 v5, testBit_fMask]
      rw [hc1, hc2, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      have hterm : ∀ v5 ∈ S k2,
          (if okEdge isRed v4 v5 = true then
            H10.single (d_base + k1.val + k2.val + b2n (inF (xor10 v4 v5))) 1 else 0).get d =
          (if nonFEdge isRed v4 v5 = true then if d_base + k1.val + k2.val = d.val then 1 else 0 else 0) +
          (if inF (xor10 v4 v5) = true then if d_base + k1.val + k2.val + 1 = d.val then 1 else 0 else 0) := by
        intro v5 _
        obtain ⟨hiff, hdisj⟩ := okEdge_iff_disj isRed v4 v5
        by_cases hnf : nonFEdge isRed v4 v5 = true
        · have hf : inF (xor10 v4 v5) = false := Bool.eq_false_iff.mpr fun hf => hdisj ⟨hnf, hf⟩
          have hok : okEdge isRed v4 v5 = true := hiff.mpr (Or.inl hnf)
          simp [hok, hnf, hf, b2n, H10.get_single]
        · by_cases hf : inF (xor10 v4 v5) = true
          · have hok : okEdge isRed v4 v5 = true := hiff.mpr (Or.inr hf)
            simp [hok, hnf, hf, b2n, H10.get_single]
          · have hok : ¬ okEdge isRed v4 v5 = true := fun h => (hiff.mp h).elim hnf hf
            simp [hok, hnf, hf, H10.get_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases heq : d_base + k1.val + k2.val = d.val
        · simp only [heq, ↓reduceIte]; exact (Finset.sum_filter _ _).symm
        · simp only [heq, ↓reduceIte, ite_self, Finset.sum_const_zero]
      · by_cases heq : d_base + k1.val + k2.val + 1 = d.val
        · simp only [heq, ↓reduceIte]; exact (Finset.sum_filter _ _).symm
        · simp only [heq, ↓reduceIte, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases heq : d_base + k1.val + k2.val = d.val <;>
        simp only [heq, ↓reduceIte, Finset.sum_const_zero]
    · by_cases heq : d_base + k1.val + k2.val + 1 = d.val <;>
        simp only [heq, ↓reduceIte, Finset.sum_const_zero]
  have hsingle0 : ∀ k : Nat, H10.single k 0 = 0 := by
    intro k; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
  have hpairSum_eq : ∀ (k1 k2 : Fin 5) (acc : H10),
      histEdgeL2Pair isRed d_base k1.val k2.val (getL st k1) (getM st k2) acc =
      acc + (if k1 = k2 then 1 else 2) • B k1 k2 := by
    intro k1 k2 acc
    unfold histEdgeL2Pair
    by_cases hemp : (getM st k2 == 0 || (getL st k1).isEmpty) = true
    · rw [if_pos hemp]
      have hB0 : B k1 k2 = 0 := by
        rw [hB_split k1 k2]
        simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hemp
        rcases hemp with hm0 | hl0
        · have hpopz : ∀ v4, pop1024 (getM st k2 &&& v4) = 0 := fun v4 => by rw [hm0, Nat.zero_and]; rfl
          simp only [hpopz, List.sum_map_zero, hsingle0, add_zero]
        · simp only [hl0, List.map_nil, List.sum_nil, hsingle0, add_zero]
      rw [hB0, smul_zero, add_zero]
    · rw [if_neg hemp, hfold_pair]
      simp only [zero_add]
      have hadd0 : ∀ (x : H10) (k m c : Nat), (if c == 0 then x else x.addAt k (m * c)) = x + H10.single k (m * c) := by
        intro x k m c; by_cases hc : c = 0
        · subst hc; simp [hsingle0]
        · simp [hc, H10.addAt_eq_add_single]
      rw [hadd0, hadd0]
      have hsmul_single : ∀ (m k c : Nat), H10.single k (m * c) = m • H10.single k c := by
        intro m k c
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          (change _ = H10.smul _ _; simp [H10.single, H10.addAt, H10.zero, H10.smul])
      have hmult_eq : (if k1.val == k2.val then 1 else 2) = (if k1 = k2 then 1 else 2) := by
        by_cases h : k1 = k2
        · subst h; simp
        · have hne : k1.val ≠ k2.val := fun hv => h (Fin.ext hv)
          simp [h, beq_false_of_ne hne]
      simp only [hmult_eq, hsmul_single, hB_split k1 k2, smul_add, add_assoc]
  -- Rewrite the 15 `histEdgeL2Pair` calls directly (O(1) kernel check, zero unfolding of `histEdgeL2Pair`!)
  have hchain : ∀ (st' : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                         Nat × Nat × Nat × Nat × Nat),
      st' = st →
      (match st' with
       | (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) =>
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
         histEdgeL2Pair isRed d_base 4 4 l4 m4 acc) =
      ((if (0:Fin 5) = 0 then 1 else 2) • B 0 0) + ((if (0:Fin 5) = 1 then 1 else 2) • B 0 1) +
      ((if (0:Fin 5) = 2 then 1 else 2) • B 0 2) + ((if (0:Fin 5) = 3 then 1 else 2) • B 0 3) +
      ((if (0:Fin 5) = 4 then 1 else 2) • B 0 4) + ((if (1:Fin 5) = 1 then 1 else 2) • B 1 1) +
      ((if (1:Fin 5) = 2 then 1 else 2) • B 1 2) + ((if (1:Fin 5) = 3 then 1 else 2) • B 1 3) +
      ((if (1:Fin 5) = 4 then 1 else 2) • B 1 4) + ((if (2:Fin 5) = 2 then 1 else 2) • B 2 2) +
      ((if (2:Fin 5) = 3 then 1 else 2) • B 2 3) + ((if (2:Fin 5) = 4 then 1 else 2) • B 2 4) +
      ((if (3:Fin 5) = 3 then 1 else 2) • B 3 3) + ((if (3:Fin 5) = 4 then 1 else 2) • B 3 4) +
      ((if (4:Fin 5) = 4 then 1 else 2) • B 4 4) := by
    rintro ⟨l0, l1, l2, l3, l4, m0, m1, m2, m3, m4⟩ hst_eq
    have hp : ∀ k1 k2 : Fin 5, ∀ acc,
        histEdgeL2Pair isRed d_base k1.val k2.val
          (getL (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) k1)
          (getM (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) k2) acc =
        acc + (if k1 = k2 then 1 else 2) • B k1 k2 := fun k1 k2 acc => by
      rw [hst_eq]; exact hpairSum_eq k1 k2 acc
    dsimp only
    have e00 : ∀ acc, histEdgeL2Pair isRed d_base 0 0 l0 m0 acc = acc + (if (0:Fin 5) = 0 then 1 else 2) • B 0 0 := hp 0 0
    have e01 : ∀ acc, histEdgeL2Pair isRed d_base 0 1 l0 m1 acc = acc + (if (0:Fin 5) = 1 then 1 else 2) • B 0 1 := hp 0 1
    have e02 : ∀ acc, histEdgeL2Pair isRed d_base 0 2 l0 m2 acc = acc + (if (0:Fin 5) = 2 then 1 else 2) • B 0 2 := hp 0 2
    have e03 : ∀ acc, histEdgeL2Pair isRed d_base 0 3 l0 m3 acc = acc + (if (0:Fin 5) = 3 then 1 else 2) • B 0 3 := hp 0 3
    have e04 : ∀ acc, histEdgeL2Pair isRed d_base 0 4 l0 m4 acc = acc + (if (0:Fin 5) = 4 then 1 else 2) • B 0 4 := hp 0 4
    have e11 : ∀ acc, histEdgeL2Pair isRed d_base 1 1 l1 m1 acc = acc + (if (1:Fin 5) = 1 then 1 else 2) • B 1 1 := hp 1 1
    have e12 : ∀ acc, histEdgeL2Pair isRed d_base 1 2 l1 m2 acc = acc + (if (1:Fin 5) = 2 then 1 else 2) • B 1 2 := hp 1 2
    have e13 : ∀ acc, histEdgeL2Pair isRed d_base 1 3 l1 m3 acc = acc + (if (1:Fin 5) = 3 then 1 else 2) • B 1 3 := hp 1 3
    have e14 : ∀ acc, histEdgeL2Pair isRed d_base 1 4 l1 m4 acc = acc + (if (1:Fin 5) = 4 then 1 else 2) • B 1 4 := hp 1 4
    have e22 : ∀ acc, histEdgeL2Pair isRed d_base 2 2 l2 m2 acc = acc + (if (2:Fin 5) = 2 then 1 else 2) • B 2 2 := hp 2 2
    have e23 : ∀ acc, histEdgeL2Pair isRed d_base 2 3 l2 m3 acc = acc + (if (2:Fin 5) = 3 then 1 else 2) • B 2 3 := hp 2 3
    have e24 : ∀ acc, histEdgeL2Pair isRed d_base 2 4 l2 m4 acc = acc + (if (2:Fin 5) = 4 then 1 else 2) • B 2 4 := hp 2 4
    have e33 : ∀ acc, histEdgeL2Pair isRed d_base 3 3 l3 m3 acc = acc + (if (3:Fin 5) = 3 then 1 else 2) • B 3 3 := hp 3 3
    have e34 : ∀ acc, histEdgeL2Pair isRed d_base 3 4 l3 m4 acc = acc + (if (3:Fin 5) = 4 then 1 else 2) • B 3 4 := hp 3 4
    have e44 : ∀ acc, histEdgeL2Pair isRed d_base 4 4 l4 m4 acc = acc + (if (4:Fin 5) = 4 then 1 else 2) • B 4 4 := hp 4 4
    rw [e44, e34, e33, e24, e23, e22, e14, e13, e12, e11, e04, e03, e02, e01, e00]
    change 0 + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ = _
    rw [zero_add]
  refine Eq.trans (hchain _ rfl) ?_
  -- Expand RHS by partitioning nb3_fin into S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4!
  have hpart : ∀ (G : Fin 1024 → H10),
      ∑ v ∈ nb3_fin, G v = ∑ k : Fin 5, ∑ v ∈ S k, G v := by
    intro G
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := nb3_fin) (t := (Finset.univ : Finset (Fin 5)))
      (g := fun v => (⟨degF4 r2 r3 v, by have := degF4_le_four r2 r3 v; omega⟩ : Fin 5))
      (fun _ _ => Finset.mem_univ _) G).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [S, Fin.ext_iff]
  rw [hpart]
  have hrhs : ∑ k1 : Fin 5, ∑ v4 ∈ S k1, ∑ v5 ∈ nb3_fin,
        (if okEdge isRed v4 v5 then H10.single (d_base + degF4 r2 r3 v4 + degF4 r2 r3 v5 + b2n (inF (xor10 v4 v5))) 1 else 0) =
      ∑ k1 : Fin 5, ∑ k2 : Fin 5, B k1 k2 := by
    refine Finset.sum_congr rfl fun k1 _ => ?_
    trans ∑ v4 ∈ S k1, ∑ k2 : Fin 5, ∑ v5 ∈ S k2,
        (if okEdge isRed v4 v5 then H10.single (d_base + k1.val + k2.val + b2n (inF (xor10 v4 v5))) 1 else 0)
    · refine Finset.sum_congr rfl fun v4 hv4 => ?_
      rw [hpart]
      refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun v5 hv5 => ?_
      have hk1 : degF4 r2 r3 v4 = k1.val := (Finset.mem_filter.mp hv4).2
      have hk2 : degF4 r2 r3 v5 = k2.val := (Finset.mem_filter.mp hv5).2
      rw [hk1, hk2]
    · rw [Finset.sum_comm]
  rw [hrhs, Fin.sum_univ_five]
  simp only [Fin.sum_univ_five, Fin.reduceEq, ↓reduceIte, one_nsmul, two_nsmul]
  rw [hB_symm 1 0, hB_symm 2 0, hB_symm 3 0, hB_symm 4 0,
      hB_symm 2 1, hB_symm 3 1, hB_symm 4 1, hB_symm 3 2, hB_symm 4 2, hB_symm 4 3]
  abel

/-- Soundness of `histEdgeL2`: the fast SWAR evaluator equals `histEdgeL2Spec`! -/
theorem histEdgeL2_eq_spec (isRed : Bool) (r2 r3 : Fin 1024) :
    histEdgeL2 isRed r2 r3 = histEdgeL2Spec isRed r2 r3 :=
  histEdgeL2Core_eq isRed r2 r3 _ _ _ (extractMask_nodup _) (fun v => by
    rw [mem_extractMask_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_okEdgeMask])

/-- Soundness of `evalFTree`: proves `histFrom0256 isRed = res`! -/
theorem histFrom0256_eq_of_evalFTree (isRed : Bool) (tree : FTree1) (res : H10)
    (heval : evalFTree isRed tree = some res) :
    histFrom0256 isRed = res := by
  let f2 (r2 r3 : Fin 1024) : H10 := histEdgeL2Spec isRed r2 r3
  let f1 (r2 : Fin 1024) : H10 :=
    ∑ r3 ∈ Finset.univ.filter (fun v : Fin 1024 => (okEdgeMask isRed 0 &&& okEdgeMask isRed 256 &&& okEdgeMask isRed r2).testBit v.val),
      f2 r2 r3
  have hinv_0256_ok : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okSymF256Word fixed w = true) (v : Fin 1024),
      (okEdge isRed 0 (applySymWord w v) && okEdge isRed 256 (applySymWord w v)) =
      (okEdge isRed 0 v && okEdge isRed 256 v) := by
    intro fixed w hw v
    have hlt := applySymWord_ok256_lt56 fixed w hw
    have e1 := applySymWord_okEdge isRed w hlt 0 v
    have e2 := applySymWord_okEdge isRed w hlt 256 v
    rcases applySymWord_ok256_pair fixed w hw with ⟨h0, h256⟩ | ⟨h0, h256⟩
    · rw [h0] at e1; rw [h256] at e2; rw [e1, e2]
    · rw [h0] at e1; rw [h256] at e2; rw [e2, e1, Bool.and_comm]
  have hinv_0256_b2n : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okSymF256Word fixed w = true) (v : Fin 1024),
      b2n (inF (applySymWord w v)) + b2n (inF (xor10 256 (applySymWord w v))) =
      b2n (inF v) + b2n (inF (xor10 256 v)) := by
    intro fixed w hw v
    have hlt := applySymWord_ok256_lt56 fixed w hw
    rcases applySymWord_ok256_pair fixed w hw with ⟨h0, h256⟩ | ⟨h0, h256⟩
    · have e1 : inF (applySymWord w v) = inF v := by
        simpa [zero_xor10, h0] using applySymWord_xor_inF w hlt 0 v
      have e2 : inF (xor10 256 (applySymWord w v)) = inF (xor10 256 v) := by
        simpa [h256] using applySymWord_xor_inF w hlt 256 v
      rw [e1, e2]
    · have e1 : inF (applySymWord w v) = inF (xor10 256 v) := by
        simpa [zero_xor10, h256] using applySymWord_xor_inF w hlt 256 v
      have e2 : inF (xor10 256 (applySymWord w v)) = inF v := by
        simpa [zero_xor10, h0] using applySymWord_xor_inF w hlt 0 v
      rw [e1, e2, add_comm]
  have hsum_bij : ∀ (w : List Nat) (P Q : Fin 1024 → Bool) (g h : Fin 1024 → H10),
      (∀ x, Q (applySymWord w x) = P x) → (∀ x, h (applySymWord w x) = g x) →
      ∑ x ∈ Finset.univ.filter (fun x => P x), g x = ∑ y ∈ Finset.univ.filter (fun y => Q y), h y := by
    intro w P Q g h hPQ hgh
    let e := Equiv.ofBijective (applySymWord w) (applySymWord_bijective w)
    refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      change Q (applySymWord w x) = true; rw [hPQ, hx]
    · intro x1 _ x2 _ heq; exact e.injective heq
    · intro y hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have := hPQ (e.symm y)
      change Q (e (e.symm y)) = P (e.symm y) at this
      rw [e.apply_symm_apply] at this; rw [← this, hy]
    · intro x _; exact (hgh x).symm
  have hinv_f2 : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okSymF256Word fixed w = true) (r2 r3 : Fin 1024),
      f2 r2 r3 = f2 (applySymWord w r2) (applySymWord w r3) := by
    intro fixed w hw r2 r3
    have hlt := applySymWord_ok256_lt56 fixed w hw
    dsimp only [f2, histEdgeL2Spec]
    have hdb : 1 + b2n (inF (applySymWord w r2)) + b2n (inF (xor10 256 (applySymWord w r2))) +
               b2n (inF (applySymWord w r3)) + b2n (inF (xor10 256 (applySymWord w r3))) +
               b2n (inF (xor10 (applySymWord w r2) (applySymWord w r3))) =
               1 + b2n (inF r2) + b2n (inF (xor10 256 r2)) +
               b2n (inF r3) + b2n (inF (xor10 256 r3)) + b2n (inF (xor10 r2 r3)) := by
      have h1 := hinv_0256_b2n fixed w hw r2
      have h2 := hinv_0256_b2n fixed w hw r3
      have h3 := applySymWord_xor_inF w hlt r2 r3
      rw [h3]; omega
    have hdeg : ∀ v, degF4 (applySymWord w r2) (applySymWord w r3) (applySymWord w v) = degF4 r2 r3 v := by
      intro v; unfold degF4
      have h1 := hinv_0256_b2n fixed w hw v
      rw [applySymWord_xor_inF w hlt r2 v, applySymWord_xor_inF w hlt r3 v]
      omega
    have hnb_inv : ∀ v,
        (okEdge isRed 0 (applySymWord w v) && okEdge isRed 256 (applySymWord w v) &&
         okEdge isRed (applySymWord w r2) (applySymWord w v) && okEdge isRed (applySymWord w r3) (applySymWord w v)) =
        (okEdge isRed 0 v && okEdge isRed 256 v && okEdge isRed r2 v && okEdge isRed r3 v) := by
      intro v
      rw [hinv_0256_ok fixed w hw v, applySymWord_okEdge isRed w hlt r2 v, applySymWord_okEdge isRed w hlt r3 v]
    refine hsum_bij w _ _ _ _ hnb_inv fun v4 => ?_
    exact (hsum_bij w _ _ _ _ hnb_inv fun v5 => by
      rw [applySymWord_okEdge isRed w hlt v4 v5, hdb, hdeg v4, hdeg v5, applySymWord_xor_inF w hlt v4 v5]).symm
  have hinv2 : ∀ (r2 r3 : Fin 1024) (w : List Nat), okSymF256Word [r2] w = true →
      f2 r2 r3 = f2 r2 (applySymWord w r3) := by
    intro r2 r3 w hw
    have hr2 := applySymWord_ok256_fixes [r2] w hw r2 (by simp)
    simpa [hr2] using hinv_f2 [r2] w hw r2 r3
  have hinv1 : ∀ (r2 : Fin 1024) (w : List Nat), okSymF256Word [] w = true →
      f1 r2 = f1 (applySymWord w r2) := by
    intro r2 w hw
    have hlt := applySymWord_ok256_lt56 [] w hw
    dsimp only [f1]
    refine hsum_bij w _ _ _ _ (fun v => by
      simp only [Nat.testBit_and, testBit_okEdgeMask, hinv_0256_ok [] w hw v, applySymWord_okEdge isRed w hlt r2 v])
      (fun r3 => (hinv_f2 [] w hw r2 r3).symm)
  -- Connect histFrom0256 to `∑ r2 with (m1).testBit r2, f1 r2`
  have hspec_eq : histFrom0256 isRed =
      ∑ r2 ∈ Finset.univ.filter (fun v : Fin 1024 => (okEdgeMask isRed 0 &&& okEdgeMask isRed 256).testBit v.val), f1 r2 := by
    unfold histFrom0256
    refine Finset.sum_congr (by ext v; simp [Nat.testBit_and, testBit_okEdgeMask]) fun r2 _ => ?_
    dsimp only [f1]
    refine Finset.sum_congr (by ext v; simp [Nat.testBit_and, testBit_okEdgeMask]) fun _ _ => rfl
  -- Unpack evalFTree
  unfold evalFTree at heval
  dsimp only at heval
  by_cases hc1 : checkOrbitPartition (okEdgeMask isRed 0 &&& okEdgeMask isRed 256) (okSymF256Word []) applySymWord
      (tree.map fun p => (p.1, p.2.1)) = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hL1 := sum_mask_eq_of_checkOrbits (okEdgeMask isRed 0 &&& okEdgeMask isRed 256)
      (okSymF256Word []) applySymWord _ f1 (fun w x hw => hinv1 x w hw) hc1
    rw [hspec_eq, hL1, List.map_map]
    have hfold1 : ∀ (l : FTree1) (acc tot : H10),
        l.foldlM (fun acc1 (r2, m2, o2) =>
          if h2 : r2 < 1024 then
            let v2 : Fin 1024 := ⟨r2, h2⟩
            let m2_mask := (okEdgeMask isRed 0 &&& okEdgeMask isRed 256) &&& okEdgeMask isRed v2
            if !checkOrbitPartition m2_mask (okSymF256Word [v2]) applySymWord o2 then none
            else
              o2.foldlM (fun acc2 (r3, m3) =>
                if h3 : r3 < 1024 then
                  some (H10.add acc2 (H10.smul (m2.length * m3.length) (histEdgeL2 isRed v2 ⟨r3, h3⟩)))
                else none) acc1
          else none) acc = some tot →
        tot = acc + (l.map fun p => if h : p.1 < 1024 then p.2.1.length • f1 ⟨p.1, h⟩ else 0).sum := by
      intro l
      induction l with
      | nil => intro acc tot h; simp [pure] at h; subst h; simp
      | cons hd tl ih =>
        rcases hd with ⟨r2, m2, o2⟩
        intro acc tot h
        simp only [List.foldlM_cons, bind] at h
        by_cases h2 : r2 < 1024
        · simp only [h2, ↓reduceDIte] at h
          by_cases hchk2 : checkOrbitPartition ((okEdgeMask isRed 0 &&& okEdgeMask isRed 256) &&& okEdgeMask isRed ⟨r2, h2⟩)
              (okSymF256Word [⟨r2, h2⟩]) applySymWord o2 = true
          · simp only [hchk2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hL2 := sum_mask_eq_of_checkOrbits _ (okSymF256Word [⟨r2, h2⟩]) applySymWord o2
              (f2 ⟨r2, h2⟩) (fun w x hw => hinv2 ⟨r2, h2⟩ x w hw) hchk2
            let step2 : H10 → Nat × List (Nat × List Nat) → Option H10 := fun acc2 (r3, m3) =>
              if h3 : r3 < 1024 then
                some (H10.add acc2 (H10.smul (m2.length * m3.length) (histEdgeL2 isRed ⟨r2, h2⟩ ⟨r3, h3⟩)))
              else none
            have hfold2 : ∀ (lo : FTree2) (a2 tot2 : H10),
                lo.foldlM step2 a2 = some tot2 →
                tot2 = a2 + m2.length • (lo.map fun p => if h : p.1 < 1024 then p.2.length • f2 ⟨r2, h2⟩ ⟨p.1, h⟩ else 0).sum := by
              intro lo
              induction lo with
              | nil => intro a2 tot2 h; simp [pure] at h; subst h; simp
              | cons p ps ihp =>
                rcases p with ⟨r3, m3⟩
                intro a2 tot2 hp
                simp only [List.foldlM_cons, bind] at hp
                dsimp only [step2] at hp
                by_cases h3 : r3 < 1024
                · simp only [h3, ↓reduceDIte, Option.bind_some] at hp
                  have hrest := ihp _ _ hp
                  rw [hrest, List.map_cons, List.sum_cons, smul_add, dif_pos h3]
                  have heq_leaf : histEdgeL2 isRed ⟨r2, h2⟩ ⟨r3, h3⟩ = f2 ⟨r2, h2⟩ ⟨r3, h3⟩ :=
                    histEdgeL2_eq_spec isRed ⟨r2, h2⟩ ⟨r3, h3⟩
                  rw [heq_leaf]
                  have hsmul : H10.smul (m2.length * m3.length) (f2 ⟨r2, h2⟩ ⟨r3, h3⟩) =
                      m2.length • (m3.length • f2 ⟨r2, h2⟩ ⟨r3, h3⟩) := by
                    rw [← mul_smul]; rfl
                  change a2 + H10.smul (m2.length * m3.length) (f2 ⟨r2, h2⟩ ⟨r3, h3⟩) + _ = _
                  rw [hsmul, add_assoc]
                · simp [h3] at hp
            cases hm2 : o2.foldlM step2 acc with
            | none => simp only [step2] at hm2; rw [hm2] at h; simp at h
            | some acc' =>
              have hm2' := hm2
              simp only [step2] at hm2'
              rw [hm2'] at h
              simp only [Option.bind_some] at h
              have ha' := hfold2 o2 acc acc' hm2
              have hrest := ih acc' tot h
              rw [hrest, ha', List.map_cons, List.sum_cons, dif_pos h2]
              have hf1_eq : f1 ⟨r2, h2⟩ = (o2.map fun p => if h : p.1 < 1024 then p.2.length • f2 ⟨r2, h2⟩ ⟨p.1, h⟩ else 0).sum :=
                hL2
              rw [hf1_eq, add_assoc]
          · have hf : checkOrbitPartition ((okEdgeMask isRed 0 &&& okEdgeMask isRed 256) &&& okEdgeMask isRed ⟨r2, h2⟩)
                (okSymF256Word [⟨r2, h2⟩]) applySymWord o2 = false :=
              Bool.eq_false_iff.mpr hchk2
            simp [hf] at h
        · simp [h2] at h
    have hres := hfold1 tree H10.zero res heval
    have hz : H10.zero = (0 : H10) := rfl
    rw [hz, zero_add] at hres
    simpa only [Function.comp_def] using hres.symm
  · have hc1f : checkOrbitPartition (okEdgeMask isRed 0 &&& okEdgeMask isRed 256) (okSymF256Word []) applySymWord
        (tree.map fun p => (p.1, p.2.1)) = false := Bool.eq_false_iff.mpr hc1
    simp [hc1f] at heval

theorem histFrom0256_red :
    histFrom0256 true = ⟨0, 23568384, 31481856, 6451200, 4300800, 0, 0, 0, 0, 0⟩ :=
  histFrom0256_eq_of_evalFTree true certTreeFred _ evalFTree_red

theorem histFrom0256_blue :
    histFrom0256 false = ⟨0, 41840640, 30285824, 6893568, 3588096, 346112, 540672, 0, 32768, 24576⟩ :=
  histFrom0256_eq_of_evalFTree false certTreeFblue _ evalFTree_blue

/-! ### Part 3: Double Counting & Exact Base Polynomial `Phi_6(W_{1024}(p))` -/

/-- Number of 6-tuples `x : Fin 6 → Fin 1024` with all 15 edges allowed in color `isRed` and `dF x = d`. -/
def countWithDF (isRed : Bool) (d : Nat) : Nat :=
  (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
    (∀ p ∈ orderedPairs 6, okEdge isRed (x p.1) (x p.2) = true) ∧ dF x = d).card

/-- Transitivity witness: for every `f ∈ F`, there exists a linear `Stab(Q, F)` word mapping `256` to `f`. -/
lemma exists_symF_256_to (f : Fin 1024) (hf : inF f = true) :
    ∃ w : List Nat, w.all (fun gi => decide (gi < 55)) = true ∧ applySymWord w 256 = f := by
  have hmem : f ∈ FList := (mem_FList_iff f).mpr hf
  have hall := List.all_eq_true.mp certTransF_valid f hmem
  cases hfind : certTransF.find? (fun p => p.1 == f.val) with
  | none => simp [hfind] at hall
  | some p =>
    rcases p with ⟨n, w⟩
    simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hall
    exact ⟨w, hall.1, hall.2⟩

-- Double-counting identity: for every `d : Fin 10` with `d ≥ 1`,
-- `d * countWithDF isRed d = 15 * 1024 * 32 * (histFrom0256 isRed).get d`.
set_option linter.constructorNameAsVariable false in
theorem mul_countWithDF_eq (isRed : Bool) (d : Fin 10) (_hd : 1 ≤ d.val) :
    d.val * countWithDF isRed d.val = 15 * 1024 * 32 * (histFrom0256 isRed).get d := by
  -- Step 1: Double count `(x, p)` where `x` has all edges ok, `dF x = d`, and `p ∈ orderedPairs 6` is an F-edge!
  let S := Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
    (∀ p ∈ orderedPairs 6, okEdge isRed (x p.1) (x p.2) = true) ∧ dF x = d.val
  have hstep1 : d.val * countWithDF isRed d.val =
      ∑ p ∈ orderedPairs 6,
        (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
          (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧
          dF x = d.val ∧ inF (xor10 (x p.1) (x p.2)) = true).card := by
    have h1 : d.val * S.card = ∑ x ∈ S, dF x := by
      trans ∑ _x ∈ S, d.val
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_filter] at hx
        exact hx.2.2.symm
    change d.val * S.card = _
    rw [h1]
    have h2 : ∑ x ∈ S, dF x =
        ∑ x ∈ S, ∑ p ∈ orderedPairs 6, if inF (xor10 (x p.1) (x p.2)) = true then 1 else 0 :=
      Finset.sum_congr rfl fun x _ => by rw [dF, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  -- Step 2: By S_6 symmetry, every `p ∈ orderedPairs 6` gives the same count as `(0, 1)`!
  have hperm_inv : ∀ (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → Fin 1024),
      ((∀ q ∈ orderedPairs 6, okEdge isRed (x (σ q.1)) (x (σ q.2)) = true) ↔
       (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true)) ∧
      dF (x ∘ σ) = dF x := by
    intro σ x
    have hmap : ∀ (P : Fin 1024 → Fin 1024 → Bool), (∀ u v, P u v = P v u) →
        ((orderedPairs 6).filter fun q => P (x (σ q.1)) (x (σ q.2)) = true).card =
        ((orderedPairs 6).filter fun q => P (x q.1) (x q.2) = true).card := by
      intro P hP
      refine Finset.card_bij
        (fun q _ => if σ q.1 < σ q.2 then (σ q.1, σ q.2) else (σ q.2, σ q.1)) ?_ ?_ ?_
      · intro q hq
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hne : σ q.1 ≠ σ q.2 := fun h => ne_of_lt hq.1 (σ.injective h)
        split_ifs with hlt
        · exact ⟨hlt, hq.2⟩
        · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, by rw [hP]; exact hq.2⟩
      · intro q1 hq1 q2 hq2 heq
        have h1 : q1.1 < q1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
        have h2 : q2.1 < q2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        split_ifs at heq with a b b
        · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
        · have e1 := σ.injective (Prod.mk.inj heq).1; have e2 := σ.injective (Prod.mk.inj heq).2; omega
        · have e1 := σ.injective (Prod.mk.inj heq).1; have e2 := σ.injective (Prod.mk.inj heq).2; omega
        · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1)
      · intro q hq
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h => ne_of_lt hq.1 (σ.symm.injective h)
        rcases lt_or_gt_of_ne hne with h1 | h2
        · refine ⟨(σ.symm q.1, σ.symm q.2), ⟨h1, by simpa using hq.2⟩, by simp [hq.1]⟩
        · refine ⟨(σ.symm q.2, σ.symm q.1), ⟨h2, by simpa [hP] using hq.2⟩,
            by simp [not_lt.mpr (le_of_lt hq.1)]⟩
    refine ⟨?_, hmap (fun u v => inF (xor10 u v)) (fun u v => by rw [xor10_comm])⟩
    have hok := hmap (okEdge isRed) (okEdge_symm isRed)
    have hcard : ∀ (s : Finset (Fin 6 × Fin 6)) (P : Fin 6 × Fin 6 → Bool),
        (∀ q ∈ s, P q = true) ↔ (s.filter fun q => P q = true).card = s.card := fun s P => by
      rw [Finset.card_filter_eq_iff]
    rw [hcard, hcard, hok]
  have hstep2 : ∀ p ∈ orderedPairs 6,
      (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
        (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧
        dF x = d.val ∧ inF (xor10 (x p.1) (x p.2)) = true).card =
      (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
        (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧
        dF x = d.val ∧ inF (xor10 (x 0) (x 1)) = true).card := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    -- Build σ : Perm (Fin 6) with σ 0 = p.1 and σ 1 = p.2!
    let σ1 := Equiv.swap (0 : Fin 6) p.1
    let σ := σ1 * Equiv.swap (1 : Fin 6) (σ1.symm p.2)
    have hσ0 : σ 0 = p.1 := by
      dsimp only [σ, σ1, Equiv.Perm.mul_apply]
      have hne01 : (0 : Fin 6) ≠ 1 := by decide
      have hne02 : (0 : Fin 6) ≠ σ1.symm p.2 := by
        intro h; have h2 := congrArg σ1 h
        simp only [Equiv.apply_symm_apply, σ1, Equiv.swap_apply_left] at h2
        exact hne h2
      rw [Equiv.swap_apply_of_ne_of_ne hne01 hne02, Equiv.swap_apply_left]
    have hσ1 : σ 1 = p.2 := by
      dsimp only [σ, σ1, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
    let eX : (Fin 6 → Fin 1024) ≃ (Fin 6 → Fin 1024) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    refine Finset.card_bij (fun x _ => x ∘ σ) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2⟩ := hperm_inv σ x
      exact ⟨h1.mpr hx.1, h2.trans hx.2.1, by simpa [Function.comp_apply, hσ0, hσ1] using hx.2.2⟩
    · intro x1 _ x2 _ heq; funext i; simpa [Function.comp_apply] using congrFun heq (σ.symm i)
    · intro y hy
      refine ⟨y ∘ σ.symm, ?_, by funext i; simp [Function.comp_apply]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨h1, h2⟩ := hperm_inv σ.symm y
      have h0' : σ.symm p.1 = 0 := by rw [← hσ0, Equiv.symm_apply_apply]
      have h1' : σ.symm p.2 = 1 := by rw [← hσ1, Equiv.symm_apply_apply]
      exact ⟨h1.mpr hy.1, h2.trans hy.2.1, by simpa [Function.comp_apply, h0', h1'] using hy.2.2⟩
  rw [hstep1, Finset.sum_congr rfl hstep2, Finset.sum_const,
      show (orderedPairs 6).card = 15 by decide, smul_eq_mul]
  -- Step 3: Shift by `x 0` (factor 1024) and use transitivity of linear Stab(Q, F) on `F` (factor 32)!
  let countAt (f : Fin 1024) : Nat :=
    (Finset.univ.filter fun y : Fin 4 → Fin 1024 =>
      let x : Fin 6 → Fin 1024 := ![0, f, y 0, y 1, y 2, y 3]
      (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧ dF x = d.val).card
  have hshift :
      (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
        (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧
        dF x = d.val ∧ inF (xor10 (x 0) (x 1)) = true).card =
      1024 * ∑ f ∈ Finset.univ.filter (fun f : Fin 1024 => inF f = true), countAt f := by
    let eShift : (Fin 6 → Fin 1024) ≃ (Fin 1024 × Fin 1024 × (Fin 4 → Fin 1024)) :=
      { toFun := fun x => (x 0, xor10 (x 0) (x 1), fun i => xor10 (x 0) (x ⟨i.val + 2, by omega⟩))
        invFun := fun ⟨x0, f, y⟩ i =>
          match i.val with
          | 0 => x0
          | 1 => xor10 x0 f
          | 2 => xor10 x0 (y 0)
          | 3 => xor10 x0 (y 1)
          | 4 => xor10 x0 (y 2)
          | _ => xor10 x0 (y 3)
        left_inv := fun x => by funext i; fin_cases i <;> simp [xor10_cancel_left]
        right_inv := fun ⟨x0, f, y⟩ => by
          refine Prod.ext rfl (Prod.ext (by simp [xor10_cancel_left]) ?_)
          funext i; fin_cases i <;> simp [xor10_cancel_left] }
    have hxor_inv : ∀ (x0 : Fin 1024) (f : Fin 1024) (y : Fin 4 → Fin 1024) (a b : Fin 6),
        xor10 (eShift.symm (x0, f, y) a) (eShift.symm (x0, f, y) b) =
        xor10 ((![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) a)
              ((![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) b) := by
      intro x0 f y a b
      have he : ∀ i : Fin 6, eShift.symm (x0, f, y) i = xor10 x0 (![0, f, y 0, y 1, y 2, y 3] i) := by
        intro i; fin_cases i <;> simp [eShift, xor10_zero]
      rw [he a, he b, xor10_assoc, xor10_comm _ (xor10 x0 _), xor10_assoc, xor10_cancel_left, xor10_comm]
    have hcard_eq :
        (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
          (∀ q ∈ orderedPairs 6, okEdge isRed (x q.1) (x q.2) = true) ∧
          dF x = d.val ∧ inF (xor10 (x 0) (x 1)) = true).card =
        (Finset.univ.filter fun t : Fin 1024 × Fin 1024 × (Fin 4 → Fin 1024) =>
          inF t.2.1 = true ∧
          (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, t.2.1, t.2.2 0, t.2.2 1, t.2.2 2, t.2.2 3] : Fin 6 → Fin 1024) q.1)
            ((![0, t.2.1, t.2.2 0, t.2.2 1, t.2.2 2, t.2.2 3] : Fin 6 → Fin 1024) q.2) = true) ∧
          dF (![0, t.2.1, t.2.2 0, t.2.2 1, t.2.2 2, t.2.2 3] : Fin 6 → Fin 1024) = d.val).card := by
      refine Finset.card_bij (fun x _ => eShift x) ?_ (fun _ _ _ _ h => eShift.injective h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hback : ∀ a b : Fin 6, xor10 (x a) (x b) =
            xor10 ((![0, (eShift x).2.1, (eShift x).2.2 0, (eShift x).2.2 1, (eShift x).2.2 2, (eShift x).2.2 3] : Fin 6 → Fin 1024) a)
                  ((![0, (eShift x).2.1, (eShift x).2.2 0, (eShift x).2.2 1, (eShift x).2.2 2, (eShift x).2.2 3] : Fin 6 → Fin 1024) b) := by
          intro a b
          have hs := hxor_inv (eShift x).1 (eShift x).2.1 (eShift x).2.2 a b
          rwa [eShift.symm_apply_apply x] at hs
        refine ⟨hx.2.2, fun q hq => by unfold okEdge; rw [← hback]; exact hx.1 q hq, ?_⟩
        unfold dF; simp_rw [← hback]; exact hx.2.1
      · intro t ht
        refine ⟨eShift.symm t, ?_, eShift.apply_symm_apply t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases t with ⟨x0, f, y⟩
        refine ⟨fun q hq => by unfold okEdge; rw [hxor_inv]; exact ht.2.1 q hq, ?_, ?_⟩
        · unfold dF; simp_rw [hxor_inv]; exact ht.2.2
        · simpa [hxor_inv x0 f y 0 1, zero_xor10] using ht.1
    rw [hcard_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans ∑ _x0 : Fin 1024, ∑ f : Fin 1024, ∑ y : Fin 4 → Fin 1024,
        if inF f = true ∧
           (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) q.1)
             ((![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) q.2) = true) ∧
           dF (![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) = d.val then 1 else 0
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    apply congrArg (1024 * ·)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : inF f = true
    · simp only [hf, true_and, ↓reduceIte, countAt, Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp [hf]
  have htrans : ∀ f ∈ Finset.univ.filter (fun f : Fin 1024 => inF f = true), countAt f = countAt 256 := by
    intro f hf
    obtain ⟨w, hw55, hw256⟩ := exists_symF_256_to f (Finset.mem_filter.mp hf).2
    have hw56 : w.all (fun gi => decide (gi < 56)) = true := by
      rw [List.all_eq_true]; intro gi hgi
      have := decide_eq_true_eq.mp (List.all_eq_true.mp hw55 gi hgi); exact decide_eq_true (by omega)
    let e := Equiv.ofBijective (applySymWord w) (applySymWord_bijective w)
    have h0 : applySymWord w 0 = 0 := applySymWord_zero w hw55
    dsimp only [countAt]
    refine (Finset.card_bij (fun y _ => fun i => applySymWord w (y i)) ?_ ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hcomp : ∀ i : Fin 6, (![0, f, applySymWord w (y 0), applySymWord w (y 1),
          applySymWord w (y 2), applySymWord w (y 3)] : Fin 6 → Fin 1024) i =
          applySymWord w ((![0, 256, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) i) := by
        intro i; fin_cases i <;> simp [h0, hw256]
      refine ⟨fun q hq => by rw [hcomp, hcomp, applySymWord_okEdge isRed w hw56]; exact hy.1 q hq, ?_⟩
      unfold dF; simp_rw [hcomp, applySymWord_xor_inF w hw56]; exact hy.2
    · intro y1 _ y2 _ heq; funext i; exact e.injective (congrFun heq i)
    · intro y hy
      refine ⟨fun i => e.symm (y i), ?_, by funext i; exact e.apply_symm_apply (y i)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hcomp : ∀ i : Fin 6, (![0, f, y 0, y 1, y 2, y 3] : Fin 6 → Fin 1024) i =
          applySymWord w ((![0, 256, e.symm (y 0), e.symm (y 1), e.symm (y 2), e.symm (y 3)] : Fin 6 → Fin 1024) i) := by
        intro i; fin_cases i <;> simp [h0, hw256, show ∀ z, applySymWord w (e.symm z) = z from e.apply_symm_apply]
      refine ⟨fun q hq => by
        have := hy.1 q hq; rwa [hcomp, hcomp, applySymWord_okEdge isRed w hw56] at this, ?_⟩
      have := hy.2; unfold dF at this ⊢; simp_rw [hcomp, applySymWord_xor_inF w hw56] at this; exact this
  have hFcard : (Finset.univ.filter fun f : Fin 1024 => inF f = true).card = 32 := by
    rw [← FList_length, ← List.toFinset_card_of_nodup FList_nodup]
    apply congrArg Finset.card; ext z; simp [List.mem_toFinset, mem_FList_iff]
  rw [hshift, Finset.sum_congr rfl htrans, Finset.sum_const, hFcard, smul_eq_mul]
  -- Step 4: Match `countAt 256` with `(histFrom0256 isRed).get d`!
  have h256_eq : countAt 256 = (histFrom0256 isRed).get d := by
    dsimp only [countAt, histFrom0256, histEdgeL2Spec]
    rw [H10.get_sum]; simp_rw [H10.get_sum]
    have h256_inF : inF 256 = true := by decide
    have h256_ok : okEdge isRed 0 256 = true := by
      cases isRed <;> simp [okEdge, zero_xor10, h256_inF, inF_imp_Q10 256 h256_inF]
    -- Rewrite Fin 4 → Fin 1024 as 4 nested sums over r2, r3, v4, v5!
    let e4 : (Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024) ≃ (Fin 4 → Fin 1024) :=
      { toFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
        invFun := fun y => (y 0, y 1, y 2, y 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun y => by funext i; fin_cases i <;> rfl }
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Equiv.sum_comp e4, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_filter]
    dsimp only [e4, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    by_cases hr2 : (okEdge isRed 0 r2 && okEdge isRed 256 r2) = true
    · simp only [hr2, ↓reduceIte]
      refine Finset.sum_congr rfl fun r3 _ => ?_
      by_cases hr3 : (okEdge isRed 0 r3 && okEdge isRed 256 r3 && okEdge isRed r2 r3) = true
      · simp only [hr3, ↓reduceIte]
        refine Finset.sum_congr rfl fun v4 _ => ?_
        by_cases hv4 : (okEdge isRed 0 v4 && okEdge isRed 256 v4 && okEdge isRed r2 v4 && okEdge isRed r3 v4) = true
        · simp only [hv4, ↓reduceIte]
          refine Finset.sum_congr rfl fun v5 _ => ?_
          by_cases hv5 : (okEdge isRed 0 v5 && okEdge isRed 256 v5 && okEdge isRed r2 v5 && okEdge isRed r3 v5) = true
          · simp only [hv5, ↓reduceIte]
            -- Expand all 15 pairs of `orderedPairs 6` on `![0, 256, r2, r3, v4, v5]`!
            have h15 : orderedPairs 6 =
                {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
                 (1, 2), (1, 3), (1, 4), (1, 5),
                 (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} := by decide
            have hall_iff : (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.1)
                ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.2) = true) ↔ okEdge isRed v4 v5 = true := by
              rw [h15]
              simp only [Bool.and_eq_true] at hr2 hr3 hv4 hv5
              simp [h256_ok, hr2.1, hr2.2, hr3.1.1, hr3.1.2, hr3.2,
                    hv4.1.1.1, hv4.1.1.2, hv4.1.2, hv4.2, hv5.1.1.1, hv5.1.1.2, hv5.1.2, hv5.2]
            have hite_b2n : ∀ b : Bool, (if b = true then 1 else 0) = b2n b := fun b => by cases b <;> rfl
            have hv6 : ∀ (a0 a1 a2 a3 a4 a5 : Fin 1024),
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 0 = a0 ∧
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 1 = a1 ∧
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 2 = a2 ∧
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 3 = a3 ∧
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 4 = a4 ∧
                (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 1024) 5 = a5 :=
              fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hdF_eq : dF ![0, 256, r2, r3, v4, v5] =
                1 + b2n (inF r2) + b2n (inF (xor10 256 r2)) +
                b2n (inF r3) + b2n (inF (xor10 256 r3)) + b2n (inF (xor10 r2 r3)) +
                degF4 r2 r3 v4 + degF4 r2 r3 v5 + b2n (inF (xor10 v4 v5)) := by
              unfold dF degF4
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, h15]
              repeat rw [Finset.sum_insert (by decide)]
              rw [Finset.sum_singleton]
              obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hv6 0 256 r2 r3 v4 v5
              simp only [c0, c1, c2, c3, c4, c5, zero_xor10, h256_inF, ↓reduceIte, hite_b2n]
              ring
            by_cases h45 : okEdge isRed v4 v5 = true
            · simp only [hall_iff, h45, true_and, ↓reduceIte, H10.get_single, hdF_eq]
            · rw [if_neg (fun h => h45 (hall_iff.mp h.1)), if_neg h45, H10.get_zero]
          · simp only [hv5, Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬ (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.1)
                ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.2) = true) := by
              intro h; apply hv5; simp only [Bool.and_eq_true]
              exact ⟨⟨⟨h (0, 5) (by decide), h (1, 5) (by decide)⟩, h (2, 5) (by decide)⟩, h (3, 5) (by decide)⟩
            rw [if_neg (fun h => hnot h.1)]
        · simp only [hv4, Bool.false_eq_true, ↓reduceIte]
          apply Finset.sum_eq_zero; intro v5 _
          have hnot : ¬ (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.1)
              ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.2) = true) := by
            intro h; apply hv4; simp only [Bool.and_eq_true]
            exact ⟨⟨⟨h (0, 4) (by decide), h (1, 4) (by decide)⟩, h (2, 4) (by decide)⟩, h (3, 4) (by decide)⟩
          rw [if_neg (fun h => hnot h.1)]
      · simp only [hr3, Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_eq_zero; intro v4 _; apply Finset.sum_eq_zero; intro v5 _
        have hnot : ¬ (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.1)
            ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.2) = true) := by
          intro h; apply hr3; simp only [Bool.and_eq_true]
          exact ⟨⟨h (0, 3) (by decide), h (1, 3) (by decide)⟩, h (2, 3) (by decide)⟩
        rw [if_neg (fun h => hnot h.1)]
    · simp only [hr2, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero; intro r3 _; apply Finset.sum_eq_zero; intro v4 _; apply Finset.sum_eq_zero; intro v5 _
      have hnot : ¬ (∀ q ∈ orderedPairs 6, okEdge isRed ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.1)
          ((![0, 256, r2, r3, v4, v5] : Fin 6 → Fin 1024) q.2) = true) := by
        intro h; apply hr2; simp only [Bool.and_eq_true]
        exact ⟨h (0, 2) (by decide), h (1, 2) (by decide)⟩
      rw [if_neg (fun h => hnot h.1)]
  rw [h256_eq]; ring

private lemma mul_countWithDF_nat (isRed : Bool) (d : Nat) (h1 : 1 ≤ d) (h2 : d < 10) :
    d * countWithDF isRed d = 15 * 1024 * 32 * (histFrom0256 isRed).get ⟨d, h2⟩ :=
  mul_countWithDF_eq isRed ⟨d, h2⟩ h1

private lemma countWithDF_eq_of_get (isRed : Bool) (d v res : Nat) (h1 : 1 ≤ d) (h2 : d < 10)
    (hget : (histFrom0256 isRed).get ⟨d, h2⟩ = v) (heq : d * res = 15 * 1024 * 32 * v) :
    countWithDF isRed d = res := by
  have hm := mul_countWithDF_nat isRed d h1 h2
  rw [hget] at hm
  exact Nat.eq_of_mul_eq_mul_left (by omega) (hm.trans heq.symm)

/-- Exact values of `countWithDF` for all `d = 1..9` (Red and Blue). -/
lemma countWithDF_red_vals :
    countWithDF true 1 = 11584332103680 ∧
    countWithDF true 2 = 7736980930560 ∧
    countWithDF true 3 = 1056964608000 ∧
    countWithDF true 4 = 528482304000 ∧
    countWithDF true 5 = 0 ∧ countWithDF true 6 = 0 ∧
    countWithDF true 7 = 0 ∧ countWithDF true 8 = 0 ∧ countWithDF true 9 = 0 := by
  refine ⟨
    countWithDF_eq_of_get true 1 23568384 _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 2 31481856 _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 3 6451200  _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 4 4300800  _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 5 0        _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 6 0        _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 7 0        _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 8 0        _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num),
    countWithDF_eq_of_get true 9 0        _ (by decide) (by decide) (by rw [histFrom0256_red]; rfl) (by norm_num)⟩

lemma countWithDF_blue_vals :
    countWithDF false 1 = 20565511372800 ∧
    countWithDF false 2 = 7443044106240 ∧
    countWithDF false 3 = 1129442181120 ∧
    countWithDF false 4 = 440905236480 ∧
    countWithDF false 5 = 34024194048 ∧
    countWithDF false 6 = 44291850240 ∧
    countWithDF false 7 = 0 ∧
    countWithDF false 8 = 2013265920 ∧
    countWithDF false 9 = 1342177280 := by
  refine ⟨
    countWithDF_eq_of_get false 1 41840640 _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 2 30285824 _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 3 6893568  _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 4 3588096  _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 5 346112   _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 6 540672   _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 7 0        _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 8 32768    _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num),
    countWithDF_eq_of_get false 9 24576    _ (by decide) (by decide) (by rw [histFrom0256_blue]; rfl) (by norm_num)⟩

/-- Connect `countPureFrom0 c` to the total pure `Q10 = c` 6-tuple count (translation by `x 0`). -/
lemma countPureAll_eq (c : Bool) :
    (Finset.univ.filter fun x : Fin 6 → Fin 1024 =>
      ∀ p ∈ orderedPairs 6, Q10 (xor10 (x p.1) (x p.2)) = c).card =
    1024 * countPureFrom0 c := by
  let eShift : (Fin 6 → Fin 1024) ≃ (Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024) :=
    { toFun := fun x => (x 0, xor10 (x 0) (x 1), xor10 (x 0) (x 2), xor10 (x 0) (x 3),
                         xor10 (x 0) (x 4), xor10 (x 0) (x 5))
      invFun := fun ⟨x0, v1, v2, v3, v4, v5⟩ => ![x0, xor10 x0 v1, xor10 x0 v2, xor10 x0 v3, xor10 x0 v4, xor10 x0 v5]
      left_inv := fun x => by funext i; fin_cases i <;> simp [xor10_cancel_left]
      right_inv := fun ⟨x0, v1, v2, v3, v4, v5⟩ => by simp [xor10_cancel_left] }
  have h15 : orderedPairs 6 =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} := by decide
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Equiv.sum_comp eShift.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ x0 v1 v2 v3 v4 v5 : Fin 1024,
      (∀ p ∈ orderedPairs 6, Q10 (xor10 (eShift.symm (x0, v1, v2, v3, v4, v5) p.1)
        (eShift.symm (x0, v1, v2, v3, v4, v5) p.2)) = c) ↔
      (Q10 v1 = c ∧
       (Q10 v2 = c ∧ Q10 (xor10 v1 v2) = c) ∧
       (Q10 v3 = c ∧ Q10 (xor10 v1 v3) = c ∧ Q10 (xor10 v2 v3) = c) ∧
       (Q10 v4 = c ∧ Q10 (xor10 v1 v4) = c ∧ Q10 (xor10 v2 v4) = c ∧ Q10 (xor10 v3 v4) = c) ∧
       (Q10 v5 = c ∧ Q10 (xor10 v1 v5) = c ∧ Q10 (xor10 v2 v5) = c ∧ Q10 (xor10 v3 v5) = c ∧ Q10 (xor10 v4 v5) = c)) := by
    intro x0 v1 v2 v3 v4 v5
    have hx2 : ∀ a b : Fin 1024, xor10 (xor10 x0 a) (xor10 x0 b) = xor10 a b := fun a b => by
      rw [xor10_assoc, xor10_comm a (xor10 x0 b), xor10_assoc, xor10_cancel_left, xor10_comm]
    rw [h15]
    simp [eShift, xor10_cancel_left, hx2]
    tauto
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  apply congrArg (1024 * ·)
  unfold countPureFrom0
  refine Finset.sum_congr rfl fun v1 _ => ?_
  by_cases h1 : Q10 v1 = c
  · simp only [h1, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun v2 _ => ?_
    by_cases h2 : Q10 v2 = c ∧ Q10 (xor10 v1 v2) = c
    · simp only [h2, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun v3 _ => ?_
      by_cases h3 : Q10 v3 = c ∧ Q10 (xor10 v1 v3) = c ∧ Q10 (xor10 v2 v3) = c
      · simp only [h3, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun v4 _ => ?_
        by_cases h4 : Q10 v4 = c ∧ Q10 (xor10 v1 v4) = c ∧ Q10 (xor10 v2 v4) = c ∧ Q10 (xor10 v3 v4) = c
        · simp only [h4, true_and, ↓reduceIte]
        · simp only [h4, false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp only [h3, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp only [h2, false_and, ↓reduceIte, Finset.sum_const_zero]
  · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]

-- MAIN BASE POLYNOMIAL THEOREM: Exact closed-form evaluation of `cliqueSum 6 (W1024 p) + cliqueSum 6 (1 - W1024 p)`!
set_option linter.constructorNameAsVariable false in
theorem cliqueSum_W1024_plus_compl (p : ℝ) :
    cliqueSum 6 (W1024 p) + cliqueSum 6 (fun x y => 1 - W1024 p x y) =
      (931698 - 439335 * p + 332640 * p ^ 2 - 48990 * p ^ 3 + 31500 * p ^ 4
       - 8667 * p ^ 5 + 3180 * p ^ 6 - 960 * p ^ 7 + 210 * p ^ 8 - 20 * p ^ 9) * 2 ^ 26 := by
  -- 1. Express `cliqueSum 6 (W1024 p)` via `S_6(R_0) + ∑_{d=1}^9 countWithDF true d * (p^d - 1)`
  have hred : cliqueSum 6 (W1024 p) =
      ((1024 * countPureFrom0 true : Nat) : ℝ) +
      ∑ d ∈ Finset.Icc 1 9, ((countWithDF true d : Nat) : ℝ) * (p ^ d - 1) := by
    have hprod_red : ∀ x : Fin 6 → Fin 1024,
        ∏ q ∈ orderedPairs 6, W1024 p (x q.1) (x q.2) =
        if (∀ q ∈ orderedPairs 6, okEdge true (x q.1) (x q.2) = true) then p ^ (dF x) else 0 := by
      intro x
      by_cases hall : ∀ q ∈ orderedPairs 6, okEdge true (x q.1) (x q.2) = true
      · rw [if_pos hall]
        have hterm : ∀ q ∈ orderedPairs 6,
            W1024 p (x q.1) (x q.2) = if inF (xor10 (x q.1) (x q.2)) = true then p else 1 := by
          intro q hq; unfold W1024; have := hall q hq; simp [okEdge] at this; simp [this]
        rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨q, hq, hneq⟩ := hall
        apply Finset.prod_eq_zero hq
        have hQ : Q10 (xor10 (x q.1) (x q.2)) = false := Bool.eq_false_iff.mpr (by simpa [okEdge] using hneq)
        have hF : inF (xor10 (x q.1) (x q.2)) = false := Bool.eq_false_iff.mpr fun hf => by
          rw [inF_imp_Q10 _ hf] at hQ; exact Bool.false_ne_true hQ.symm
        unfold W1024; simp [hQ, hF]
    unfold cliqueSum
    rw [Finset.sum_congr rfl fun x _ => hprod_red x, ← Finset.sum_filter]
    have hsplit : ∀ x, p ^ dF x = 1 + (p ^ dF x - 1) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← countPureAll_eq true]
      apply congrArg (fun n : Nat => (n : ℝ))
      apply congrArg Finset.card; ext x; simp [okEdge]
    · have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun x : Fin 6 → Fin 1024 => ∀ q ∈ orderedPairs 6, okEdge true (x q.1) (x q.2) = true)
        (t := Finset.Icc 0 9) (g := dF)
        (fun x _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, dF_le_nine x⟩)
        (fun x => p ^ dF x - 1)).symm
      rw [hfib, show Finset.Icc 0 9 = insert 0 (Finset.Icc 1 9) by decide,
          Finset.sum_insert (by decide)]
      have hz0 : ∑ x ∈ (Finset.univ.filter fun x => ∀ q ∈ orderedPairs 6, okEdge true (x q.1) (x q.2) = true).filter
          (fun x => dF x = 0), (p ^ dF x - 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [Finset.mem_filter] at hx; rw [hx.2]; simp
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      trans ∑ _x ∈ (Finset.univ.filter fun x : Fin 6 → Fin 1024 => ∀ q ∈ orderedPairs 6, okEdge true (x q.1) (x q.2) = true).filter
          (fun x => dF x = d), (p ^ d - 1)
      · exact Finset.sum_congr rfl fun x hx => by rw [Finset.mem_filter] at hx; rw [hx.2]
      · rw [Finset.sum_const, nsmul_eq_mul]
        apply congrArg (· * (p ^ d - 1))
        apply congrArg (fun n : Nat => (n : ℝ))
        unfold countWithDF; apply congrArg Finset.card; ext x; simp [Finset.mem_filter]
  -- 2. Express `cliqueSum 6 (1 - W1024 p)` via `S_6(B_0) + ∑_{d=1}^9 countWithDF false d * (1 - p)^d`
  have hblue : cliqueSum 6 (fun x y => 1 - W1024 p x y) =
      ((1024 * countPureFrom0 false : Nat) : ℝ) +
      ∑ d ∈ Finset.Icc 1 9, ((countWithDF false d : Nat) : ℝ) * (1 - p) ^ d := by
    have hprod_blue : ∀ x : Fin 6 → Fin 1024,
        ∏ q ∈ orderedPairs 6, (1 - W1024 p (x q.1) (x q.2)) =
        if (∀ q ∈ orderedPairs 6, okEdge false (x q.1) (x q.2) = true) then (1 - p) ^ (dF x) else 0 := by
      intro x
      by_cases hall : ∀ q ∈ orderedPairs 6, okEdge false (x q.1) (x q.2) = true
      · rw [if_pos hall]
        have hterm : ∀ q ∈ orderedPairs 6,
            1 - W1024 p (x q.1) (x q.2) = if inF (xor10 (x q.1) (x q.2)) = true then 1 - p else 1 := by
          intro q hq; unfold W1024; have := hall q hq
          simp only [okEdge, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at this
          by_cases hF : inF (xor10 (x q.1) (x q.2)) = true
          · simp [hF]
          · have hQ : Q10 (xor10 (x q.1) (x q.2)) = false := this.elim id (fun h => absurd h hF)
            simp [hF, hQ]
        rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨q, hq, hneq⟩ := hall
        apply Finset.prod_eq_zero hq
        simp only [okEdge, Bool.false_eq_true, ↓reduceIte] at hneq
        have hQ : Q10 (xor10 (x q.1) (x q.2)) = true := by
          cases hq' : Q10 (xor10 (x q.1) (x q.2))
          · simp [hq'] at hneq
          · rfl
        have hF : inF (xor10 (x q.1) (x q.2)) = false := by
          cases hf' : inF (xor10 (x q.1) (x q.2))
          · rfl
          · simp [hf'] at hneq
        unfold W1024; simp [hQ, hF]
    unfold cliqueSum
    rw [Finset.sum_congr rfl fun x _ => hprod_blue x, ← Finset.sum_filter]
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun x : Fin 6 → Fin 1024 => ∀ q ∈ orderedPairs 6, okEdge false (x q.1) (x q.2) = true)
      (t := Finset.Icc 0 9) (g := dF)
      (fun x _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, dF_le_nine x⟩)
      (fun x => (1 - p) ^ dF x)).symm
    rw [hfib, show Finset.Icc 0 9 = insert 0 (Finset.Icc 1 9) by decide, Finset.sum_insert (by decide)]
    refine congrArg₂ (· + ·) ?_ ?_
    · trans ∑ _x ∈ (Finset.univ.filter fun x : Fin 6 → Fin 1024 => ∀ q ∈ orderedPairs 6, okEdge false (x q.1) (x q.2) = true).filter
          (fun x => dF x = 0), (1 : ℝ)
      · exact Finset.sum_congr rfl fun x hx => by rw [Finset.mem_filter] at hx; rw [hx.2]; simp
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← countPureAll_eq false]
        apply congrArg (fun n : Nat => (n : ℝ))
        apply congrArg Finset.card; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, okEdge, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨hall, hd0⟩ q hq
          have hnf : inF (xor10 (x q.1) (x q.2)) ≠ true := by
            intro hF
            have hmem : q ∈ (orderedPairs 6).filter (fun p => inF (xor10 (x p.1) (x p.2)) = true) :=
              Finset.mem_filter.mpr ⟨hq, hF⟩
            have hpos : 0 < dF x := Finset.card_pos.mpr ⟨q, hmem⟩
            omega
          exact (hall q hq).elim id (fun h => absurd h hnf)
        · intro hall
          refine ⟨fun q hq => Or.inl (hall q hq), ?_⟩
          unfold dF; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q hq hF; have := inF_imp_Q10 _ hF; rw [hall q hq] at this; exact Bool.false_ne_true this
    · refine Finset.sum_congr rfl fun d _ => ?_
      trans ∑ _x ∈ (Finset.univ.filter fun x : Fin 6 → Fin 1024 => ∀ q ∈ orderedPairs 6, okEdge false (x q.1) (x q.2) = true).filter
          (fun x => dF x = d), (1 - p) ^ d
      · exact Finset.sum_congr rfl fun x hx => by rw [Finset.mem_filter] at hx; rw [hx.2]
      · rw [Finset.sum_const, nsmul_eq_mul]
        apply congrArg (· * (1 - p) ^ d)
        apply congrArg (fun n : Nat => (n : ℝ))
        unfold countWithDF; apply congrArg Finset.card; ext x; simp [Finset.mem_filter]
  -- 3. Plug in all exact kernel-certified integer values and close by `ring`!
  rw [hred, hblue, countPureFrom0_R0, countPureFrom0_B0]
  have hIcc : Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := countWithDF_red_vals
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := countWithDF_blue_vals
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  push_cast
  ring

end RamseyK6
