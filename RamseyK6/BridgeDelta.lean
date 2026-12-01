import RamseyK6.EvalDeltaKernel
import RamseyK6.BridgeBase
import Mathlib.Tactic

/-!
# Exact Soundness Bridge for the Bilinear Perturbation Terms `Delta_4`, `Delta_6`, and `Delta_8`

Connects the six kernel-verified evaluations in `EvalDeltaKernel.lean` (`evalD4_red/blue`,
`evalD6_red/blue`, `evalD8_red/blue`) to the exact real bipartite Eulerian lift sums
`c4Sum`, `c6Sum`, and `k24Sum` for `W1024 p` and `E2048 d` (and their complement
`1 - W1024 p`, `-E2048 d`).
-/

namespace RamseyK6

open Finset BigOperators

/-! ### Part 1: `Z6`, `signInt`, `betaK3`, `maskU`, and `G19` Algebra -/

namespace Z6
lemma get_zero (d : Fin 6) : Z6.get 0 d = 0 := by fin_cases d <;> rfl
lemma get_add (a b : Z6) (d : Fin 6) : (a + b).get d = a.get d + b.get d := by
  cases a; cases b; fin_cases d <;> rfl
lemma get_zsmul (m : Int) (a : Z6) (d : Fin 6) : (Z6.zsmul m a).get d = m * a.get d := by
  cases a; fin_cases d <;> rfl
lemma get_nsmul (m : Nat) (a : Z6) (d : Fin 6) : (m • a).get d = (m : Int) * a.get d := by
  cases a; fin_cases d <;> rfl
lemma get_single (k : Nat) (c : Int) (d : Fin 6) :
    (Z6.single k c).get d = if k = d.val then c else 0 := by
  fin_cases d <;>
    (rcases k with _ | _ | _ | _ | _ | _ | k <;>
     simp [Z6.single, Z6.addAt, Z6.zero, Z6.get])
lemma single_zero (k : Nat) : Z6.single k 0 = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl
lemma addAt_eq_add_single (a : Z6) (k : Nat) (c : Int) : a.addAt k c = a + Z6.single k c := by
  cases a
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    (change _ = Z6.add _ (Z6.single _ _); simp [Z6.addAt, Z6.single, Z6.zero, Z6.add])
lemma zsmul_single (m : Int) (k : Nat) (c : Int) :
    Z6.single k (m * c) = Z6.zsmul m (Z6.single k c) := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp [Z6.single, Z6.addAt, Z6.zero, Z6.zsmul]
lemma zsmul_add (m : Int) (a b : Z6) : Z6.zsmul m (a + b) = Z6.zsmul m a + Z6.zsmul m b := by
  cases a; cases b; change Z6.zsmul m (Z6.add _ _) = Z6.add _ _
  simp [Z6.zsmul, Z6.add, mul_add]
lemma zsmul_zero (m : Int) : Z6.zsmul m 0 = 0 := by
  change Z6.zsmul m Z6.zero = Z6.zero; simp [Z6.zsmul, Z6.zero]
lemma get_sum {ι : Type*} (s : Finset ι) (f : ι → Z6) (d : Fin 6) :
    (∑ i ∈ s, f i).get d = ∑ i ∈ s, (f i).get d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [get_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, get_add, ih]
lemma ext_get {a b : Z6} (h : ∀ d : Fin 6, a.get d = b.get d) : a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [Z6.get] at h0 h1 h2 h3 h4 h5
  congr
lemma zsmul_natCast (k : Nat) (a : Z6) : Z6.zsmul (k : Int) a = k • a := by
  apply ext_get; intro d; rw [get_zsmul, get_nsmul]

/-- Polynomial evaluation `∑_{d=0}^5 a[d] * r^d` of a signed 6-bucket histogram. -/
def evalPoly (a : Z6) (r : ℝ) : ℝ :=
  ∑ d : Fin 6, (a.get d : ℝ) * r ^ d.val

lemma evalPoly_zero (r : ℝ) : evalPoly 0 r = 0 := by
  unfold evalPoly; simp [get_zero]

lemma evalPoly_add (a b : Z6) (r : ℝ) : evalPoly (a + b) r = evalPoly a r + evalPoly b r := by
  unfold evalPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [get_add]; push_cast; ring

lemma evalPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Z6) (r : ℝ) :
    evalPoly (∑ i ∈ s, f i) r = ∑ i ∈ s, evalPoly (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalPoly_add, ih]

lemma evalPoly_single (k : Nat) (hk : k < 6) (c : Int) (r : ℝ) :
    evalPoly (Z6.single k c) r = (c : ℝ) * r ^ k := by
  unfold evalPoly
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [get_single]
  · intro d _ hne
    have hne' : k ≠ d.val := fun h => hne (Fin.ext h.symm)
    simp [get_single, hne']
  · intro h; exact absurd (Finset.mem_univ _) h
end Z6

@[inline] def signInt (b : Bool) : Int := if b then -1 else 1

lemma signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

lemma popInt_eq (m : Nat) : popInt m = (pop1024 m : Int) := by
  unfold popInt
  by_cases hm : m = 0
  · subst hm; rfl
  · simp [beq_false_of_ne hm]

lemma featA_xor (x y : Fin 1024) : featA (xor10 x y) = xor (featA x) (featA y) := by
  unfold featA; simp only [bit10_xor10]
  have h : ∀ a1 a3 a5 a7 b1 b3 b5 b7 : Bool,
      ((a1 ^^ b1) ^^ ((a3 ^^ b3) ^^ ((a5 ^^ b5) ^^ (a7 ^^ b7)))) =
      ((a1 ^^ (a3 ^^ (a5 ^^ a7))) ^^ (b1 ^^ (b3 ^^ (b5 ^^ b7)))) := by decide
  exact h _ _ _ _ _ _ _ _

lemma featB_xor (x y : Fin 1024) : featB (xor10 x y) = xor (featB x) (featB y) := by
  unfold featB; exact bit10_xor10 x y 8

lemma featC_xor (x y : Fin 1024) : featC (xor10 x y) = xor (featC x) (featC y) := by
  unfold featC; exact bit10_xor10 x y 9

lemma betaK3_xor_left (x1 x2 y : Fin 1024) :
    betaK3 (xor10 x1 x2) y = xor (betaK3 x1 y) (betaK3 x2 y) := by
  unfold betaK3; rw [featA_xor, featB_xor, featC_xor]
  have h : ∀ a1 b1 c1 a2 b2 c2 ay by_ cy : Bool,
      (((a1 ^^ a2) && ay) ^^ (((a1 ^^ a2) && by_) ^^ (((b1 ^^ b2) && by_) ^^ (((b1 ^^ b2) && cy) ^^ ((c1 ^^ c2) && cy))))) =
      (((a1 && ay) ^^ ((a1 && by_) ^^ ((b1 && by_) ^^ ((b1 && cy) ^^ (c1 && cy))))) ^^
       ((a2 && ay) ^^ ((a2 && by_) ^^ ((b2 && by_) ^^ ((b2 && cy) ^^ (c2 && cy)))))) := by decide
  exact h _ _ _ _ _ _ _ _ _

lemma betaK3_xor_right (x y1 y2 : Fin 1024) :
    betaK3 x (xor10 y1 y2) = xor (betaK3 x y1) (betaK3 x y2) := by
  unfold betaK3; rw [featA_xor, featB_xor, featC_xor]
  have h : ∀ ax bx cx a1 b1 c1 a2 b2 c2 : Bool,
      ((ax && (a1 ^^ a2)) ^^ ((ax && (b1 ^^ b2)) ^^ ((bx && (b1 ^^ b2)) ^^ ((bx && (c1 ^^ c2)) ^^ (cx && (c1 ^^ c2)))))) =
      (((ax && a1) ^^ ((ax && b1) ^^ ((bx && b1) ^^ ((bx && c1) ^^ (cx && c1))))) ^^
       ((ax && a2) ^^ ((ax && b2) ^^ ((bx && b2) ^^ ((bx && c2) ^^ (cx && c2)))))) := by decide
  exact h _ _ _ _ _ _ _ _ _

lemma betaK3_zero_left (y : Fin 1024) : betaK3 0 y = false := by
  have h := betaK3_xor_left 0 0 y
  rw [xor10_self, Bool.xor_self] at h; exact h

lemma betaK3_zero_right (x : Fin 1024) : betaK3 x 0 = false := by
  have h := betaK3_xor_right x 0 0
  rw [xor10_self, Bool.xor_self] at h; exact h

lemma part10_card_false_eq_true :
    (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card =
    (Finset.univ.filter fun z : Fin 1024 => part10 z = true).card := by
  have h256 : part10 256 = true := by decide
  refine Finset.card_bij (fun z _ => xor10 256 z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [part10_xor, h256, hz]; rfl
  · intro z1 _ z2 _ heq
    have h := congrArg (xor10 256) heq
    rwa [xor10_cancel_left, xor10_cancel_left] at h
  · intro z hz
    refine ⟨xor10 256 z, ?_, xor10_cancel_left 256 z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [part10_xor, h256, hz]; rfl

lemma part10_card_false : (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card = 512 := by
  have hsum : (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card +
              (Finset.univ.filter fun z : Fin 1024 => part10 z = true).card = 1024 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 1024)))
      (p := fun z => part10 z = false)
    have hcard : (Finset.univ : Finset (Fin 1024)).card = 1024 := by simp
    rw [hcard] at h
    convert h using 2
    apply congrArg Finset.card; ext z; cases part10 z <;> simp
  have heq := part10_card_false_eq_true
  omega

lemma part10_card_true : (Finset.univ.filter fun z : Fin 1024 => part10 z = true).card = 512 := by
  rw [← part10_card_false_eq_true, part10_card_false]

/-! ### `maskU` and `okG19Word` Properties -/

private lemma FList_xor_maskU_check :
    FList.all (fun f1 => FList.all (fun f2 => maskU.testBit (xor10 f1 f2).val)) = true := by
  decide

lemma inF_xor_mem_maskU (f1 f2 : Fin 1024) (h1 : inF f1 = true) (h2 : inF f2 = true) :
    maskU.testBit (xor10 f1 f2).val = true := by
  have m1 := (mem_FList_iff f1).mpr h1
  have m2 := (mem_FList_iff f2).mpr h2
  exact List.all_eq_true.mp (List.all_eq_true.mp FList_xor_maskU_check f1 m1) f2 m2

lemma maskU_imp_inSpanU (z : Fin 1024) (hz : maskU.testBit z.val = true) : inSpanU z = true := by
  have h := forall_fin1024 (fun i => !maskU.testBit i.val || inSpanU i) (by decide) z
  simp [hz] at h; exact h

lemma maskU_imp_part10_false (z : Fin 1024) (hz : maskU.testBit z.val = true) : part10 z = false := by
  have h := forall_fin1024 (fun i => !maskU.testBit i.val || !part10 i) (by decide) z
  simp [hz] at h; exact h

private lemma g19_maskU_check :
    g19GenIndices.all (fun gi =>
      UListNat.all (fun u => if h : u < 1024 then maskU.testBit (symFGen gi ⟨u, h⟩).val else false)) = true := by
  decide

private lemma testBit_maskU_iff_mem_UList (z : Fin 1024) :
    maskU.testBit z.val = true ↔ z.val ∈ UListNat := by
  have h := forall_fin1024 (fun i => maskU.testBit i.val == decide (i.val ∈ UListNat)) (by decide) z
  have heq := beq_iff_eq.mp h
  rw [heq, decide_eq_true_eq]

lemma g19_preserves_maskU (gi : Nat) (hgi : gi ∈ g19GenIndices) (z : Fin 1024) :
    maskU.testBit (symFGen gi z).val = maskU.testBit z.val := by
  have hfwd : ∀ u : Fin 1024, maskU.testBit u.val = true → maskU.testBit (symFGen gi u).val = true := by
    intro u hu
    have hmem : u.val ∈ UListNat := (testBit_maskU_iff_mem_UList u).mp hu
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp g19_maskU_check gi hgi) u.val hmem
    simpa [u.isLt] using h1
  cases hz : maskU.testBit z.val
  · cases hgz : maskU.testBit (symFGen gi z).val
    · rfl
    · have := hfwd (symFGen gi z) hgz
      rw [symFGen_invol gi z, hz] at this
      exact absurd this (by decide)
  · exact hfwd z hz

lemma okG19Word_lt55 (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true) :
    w.all (fun gi => decide (gi < 55)) = true := by
  rw [List.all_eq_true]; intro gi hgi
  have h := List.all_eq_true.mp hw gi hgi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact decide_eq_true (g19_lt_55 gi h.1)

lemma okG19Word_lt56 (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true) :
    w.all (fun gi => decide (gi < 56)) = true := by
  rw [List.all_eq_true]; intro gi hgi
  have h := decide_eq_true_eq.mp (List.all_eq_true.mp (okG19Word_lt55 fixed w hw) gi hgi)
  exact decide_eq_true (by omega)

lemma applyG19Word_fixes (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
    (u : Fin 1024) (hu : u ∈ fixed) : applySymWord w u = u := by
  induction w with
  | nil => rfl
  | cons gi tl ih =>
    simp only [okG19Word, List.all_cons, Bool.and_eq_true] at hw
    simp only [applySymWord, List.foldl_cons]
    have hfix : symFGen gi u = u := beq_iff_eq.mp (List.all_eq_true.mp hw.1.2 u hu)
    rw [hfix]; exact ih hw.2

lemma applyG19Word_inF (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
    (x : Fin 1024) : inF (applySymWord w x) = inF x := by
  have h0 := applySymWord_zero w (okG19Word_lt55 fixed w hw)
  simpa [zero_xor10, h0] using applySymWord_xor_inF w (okG19Word_lt56 fixed w hw) 0 x

lemma applyG19Word_maskU (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
    (x : Fin 1024) : maskU.testBit (applySymWord w x).val = maskU.testBit x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons gi tl ih =>
    simp only [okG19Word, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [applySymWord, List.foldl_cons]
    change maskU.testBit (applySymWord tl (symFGen gi x)).val = _
    rw [ih hw.2, g19_preserves_maskU gi hw.1.1]

lemma applyG19Word_inSpanU (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
    (x : Fin 1024) (hx : inSpanU x = true) : inSpanU (applySymWord w x) = true := by
  induction w generalizing x with
  | nil => exact hx
  | cons gi tl ih =>
    simp only [okG19Word, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [applySymWord, List.foldl_cons]
    exact ih hw.2 _ (g19_preserves_inSpanU gi hw.1.1 x hx)

/-- Master `G19` word action on `betaK3`: every `G19` word EITHER preserves `betaK3` on `span(U)`
OR transposes `betaK3` on `span(U)`! -/
lemma applyG19Word_betaK3 (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true) :
    (∀ u v : Fin 1024, inSpanU u = true → inSpanU v = true →
      betaK3 (applySymWord w u) (applySymWord w v) = betaK3 u v) ∨
    (∀ u v : Fin 1024, inSpanU u = true → inSpanU v = true →
      betaK3 (applySymWord w u) (applySymWord w v) = betaK3 v u) := by
  induction w with
  | nil => left; intro u v _ _; rfl
  | cons gi tl ih =>
    simp only [okG19Word, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases ih hw.2 with htl | htl <;> rcases g19_betaK3 gi hw.1.1 with hgi | hgi
    · left; intro u v hu hv
      simp only [applySymWord, List.foldl_cons]
      change betaK3 (applySymWord tl (symFGen gi u)) (applySymWord tl (symFGen gi v)) = _
      rw [htl _ _ (g19_preserves_inSpanU gi hw.1.1 u hu) (g19_preserves_inSpanU gi hw.1.1 v hv),
          hgi u v hu hv]
    · right; intro u v hu hv
      simp only [applySymWord, List.foldl_cons]
      change betaK3 (applySymWord tl (symFGen gi u)) (applySymWord tl (symFGen gi v)) = _
      rw [htl _ _ (g19_preserves_inSpanU gi hw.1.1 u hu) (g19_preserves_inSpanU gi hw.1.1 v hv),
          hgi u v hu hv]
    · right; intro u v hu hv
      simp only [applySymWord, List.foldl_cons]
      change betaK3 (applySymWord tl (symFGen gi u)) (applySymWord tl (symFGen gi v)) = _
      rw [htl _ _ (g19_preserves_inSpanU gi hw.1.1 u hu) (g19_preserves_inSpanU gi hw.1.1 v hv),
          hgi v u hv hu]
    · left; intro u v hu hv
      simp only [applySymWord, List.foldl_cons]
      change betaK3 (applySymWord tl (symFGen gi u)) (applySymWord tl (symFGen gi v)) = _
      rw [htl _ _ (g19_preserves_inSpanU gi hw.1.1 u hu) (g19_preserves_inSpanU gi hw.1.1 v hv),
          hgi v u hv hu]

/-- Helper color-parameterized base weight `Wcol` and perturbation `Ecol`. -/
def Wcol (isRed : Bool) (p : ℝ) (x y : Fin 1024) : ℝ :=
  if isRed then W1024 p x y else 1 - W1024 p x y

def Ecol (isRed : Bool) (d : ℝ) (x y : Fin 1024) : ℝ :=
  if isRed then E2048 d x y else -E2048 d x y

def rcol (isRed : Bool) (p : ℝ) : ℝ := if isRed then p else 1 - p

lemma Wcol_eq (isRed : Bool) (p : ℝ) (x y : Fin 1024) :
    Wcol isRed p x y =
      if okEdge isRed x y = true then (if inF (xor10 x y) = true then rcol isRed p else 1) else 0 := by
  cases isRed <;> unfold Wcol W1024 okEdge rcol <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hF : inF (xor10 x y) = true
    · simp [hF]
    · cases hQ : Q10 (xor10 x y) <;> simp [hF]
  · by_cases hF : inF (xor10 x y) = true
    · have hQ := inF_imp_Q10 _ hF
      simp [hF, hQ]
    · cases hQ : Q10 (xor10 x y) <;> simp [hF]

lemma Wcol_xor (isRed : Bool) (p : ℝ) (z x y : Fin 1024) :
    Wcol isRed p (xor10 z x) (xor10 z y) = Wcol isRed p x y := by
  have hx : xor10 (xor10 z x) (xor10 z y) = xor10 x y := by
    rw [xor10_assoc, xor10_comm x (xor10 z y), xor10_assoc, xor10_cancel_left, xor10_comm]
  unfold Wcol W1024; rw [hx]

lemma Ecol_eq (isRed : Bool) (d : ℝ) (x y : Fin 1024) :
    Ecol isRed d x y =
      if inF (xor10 x y) = true then
        (if isRed then 1 else -1) * d *
          ((signInt (if !part10 x then betaK3 x y else betaK3 y x) : Int) : ℝ)
      else 0 := by
  unfold Ecol E2048 signInt
  by_cases hF : inF (xor10 x y) = true
  · rw [if_pos hF, if_pos hF]
    cases isRed <;> cases (if !part10 x then betaK3 x y else betaK3 y x) <;> simp
  · rw [if_neg hF, if_neg hF]; cases isRed <;> simp

lemma sum_bij_G19 {β : Type*} [AddCommMonoid β] (w : List Nat) (P Q : Fin 1024 → Bool)
    (g h : Fin 1024 → β)
    (hPQ : ∀ x, Q (applySymWord w x) = P x) (hgh : ∀ x, P x = true → h (applySymWord w x) = g x) :
    ∑ x ∈ Finset.univ.filter (fun x => P x), g x =
    ∑ y ∈ Finset.univ.filter (fun y => Q y), h y := by
  let e := Equiv.ofBijective (applySymWord w) (applySymWord_bijective w)
  refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change Q (applySymWord w x) = true; rw [hPQ, hx]
  · intro x1 _ x2 _ heq; exact e.injective heq
  · intro y hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := hPQ (e.symm y); change Q (e (e.symm y)) = P (e.symm y) at this
    rw [e.apply_symm_apply] at this; rw [← this, hy]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (hgh x hx).symm

lemma testBit_or_single_delta (m : Nat) (v i : Fin 1024) :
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

/-! ### Part 2: Exact `Delta_4` Soundness (`c4Sum`) -/

lemma degF4Cycle_le_four (x1 x2 x3 y : Fin 1024) : degF4Cycle x1 x2 x3 y ≤ 4 := by
  unfold degF4Cycle b2n; split_ifs <;> omega

lemma degF4Cycle_le_two_of_cycle (x1 x2 x3 y : Fin 1024)
    (h1 : inF x1 = true) (h12 : inF (xor10 x1 x2) = true) (h3 : inF x3 = true) :
    degF4Cycle x1 x2 x3 y ≤ 2 := by
  have hp1 : part10 x1 = true := inF_imp_part10 x1 h1
  have hp12 : part10 (xor10 x1 x2) = true := inF_imp_part10 _ h12
  have hp2 : part10 x2 = false := by rw [part10_xor, hp1] at hp12; cases h : part10 x2 <;> simp_all
  have hp3 : part10 x3 = true := inF_imp_part10 x3 h3
  unfold degF4Cycle b2n
  cases hpy : part10 y
  · have hf0 : inF y = false := by
      cases h : inF y
      · rfl
      · have := inF_imp_part10 y h; rw [hpy] at this; exact absurd this (by decide)
    have hf2 : inF (xor10 x2 y) = false := by
      cases h : inF (xor10 x2 y)
      · rfl
      · have := inF_imp_part10 _ h; rw [part10_xor, hp2, hpy] at this; exact absurd this (by decide)
    simp only [hf0, hf2, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · have hf1 : inF (xor10 x1 y) = false := by
      cases h : inF (xor10 x1 y)
      · rfl
      · have := inF_imp_part10 _ h; rw [part10_xor, hp1, hpy] at this; exact absurd this (by decide)
    have hf3 : inF (xor10 x3 y) = false := by
      cases h : inF (xor10 x3 y)
      · rfl
      · have := inF_imp_part10 _ h; rw [part10_xor, hp3, hpy] at this; exact absurd this (by decide)
    simp only [hf1, hf3, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

def evalD4L3Spec (isRed : Bool) (x1 x2 x3 : Fin 1024) : Z6 :=
  let s2 : Int := signInt (betaK3 x2 (xor10 x1 x3)) + signInt (betaK3 (xor10 x1 x3) x2)
  if !(okEdge isRed 0 x2 && okEdge isRed x1 x3) then 0
  else
    let kd := b2n (inF x2) + b2n (inF (xor10 x1 x3))
    let nb := Finset.univ.filter fun y : Fin 1024 =>
      okEdge isRed 0 y && okEdge isRed x1 y && okEdge isRed x2 y && okEdge isRed x3 y
    ∑ y4 ∈ nb, ∑ y5 ∈ nb,
      if okEdge isRed y4 y5 then
        Z6.single (kd + degF4Cycle x1 x2 x3 y4 + degF4Cycle x1 x2 x3 y5 + b2n (inF (xor10 y4 y5))) s2
      else 0

-- Helper: `evalD4L3Core` soundness wrapper uses maxHeartbeats 400000 for 15-step chain check
set_option maxHeartbeats 400000 in
private lemma evalD4L3Core_eq (isRed : Bool) (x1 x2 x3 : Fin 1024) (kd : Nat) (s2 : Int)
    (ok_list : List (Fin 1024)) (nb : Finset (Fin 1024))
    (hnd : ok_list.Nodup) (hmem : ∀ v : Fin 1024, v ∈ ok_list ↔ v ∈ nb) :
    evalD4L3Core isRed x1 x2 x3 kd s2 ok_list =
    ∑ y4 ∈ nb, ∑ y5 ∈ nb,
      if okEdge isRed y4 y5 then
        Z6.single (kd + degF4Cycle x1 x2 x3 y4 + degF4Cycle x1 x2 x3 y5 + b2n (inF (xor10 y4 y5))) s2
      else 0 := by
  unfold evalD4L3Core
  let bucketStep := fun (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                              Nat × Nat × Nat × Nat × Nat) (y : Fin 1024) =>
    let (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) := st
    let bit := 1 <<< y.val
    match degF4Cycle x1 x2 x3 y with
    | 0 => (y :: l0, l1, l2, l3, l4, m0 ||| bit, m1, m2, m3, m4)
    | 1 => (l0, y :: l1, l2, l3, l4, m0, m1 ||| bit, m2, m3, m4)
    | 2 => (l0, l1, y :: l2, l3, l4, m0, m1, m2 ||| bit, m3, m4)
    | 3 => (l0, l1, l2, y :: l3, l4, m0, m1, m2, m3 ||| bit, m4)
    | _ => (l0, l1, l2, l3, y :: l4, m0, m1, m2, m3, m4 ||| bit)
  let getL (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                 Nat × Nat × Nat × Nat × Nat) (k : Fin 5) : List (Fin 1024) :=
    match k.val with | 0 => st.1 | 1 => st.2.1 | 2 => st.2.2.1 | 3 => st.2.2.2.1 | _ => st.2.2.2.2.1
  let getM (st : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                 Nat × Nat × Nat × Nat × Nat) (k : Fin 5) : Nat :=
    match k.val with | 0 => st.2.2.2.2.2.1 | 1 => st.2.2.2.2.2.2.1 | 2 => st.2.2.2.2.2.2.2.1
                     | 3 => st.2.2.2.2.2.2.2.2.1 | _ => st.2.2.2.2.2.2.2.2.2
  have hbuck : ∀ (xs : List (Fin 1024)) (st0 : _),
      xs.Nodup →
      (∀ k : Fin 5, (getL st0 k).Nodup ∧ (∀ v ∈ getL st0 k, v ∉ xs) ∧
        (∀ v : Fin 1024, (getM st0 k).testBit v.val = true ↔ v ∈ getL st0 k)) →
      ∀ k : Fin 5, (getL (xs.foldl bucketStep st0) k).Nodup ∧
        (∀ v : Fin 1024, v ∈ getL (xs.foldl bucketStep st0) k ↔ (v ∈ getL st0 k ∨ (v ∈ xs ∧ degF4Cycle x1 x2 x3 v = k.val))) ∧
        (∀ v : Fin 1024, (getM (xs.foldl bucketStep st0) k).testBit v.val = true ↔ v ∈ getL (xs.foldl bucketStep st0) k) := by
    intro xs
    induction xs with
    | nil => intro st0 _ h0 k; exact ⟨(h0 k).1, fun v => by simp, (h0 k).2.2⟩
    | cons x tl ih =>
      intro st0 hnd' h0
      rw [List.nodup_cons] at hnd'
      have hst1 : ∀ k : Fin 5, (getL (bucketStep st0 x) k).Nodup ∧
          (∀ v ∈ getL (bucketStep st0 x) k, v ∉ tl) ∧
          (∀ v : Fin 1024, (getM (bucketStep st0 x) k).testBit v.val = true ↔ v ∈ getL (bucketStep st0 x) k) := by
        intro k
        obtain ⟨hnd0, hnot0, hbit0⟩ := h0 k
        have hdle := degF4Cycle_le_four x1 x2 x3 x
        have hcases : degF4Cycle x1 x2 x3 x = 0 ∨ degF4Cycle x1 x2 x3 x = 1 ∨ degF4Cycle x1 x2 x3 x = 2 ∨
                      degF4Cycle x1 x2 x3 x = 3 ∨ degF4Cycle x1 x2 x3 x = 4 := by omega
        rcases hcases with hd | hd | hd | hd | hd <;> fin_cases k <;>
          simp only [bucketStep, getL, getM, hd] at hnd0 hnot0 hbit0 ⊢
        all_goals
          first
          | exact ⟨hnd0, fun v hv htl => hnot0 v hv (List.mem_cons_of_mem x htl), hbit0⟩
          | exact ⟨List.nodup_cons.mpr ⟨fun hx => hnot0 x hx (List.mem_cons_self ..), hnd0⟩,
              fun v hv => (List.mem_cons.mp hv).elim (fun hvx => hvx ▸ hnd'.1) (fun h htl => hnot0 v h (List.mem_cons_of_mem x htl)),
              fun v => by rw [testBit_or_single_delta, Bool.or_eq_true, decide_eq_true_eq, hbit0 v, List.mem_cons]; tauto⟩
      have hrec := ih (bucketStep st0 x) hnd'.2 hst1
      intro k; obtain ⟨h1, h2, h3⟩ := hrec k
      refine ⟨h1, fun v => ?_, h3⟩
      rw [List.foldl_cons, h2 v]
      have hmem1 : v ∈ getL (bucketStep st0 x) k ↔ (v ∈ getL st0 k ∨ (v = x ∧ degF4Cycle x1 x2 x3 v = k.val)) := by
        have hdle := degF4Cycle_le_four x1 x2 x3 x
        have hcases : degF4Cycle x1 x2 x3 x = 0 ∨ degF4Cycle x1 x2 x3 x = 1 ∨ degF4Cycle x1 x2 x3 x = 2 ∨
                      degF4Cycle x1 x2 x3 x = 3 ∨ degF4Cycle x1 x2 x3 x = 4 := by omega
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
  set st := ok_list.foldl bucketStep ([], [], [], [], [], 0, 0, 0, 0, 0)
  have hst := hbuck ok_list ([], [], [], [], [], 0, 0, 0, 0, 0)
    hnd (fun k => by fin_cases k <;> simp [getL, getM, Nat.zero_testBit])
  let S (k : Fin 5) : Finset (Fin 1024) := nb.filter fun v => degF4Cycle x1 x2 x3 v = k.val
  have hL_eq : ∀ k : Fin 5, (getL st k).toFinset = S k := by
    intro k; ext v
    rw [List.mem_toFinset, (hst k).2.1 v]
    have hempty : v ∉ getL ([], [], [], [], [], 0, 0, 0, 0, 0) k := by fin_cases k <;> simp [getL]
    simp only [hempty, false_or, hmem, S, Finset.mem_filter]
  have hM_eq : ∀ (k : Fin 5) (v : Fin 1024), (getM st k).testBit v.val = true ↔ v ∈ S k := by
    intro k v; rw [(hst k).2.2 v, ← List.mem_toFinset, hL_eq k]
  let B (k1 k2 : Fin 5) : Z6 :=
    ∑ y4 ∈ S k1, ∑ y5 ∈ S k2,
      if okEdge isRed y4 y5 then
        Z6.single (kd + k1.val + k2.val + b2n (inF (xor10 y4 y5))) s2
      else 0
  have hB_symm : ∀ k1 k2 : Fin 5, B k2 k1 = B k1 k2 := by
    intro k1 k2; dsimp only [B]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y4 _ => Finset.sum_congr rfl fun y5 _ => ?_
    rw [okEdge_symm, xor10_comm, show kd + k2.val + k1.val = kd + k1.val + k2.val by omega]
  have hpop0 : ∀ m : Nat, (if m == 0 then 0 else pop1024 m) = pop1024 m := by
    intro m; by_cases hm : m = 0
    · subst hm; rfl
    · simp [beq_false_of_ne hm]
  have hfold_pair : ∀ (lk : List (Fin 1024)) (mk a0 b0 : Nat),
      lk.foldl (fun (a, b) y =>
        let mnf := mk &&& nonFEdgeMask isRed y
        let cnf := if mnf == 0 then 0 else pop1024 mnf
        let mf  := mk &&& fMask y
        let cf  := if mf == 0 then 0 else pop1024 mf
        (a + cnf, b + cf)) (a0, b0) =
      (a0 + (lk.map fun y => pop1024 (mk &&& nonFEdgeMask isRed y)).sum,
       b0 + (lk.map fun y => pop1024 (mk &&& fMask y)).sum) := by
    intro lk mk
    induction lk with
    | nil => intro a0 b0; simp
    | cons v tl ih =>
      intro a0 b0
      rw [List.foldl_cons]
      have h := ih (a0 + pop1024 (mk &&& nonFEdgeMask isRed v)) (b0 + pop1024 (mk &&& fMask v))
      simp only [hpop0] at h ⊢
      rw [h]; simp only [List.map_cons, List.sum_cons]; ext <;> omega
  have hB_split : ∀ k1 k2 : Fin 5,
      B k1 k2 =
        Z6.single (kd + k1.val + k2.val)
          (s2 * ((((getL st k1).map fun y => pop1024 (getM st k2 &&& nonFEdgeMask isRed y)).sum : Nat) : Int)) +
        Z6.single (kd + k1.val + k2.val + 1)
          (s2 * ((((getL st k1).map fun y => pop1024 (getM st k2 &&& fMask y)).sum : Nat) : Int)) := by
    intro k1 k2; apply Z6.ext_get; intro d
    rw [Z6.get_add, Z6.get_single, Z6.get_single]
    rw [← List.sum_toFinset _ (hst k1).1, ← List.sum_toFinset _ (hst k1).1, hL_eq k1]
    dsimp only [B]; rw [Z6.get_sum]; simp_rw [Z6.get_sum]
    have hinner : ∀ y4 ∈ S k1,
        (∑ y5 ∈ S k2, (if okEdge isRed y4 y5 then
          Z6.single (kd + k1.val + k2.val + b2n (inF (xor10 y4 y5))) s2 else 0).get d) =
        (if kd + k1.val + k2.val = d.val then s2 * (pop1024 (getM st k2 &&& nonFEdgeMask isRed y4) : Int) else 0) +
        (if kd + k1.val + k2.val + 1 = d.val then s2 * (pop1024 (getM st k2 &&& fMask y4) : Int) else 0) := by
      intro y4 _
      rw [pop1024_eq, pop1024_eq]
      have hc1 : (Finset.univ.filter fun i : Fin 1024 => (getM st k2 &&& nonFEdgeMask isRed y4).testBit i.val).card =
          ((S k2).filter (fun y5 => nonFEdge isRed y4 y5 = true)).card := by
        apply congrArg Finset.card; ext y5
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
          hM_eq k2 y5, testBit_nonFEdgeMask]
      have hc2 : (Finset.univ.filter fun i : Fin 1024 => (getM st k2 &&& fMask y4).testBit i.val).card =
          ((S k2).filter (fun y5 => inF (xor10 y4 y5) = true)).card := by
        apply congrArg Finset.card; ext y5
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
          hM_eq k2 y5, testBit_fMask]
      rw [hc1, hc2, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      have hterm : ∀ y5 ∈ S k2,
          (if okEdge isRed y4 y5 = true then
            Z6.single (kd + k1.val + k2.val + b2n (inF (xor10 y4 y5))) s2 else 0).get d =
          (if nonFEdge isRed y4 y5 = true then if kd + k1.val + k2.val = d.val then s2 else 0 else 0) +
          (if inF (xor10 y4 y5) = true then if kd + k1.val + k2.val + 1 = d.val then s2 else 0 else 0) := by
        intro y5 _
        obtain ⟨hiff, hdisj⟩ := okEdge_iff_disj isRed y4 y5
        by_cases hnf : nonFEdge isRed y4 y5 = true
        · have hf : inF (xor10 y4 y5) = false := Bool.eq_false_iff.mpr fun hf => hdisj ⟨hnf, hf⟩
          have hok : okEdge isRed y4 y5 = true := hiff.mpr (Or.inl hnf)
          simp [hok, hnf, hf, b2n, Z6.get_single]
        · by_cases hf : inF (xor10 y4 y5) = true
          · have hok : okEdge isRed y4 y5 = true := hiff.mpr (Or.inr hf)
            simp [hok, hnf, hf, b2n, Z6.get_single]
          · have hok : ¬ okEdge isRed y4 y5 = true := fun h => (hiff.mp h).elim hnf hf
            simp [hok, hnf, hf, Z6.get_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases heq : kd + k1.val + k2.val = d.val
        · simp only [heq, ↓reduceIte, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one]
          exact (Finset.sum_filter _ _).symm
        · simp only [heq, ↓reduceIte, ite_self, Finset.sum_const_zero]
      · by_cases heq : kd + k1.val + k2.val + 1 = d.val
        · simp only [heq, ↓reduceIte, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one]
          exact (Finset.sum_filter _ _).symm
        · simp only [heq, ↓reduceIte, ite_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases heq : kd + k1.val + k2.val = d.val
      · simp only [heq, ↓reduceIte, Nat.cast_sum, Finset.mul_sum]
      · simp only [heq, ↓reduceIte, Finset.sum_const_zero]
    · by_cases heq : kd + k1.val + k2.val + 1 = d.val
      · simp only [heq, ↓reduceIte, Nat.cast_sum, Finset.mul_sum]
      · simp only [heq, ↓reduceIte, Finset.sum_const_zero]
  have hpairSum_eq : ∀ (k1 k2 : Fin 5) (acc : Z6),
      evalD4Pair isRed kd s2 k1.val k2.val (getL st k1) (getM st k2) acc =
      acc + (if k1 = k2 then 1 else 2) • B k1 k2 := by
    intro k1 k2 acc
    unfold evalD4Pair
    by_cases hemp : (getM st k2 == 0 || (getL st k1).isEmpty) = true
    · rw [if_pos hemp]
      have hB0 : B k1 k2 = 0 := by
        rw [hB_split k1 k2]
        simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hemp
        rcases hemp with hm0 | hl0
        · have hpopz : ∀ y, pop1024 (getM st k2 &&& y) = 0 := fun y => by rw [hm0, Nat.zero_and]; rfl
          simp only [hpopz, List.sum_map_zero, Nat.cast_zero, mul_zero, Z6.single_zero, add_zero]
        · simp only [hl0, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, Z6.single_zero, add_zero]
      rw [hB0, smul_zero, add_zero]
    · rw [if_neg hemp, hfold_pair]
      simp only [zero_add]
      have hadd0 : ∀ (x : Z6) (k : Nat) (m : Int) (c : Nat),
          (if c == 0 then x else x.addAt k (m * (c : Int))) = x + Z6.single k (m * (c : Int)) := by
        intro x k m c; by_cases hc : c = 0
        · subst hc; simp [Z6.single_zero]
        · simp [hc, Z6.addAt_eq_add_single]
      rw [hadd0, hadd0]
      have hmult_eq : (if k1.val == k2.val then s2 else 2 * s2) = ((if k1 = k2 then (1 : Nat) else 2) : Int) * s2 := by
        by_cases h : k1 = k2
        · subst h; simp
        · have hne : k1.val ≠ k2.val := fun hv => h (Fin.ext hv)
          simp [h, beq_false_of_ne hne]
      rw [hmult_eq, mul_assoc, mul_assoc]
      rw [Z6.zsmul_single ((if k1 = k2 then (1 : Nat) else 2) : Int),
          Z6.zsmul_single ((if k1 = k2 then (1 : Nat) else 2) : Int)]
      rw [add_assoc, ← Z6.zsmul_add, ← hB_split k1 k2]
      by_cases h : k1 = k2
      · simp only [h, ↓reduceIte]; exact congrArg (acc + ·) (Z6.zsmul_natCast 1 (B k2 k2))
      · simp only [h, ↓reduceIte]; exact congrArg (acc + ·) (Z6.zsmul_natCast 2 (B k1 k2))
  have hchain : ∀ (st' : List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) × List (Fin 1024) ×
                         Nat × Nat × Nat × Nat × Nat),
      st' = st →
      (match st' with
       | (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) =>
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
         evalD4Pair isRed kd s2 4 4 l4 m4 acc) =
      ((if (0:Fin 5) = 0 then 1 else 2) • B 0 0) + ((if (0:Fin 5) = 1 then 1 else 2) • B 0 1) +
      ((if (0:Fin 5) = 2 then 1 else 2) • B 0 2) + ((if (0:Fin 5) = 3 then 1 else 2) • B 0 3) +
      ((if (0:Fin 5) = 4 then 1 else 2) • B 0 4) + ((if (1:Fin 5) = 1 then 1 else 2) • B 1 1) +
      ((if (1:Fin 5) = 2 then 1 else 2) • B 1 2) + ((if (1:Fin 5) = 3 then 1 else 2) • B 1 3) +
      ((if (1:Fin 5) = 4 then 1 else 2) • B 1 4) + ((if (2:Fin 5) = 2 then 1 else 2) • B 2 2) +
      ((if (2:Fin 5) = 3 then 1 else 2) • B 2 3) + ((if (2:Fin 5) = 4 then 1 else 2) • B 2 4) +
      ((if (3:Fin 5) = 3 then 1 else 2) • B 3 3) + ((if (3:Fin 5) = 4 then 1 else 2) • B 3 4) +
      ((if (4:Fin 5) = 4 then 1 else 2) • B 4 4) := by
    intro ⟨l0, l1, l2, l3, l4, m0, m1, m2, m3, m4⟩ hst_eq
    have hp : ∀ k1 k2 : Fin 5, ∀ acc,
        evalD4Pair isRed kd s2 k1.val k2.val
          (getL (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) k1)
          (getM (l0, l1, l2, l3, l4, m0, m1, m2, m3, m4) k2) acc =
        acc + (if k1 = k2 then 1 else 2) • B k1 k2 := fun k1 k2 acc => by
      rw [hst_eq]; exact hpairSum_eq k1 k2 acc
    dsimp only
    have e00 : ∀ acc, evalD4Pair isRed kd s2 0 0 l0 m0 acc = acc + (if (0:Fin 5) = 0 then 1 else 2) • B 0 0 := hp 0 0
    have e01 : ∀ acc, evalD4Pair isRed kd s2 0 1 l0 m1 acc = acc + (if (0:Fin 5) = 1 then 1 else 2) • B 0 1 := hp 0 1
    have e02 : ∀ acc, evalD4Pair isRed kd s2 0 2 l0 m2 acc = acc + (if (0:Fin 5) = 2 then 1 else 2) • B 0 2 := hp 0 2
    have e03 : ∀ acc, evalD4Pair isRed kd s2 0 3 l0 m3 acc = acc + (if (0:Fin 5) = 3 then 1 else 2) • B 0 3 := hp 0 3
    have e04 : ∀ acc, evalD4Pair isRed kd s2 0 4 l0 m4 acc = acc + (if (0:Fin 5) = 4 then 1 else 2) • B 0 4 := hp 0 4
    have e11 : ∀ acc, evalD4Pair isRed kd s2 1 1 l1 m1 acc = acc + (if (1:Fin 5) = 1 then 1 else 2) • B 1 1 := hp 1 1
    have e12 : ∀ acc, evalD4Pair isRed kd s2 1 2 l1 m2 acc = acc + (if (1:Fin 5) = 2 then 1 else 2) • B 1 2 := hp 1 2
    have e13 : ∀ acc, evalD4Pair isRed kd s2 1 3 l1 m3 acc = acc + (if (1:Fin 5) = 3 then 1 else 2) • B 1 3 := hp 1 3
    have e14 : ∀ acc, evalD4Pair isRed kd s2 1 4 l1 m4 acc = acc + (if (1:Fin 5) = 4 then 1 else 2) • B 1 4 := hp 1 4
    have e22 : ∀ acc, evalD4Pair isRed kd s2 2 2 l2 m2 acc = acc + (if (2:Fin 5) = 2 then 1 else 2) • B 2 2 := hp 2 2
    have e23 : ∀ acc, evalD4Pair isRed kd s2 2 3 l2 m3 acc = acc + (if (2:Fin 5) = 3 then 1 else 2) • B 2 3 := hp 2 3
    have e24 : ∀ acc, evalD4Pair isRed kd s2 2 4 l2 m4 acc = acc + (if (2:Fin 5) = 4 then 1 else 2) • B 2 4 := hp 2 4
    have e33 : ∀ acc, evalD4Pair isRed kd s2 3 3 l3 m3 acc = acc + (if (3:Fin 5) = 3 then 1 else 2) • B 3 3 := hp 3 3
    have e34 : ∀ acc, evalD4Pair isRed kd s2 3 4 l3 m4 acc = acc + (if (3:Fin 5) = 4 then 1 else 2) • B 3 4 := hp 3 4
    have e44 : ∀ acc, evalD4Pair isRed kd s2 4 4 l4 m4 acc = acc + (if (4:Fin 5) = 4 then 1 else 2) • B 4 4 := hp 4 4
    rw [e44, e34, e33, e24, e23, e22, e14, e13, e12, e11, e04, e03, e02, e01, e00]
    change 0 + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ = _
    rw [zero_add]
  refine Eq.trans (hchain _ rfl) ?_
  have hpart : ∀ (G : Fin 1024 → Z6), ∑ v ∈ nb, G v = ∑ k : Fin 5, ∑ v ∈ S k, G v := by
    intro G
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := nb) (t := (Finset.univ : Finset (Fin 5)))
      (g := fun v => (⟨degF4Cycle x1 x2 x3 v, by have := degF4Cycle_le_four x1 x2 x3 v; omega⟩ : Fin 5))
      (fun _ _ => Finset.mem_univ _) G).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [S, Fin.ext_iff]
  rw [hpart]
  have hrhs : ∑ k1 : Fin 5, ∑ y4 ∈ S k1, ∑ y5 ∈ nb,
        (if okEdge isRed y4 y5 then Z6.single (kd + degF4Cycle x1 x2 x3 y4 + degF4Cycle x1 x2 x3 y5 + b2n (inF (xor10 y4 y5))) s2 else 0) =
      ∑ k1 : Fin 5, ∑ k2 : Fin 5, B k1 k2 := by
    refine Finset.sum_congr rfl fun k1 _ => ?_
    trans ∑ y4 ∈ S k1, ∑ k2 : Fin 5, ∑ y5 ∈ S k2,
        (if okEdge isRed y4 y5 then Z6.single (kd + k1.val + k2.val + b2n (inF (xor10 y4 y5))) s2 else 0)
    · refine Finset.sum_congr rfl fun y4 hy4 => ?_
      rw [hpart]
      refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun y5 hy5 => ?_
      have hk1 : degF4Cycle x1 x2 x3 y4 = k1.val := (Finset.mem_filter.mp hy4).2
      have hk2 : degF4Cycle x1 x2 x3 y5 = k2.val := (Finset.mem_filter.mp hy5).2
      rw [hk1, hk2]
    · rw [Finset.sum_comm]
  rw [hrhs, Fin.sum_univ_five]
  simp only [Fin.sum_univ_five, Fin.reduceEq, ↓reduceIte, one_nsmul, two_nsmul]
  rw [hB_symm 1 0, hB_symm 2 0, hB_symm 3 0, hB_symm 4 0,
      hB_symm 2 1, hB_symm 3 1, hB_symm 4 1, hB_symm 3 2, hB_symm 4 2, hB_symm 4 3]
  abel

theorem evalD4L3_eq_spec (isRed : Bool) (x1 x2 x3 : Fin 1024) :
    evalD4L3 isRed x1 x2 x3 = evalD4L3Spec isRed x1 x2 x3 := by
  unfold evalD4L3 evalD4L3Spec
  simp only [signInt]
  set s2 : Int := (if betaK3 x2 (xor10 x1 x3) then -1 else 1) + (if betaK3 (xor10 x1 x3) x2 then -1 else 1)
  by_cases hok : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = true
  · simp only [hok, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : s2 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte, Z6.single_zero, ite_self, Finset.sum_const_zero]; rfl
    · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte]
      exact evalD4L3Core_eq isRed x1 x2 x3 _ s2 _ _ (extractMask_nodup _) (fun v => by
        rw [mem_extractMask_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, testBit_okEdgeMask])
  · have hokf : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = false := Bool.eq_false_iff.mpr hok
    simp [hokf]; rfl

def d4HistSpec (isRed : Bool) : Z6 :=
  ∑ x1 ∈ Finset.univ.filter (fun x1 : Fin 1024 => inF x1 = true),
  ∑ x2 ∈ Finset.univ.filter (fun x2 : Fin 1024 => inF (xor10 x1 x2) = true),
  ∑ x3 ∈ Finset.univ.filter (fun x3 : Fin 1024 => inF x3 && inF (xor10 x2 x3)),
    evalD4L3Spec isRed x1 x2 x3

lemma orbit_rep_mem_or_zero (mask : Nat) (okWord : List Nat → Bool)
    (applyW : List Nat → Fin 1024 → Fin 1024) (orbs : OrbList)
    (hinv : ∀ w x, okWord w = true → mask.testBit (applyW w x).val = mask.testBit x.val)
    (hcheck : checkOrbitPartition mask okWord applyW orbs = true) :
    ∀ p ∈ orbs, p.1 < 1024 → p.2.length = 0 ∨ mask.testBit p.1 = true := by
  have hsum := sum_mask_eq_of_checkOrbits (β := Nat) mask okWord applyW orbs
    (fun i => if mask.testBit i.val then 0 else 1)
    (fun w x hw => by simp [hinv w x hw]) hcheck
  have hlhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => mask.testBit i.val),
      if mask.testBit i.val then 0 else 1) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  rw [hlhs] at hsum
  intro p hp hlt
  have h0 : (if _ : p.1 < 1024 then p.2.length • (if mask.testBit p.1 then 0 else 1) else 0) = 0 :=
    List.sum_eq_zero_iff.mp hsum.symm _ (List.mem_map_of_mem hp)
  simp only [hlt, ↓reduceDIte, smul_eq_mul] at h0
  cases hm : mask.testBit p.1
  · left; exact List.length_eq_zero_iff.mpr (by simpa [hm] using h0)
  · right; rfl

theorem d4HistSpec_eq_of_evalD4Tree (isRed : Bool) (tree : D4Tree1) (res : Z6)
    (heval : evalD4Tree isRed tree = some res) :
    d4HistSpec isRed = res := by
  let f3 (x1 x2 x3 : Fin 1024) : Z6 :=
    if inF x1 && inF (xor10 x1 x2) && inF x3 then evalD4L3Spec isRed x1 x2 x3 else 0
  let f2 (x1 x2 : Fin 1024) : Z6 :=
    ∑ x3 ∈ Finset.univ.filter (fun v : Fin 1024 => (fMask 0 &&& fMask x2).testBit v.val), f3 x1 x2 x3
  let f1 (x1 : Fin 1024) : Z6 :=
    ∑ x2 ∈ Finset.univ.filter (fun v : Fin 1024 => (fMask x1).testBit v.val), f2 x1 x2
  have hinv_f3 : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
      (x1 x2 x3 : Fin 1024),
      f3 x1 x2 x3 = f3 (applySymWord w x1) (applySymWord w x2) (applySymWord w x3) := by
    intro fixed w hw x1 x2 x3
    have hlt55 := okG19Word_lt55 fixed w hw
    have hlt56 := okG19Word_lt56 fixed w hw
    have h0 := applySymWord_zero w hlt55
    dsimp only [f3]
    have hguard : (inF (applySymWord w x1) && inF (xor10 (applySymWord w x1) (applySymWord w x2)) &&
                   inF (applySymWord w x3)) = (inF x1 && inF (xor10 x1 x2) && inF x3) := by
      rw [applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56, applyG19Word_inF fixed w hw]
    rw [hguard]
    by_cases hg : (inF x1 && inF (xor10 x1 x2) && inF x3) = true
    · simp only [hg, ↓reduceIte]
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨h1, h12⟩, h3⟩ := hg
      have hu_sp : inSpanU x2 = true := by
        have := inF_xor_inSpanU x1 (xor10 x1 x2) h1 h12
        rwa [xor10_cancel_left] at this
      have hv_sp : inSpanU (xor10 x1 x3) = true := inF_xor_inSpanU x1 x3 h1 h3
      have hs2 : signInt (betaK3 (applySymWord w x2) (xor10 (applySymWord w x1) (applySymWord w x3))) +
                 signInt (betaK3 (xor10 (applySymWord w x1) (applySymWord w x3)) (applySymWord w x2)) =
                 signInt (betaK3 x2 (xor10 x1 x3)) + signInt (betaK3 (xor10 x1 x3) x2) := by
        rw [← applySymWord_linear w hlt55 x1 x3]
        rcases applyG19Word_betaK3 fixed w hw with hpres | htrans
        · rw [hpres x2 (xor10 x1 x3) hu_sp hv_sp, hpres (xor10 x1 x3) x2 hv_sp hu_sp]
        · rw [htrans x2 (xor10 x1 x3) hu_sp hv_sp, htrans (xor10 x1 x3) x2 hv_sp hu_sp, add_comm]
      dsimp only [evalD4L3Spec]
      have hok02 : okEdge isRed 0 (applySymWord w x2) = okEdge isRed 0 x2 := by
        simpa [h0] using applySymWord_okEdge isRed w hlt56 0 x2
      have hok13 : okEdge isRed (applySymWord w x1) (applySymWord w x3) = okEdge isRed x1 x3 :=
        applySymWord_okEdge isRed w hlt56 x1 x3
      rw [hs2, hok02, hok13]
      by_cases hok : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hkd : b2n (inF (applySymWord w x2)) + b2n (inF (xor10 (applySymWord w x1) (applySymWord w x3))) =
                   b2n (inF x2) + b2n (inF (xor10 x1 x3)) := by
          rw [applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56]
        have hdeg : ∀ y, degF4Cycle (applySymWord w x1) (applySymWord w x2) (applySymWord w x3) (applySymWord w y) =
                         degF4Cycle x1 x2 x3 y := fun y => by
          unfold degF4Cycle
          rw [applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56,
              applySymWord_xor_inF w hlt56, applySymWord_xor_inF w hlt56]
        have hnb : ∀ y,
            (okEdge isRed 0 (applySymWord w y) && okEdge isRed (applySymWord w x1) (applySymWord w y) &&
             okEdge isRed (applySymWord w x2) (applySymWord w y) && okEdge isRed (applySymWord w x3) (applySymWord w y)) =
            (okEdge isRed 0 y && okEdge isRed x1 y && okEdge isRed x2 y && okEdge isRed x3 y) := fun y => by
          have e0 : okEdge isRed 0 (applySymWord w y) = okEdge isRed 0 y := by
            simpa [h0] using applySymWord_okEdge isRed w hlt56 0 y
          rw [e0, applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56, applySymWord_okEdge isRed w hlt56]
        refine sum_bij_G19 w _ _ _ _ hnb fun y4 _ => ?_
        exact (sum_bij_G19 w _ _ _ _ hnb fun y5 _ => by
          rw [applySymWord_okEdge isRed w hlt56, hkd, hdeg y4, hdeg y5, applySymWord_xor_inF w hlt56]).symm
      · have hokf : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = false := Bool.eq_false_iff.mpr hok
        simp [hokf]
    · simp [hg]
  have hinv_f2 : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okG19Word fixed w = true)
      (x1 x2 : Fin 1024), f2 x1 x2 = f2 (applySymWord w x1) (applySymWord w x2) := by
    intro fixed w hw x1 x2
    have hlt56 := okG19Word_lt56 fixed w hw
    dsimp only [f2]
    refine sum_bij_G19 w _ _ _ _ (fun y => by
      simp only [Nat.testBit_and, testBit_fMask, zero_xor10,
        applyG19Word_inF fixed w hw, applySymWord_xor_inF w hlt56]) (fun x3 _ => (hinv_f3 fixed w hw x1 x2 x3).symm)
  have hinv_f1 : ∀ (w : List Nat) (hw : okG19Word [] w = true) (x1 : Fin 1024),
      f1 x1 = f1 (applySymWord w x1) := by
    intro w hw x1
    have hlt56 := okG19Word_lt56 [] w hw
    dsimp only [f1]
    refine sum_bij_G19 w _ _ _ _ (fun y => by
      simp only [testBit_fMask, applySymWord_xor_inF w hlt56]) (fun x2 _ => (hinv_f2 [] w hw x1 x2).symm)
  have hspec_eq : d4HistSpec isRed =
      ∑ x1 ∈ Finset.univ.filter (fun v : Fin 1024 => (fMask 0).testBit v.val), f1 x1 := by
    unfold d4HistSpec
    refine Finset.sum_congr (by ext v; simp [testBit_fMask, zero_xor10]) fun x1 hx1 => ?_
    have h1 : inF x1 = true := by simpa [testBit_fMask, zero_xor10] using (Finset.mem_filter.mp hx1).2
    dsimp only [f1]
    refine Finset.sum_congr (by ext v; simp [testBit_fMask]) fun x2 hx2 => ?_
    have h12 : inF (xor10 x1 x2) = true := by simpa [testBit_fMask] using (Finset.mem_filter.mp hx2).2
    dsimp only [f2]
    refine Finset.sum_congr (by ext v; simp [Nat.testBit_and, testBit_fMask, zero_xor10]) fun x3 hx3 => ?_
    have h3 : inF x3 = true := by
      have h3' := (Finset.mem_filter.mp hx3).2
      simp only [Nat.testBit_and, testBit_fMask, zero_xor10, Bool.and_eq_true] at h3'
      exact h3'.1
    dsimp only [f3]; simp [h1, h12, h3]
  -- Unfold `evalD4Tree` and fold all three orbit levels!
  unfold evalD4Tree at heval
  by_cases hc1 : checkOrbitPartition (fMask 0) (okG19Word []) applySymWord
      (tree.map fun (r1, m1, _) => (r1, m1)) = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hred1 := sum_mask_eq_of_checkOrbits (fMask 0) (okG19Word []) applySymWord _ f1
      (fun w x hw => hinv_f1 w hw x) hc1
    have hrep1 := orbit_rep_mem_or_zero (fMask 0) (okG19Word []) applySymWord _
      (fun w x hw => by simp only [testBit_fMask, zero_xor10, applyG19Word_inF [] w hw]) hc1
    -- Level 3 fold lemma
    have hfold3 : ∀ (x1 x2 : Fin 1024) (m1 m2 : List (Nat × List Nat)) (o3 : OrbList) (init acc : Z6),
        (∀ p ∈ o3, ∀ (h : p.1 < 1024), p.2.length = 0 ∨ (fMask 0 &&& fMask x2).testBit p.1 = true) →
        (m1.length = 0 ∨ inF x1 = true) →
        (m2.length = 0 ∨ inF (xor10 x1 x2) = true) →
        o3.foldlM (fun acc3 (r3, m3) =>
          if h3 : r3 < 1024 then
            some (Z6.add acc3 (Z6.zsmul ((m1.length * m2.length * m3.length : Nat) : Int) (evalD4L3 isRed x1 x2 ⟨r3, h3⟩)))
          else none) init = some acc →
        acc = init + (m1.length * m2.length) • (o3.map fun p => if h : p.1 < 1024 then p.2.length • f3 x1 x2 ⟨p.1, h⟩ else 0).sum := by
      intro x1 x2 m1 m2 o3 init acc hrep3 hm1 hm2 hf
      induction o3 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r3, m3⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h3
        · simp only [bind, Option.bind_some] at hf
          have hih := ih _ (fun p hp => hrep3 p (List.mem_cons_of_mem _ hp)) hf
          rw [hih, List.map_cons, List.sum_cons, smul_add]
          simp only [h3, ↓reduceDIte]
          change (init + _) + _ = init + _
          rw [add_assoc]
          apply congrArg (init + ·)
          apply congrArg (· + _)
          rw [Z6.zsmul_natCast, mul_smul]
          by_cases hm1z : m1.length = 0
          · simp [hm1z]
          · by_cases hm2z : m2.length = 0
            · simp [hm2z]
            · by_cases hm3z : m3.length = 0
              · simp [hm3z]
              · have h1 : inF x1 = true := hm1.resolve_left hm1z
                have h12 : inF (xor10 x1 x2) = true := hm2.resolve_left hm2z
                have h3m := (hrep3 (r3, m3) (List.mem_cons_self) h3).resolve_left hm3z
                simp only [Nat.testBit_and, Bool.and_eq_true] at h3m
                have h3inF : inF ⟨r3, h3⟩ = true := by
                  have h' : (fMask 0).testBit (⟨r3, h3⟩ : Fin 1024).val = true := h3m.1
                  rwa [testBit_fMask, zero_xor10] at h'
                have hf3eq : f3 x1 x2 ⟨r3, h3⟩ = evalD4L3 isRed x1 x2 ⟨r3, h3⟩ := by
                  dsimp only [f3]; rw [h1, h12, h3inF]; simp [evalD4L3_eq_spec]
                rw [hf3eq]
        · simp at hf
    -- Level 2 fold lemma
    have hfold2 : ∀ (x1 : Fin 1024) (m1 : List (Nat × List Nat)) (t2 : D4Tree2) (init acc : Z6),
        (∀ p ∈ t2.map (fun (r2, m2, _) => (r2, m2)), ∀ (h : p.1 < 1024), p.2.length = 0 ∨ (fMask x1).testBit p.1 = true) →
        (m1.length = 0 ∨ inF x1 = true) →
        t2.foldlM (fun acc2 (r2, m2, o3) =>
          if h2 : r2 < 1024 then
            let x2 : Fin 1024 := ⟨r2, h2⟩
            let m3_mask := fMask 0 &&& fMask x2
            if !checkOrbitPartition m3_mask (okG19Word [x1, x2]) applySymWord o3 then none
            else
              o3.foldlM (fun acc3 (r3, m3) =>
                if h3 : r3 < 1024 then
                  some (Z6.add acc3 (Z6.zsmul ((m1.length * m2.length * m3.length : Nat) : Int) (evalD4L3 isRed x1 x2 ⟨r3, h3⟩)))
                else none) acc2
          else none) init = some acc →
        acc = init + m1.length • ((t2.map fun (r2, m2, _) => (r2, m2)).map fun p => if h : p.1 < 1024 then p.2.length • f2 x1 ⟨p.1, h⟩ else 0).sum := by
      intro x1 m1 t2 init acc hrep2 hm1 hf
      induction t2 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r2, m2, o3⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h2 hc3
        · simp at hf
        · have hc3' : checkOrbitPartition (fMask 0 &&& fMask ⟨r2, h2⟩) (okG19Word [x1, ⟨r2, h2⟩]) applySymWord o3 = true := by
            simpa using hc3
          rw [show (bind : Option Z6 → (Z6 → Option Z6) → Option Z6) = Option.bind from rfl, Option.bind_eq_some_iff] at hf
          obtain ⟨mid, ho3, hf⟩ := hf
          have hrep3 := orbit_rep_mem_or_zero (fMask 0 &&& fMask ⟨r2, h2⟩) (okG19Word [x1, ⟨r2, h2⟩]) applySymWord o3
            (fun w y hw => by
              have hlt56 := okG19Word_lt56 [x1, ⟨r2, h2⟩] w hw
              have hfix2 : applySymWord w ⟨r2, h2⟩ = ⟨r2, h2⟩ := applyG19Word_fixes [x1, ⟨r2, h2⟩] w hw _ (by simp)
              simp only [Nat.testBit_and, testBit_fMask, zero_xor10, applyG19Word_inF [x1, ⟨r2, h2⟩] w hw]
              rw [← hfix2, applySymWord_xor_inF w hlt56, hfix2]) hc3'
          have hm2 : m2.length = 0 ∨ inF (xor10 x1 ⟨r2, h2⟩) = true := by
            have h : m2.length = 0 ∨ (fMask x1).testBit (⟨r2, h2⟩ : Fin 1024).val = true :=
              hrep2 (r2, m2) (by simp) h2
            rw [testBit_fMask] at h; exact h
          have hmid := hfold3 x1 ⟨r2, h2⟩ m1 m2 o3 init mid hrep3 hm1 hm2 ho3
          have hred3 := sum_mask_eq_of_checkOrbits (fMask 0 &&& fMask ⟨r2, h2⟩) (okG19Word [x1, ⟨r2, h2⟩]) applySymWord o3
            (f3 x1 ⟨r2, h2⟩) (fun w y hw => by
              have hfix1 : applySymWord w x1 = x1 := applyG19Word_fixes [x1, ⟨r2, h2⟩] w hw _ (by simp)
              have hfix2 : applySymWord w ⟨r2, h2⟩ = ⟨r2, h2⟩ := applyG19Word_fixes [x1, ⟨r2, h2⟩] w hw _ (by simp)
              simpa [hfix1, hfix2] using hinv_f3 [x1, ⟨r2, h2⟩] w hw x1 ⟨r2, h2⟩ y) hc3'
          have hih := ih mid (fun p hp => hrep2 p (List.mem_cons_of_mem _ hp)) hf
          rw [hih, hmid, ← hred3, List.map_cons, List.map_cons, List.sum_cons, smul_add, mul_smul]
          simp only [h2, ↓reduceDIte, add_assoc]; rfl
        · simp at hf
    -- Level 1 fold lemma
    have hfold1 : ∀ (t1 : D4Tree1) (init acc : Z6),
        (∀ p ∈ t1.map (fun (r1, m1, _) => (r1, m1)), ∀ (h : p.1 < 1024), p.2.length = 0 ∨ (fMask 0).testBit p.1 = true) →
        t1.foldlM (fun acc1 (r1, m1, t2) =>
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
                        some (Z6.add acc3 (Z6.zsmul ((m1.length * m2.length * m3.length : Nat) : Int) (evalD4L3 isRed x1 x2 ⟨r3, h3⟩)))
                      else none) acc2
                else none) acc1
          else none) init = some acc →
        acc = init + ((t1.map fun (r1, m1, _) => (r1, m1)).map fun p => if h : p.1 < 1024 then p.2.length • f1 ⟨p.1, h⟩ else 0).sum := by
      intro t1 init acc hrep hf
      induction t1 generalizing init with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; simp [hf]
      | cons hd tl ih =>
        rcases hd with ⟨r1, m1, t2⟩
        simp only [List.foldlM_cons] at hf
        split_ifs at hf with h1 hc2
        · simp at hf
        · have hc2' : checkOrbitPartition (fMask ⟨r1, h1⟩) (okG19Word [⟨r1, h1⟩]) applySymWord
              (t2.map fun (r2, m2, _) => (r2, m2)) = true := by simpa using hc2
          rw [show (bind : Option Z6 → (Z6 → Option Z6) → Option Z6) = Option.bind from rfl, Option.bind_eq_some_iff] at hf
          obtain ⟨mid, ht2, hf⟩ := hf
          have hrep2 := orbit_rep_mem_or_zero (fMask ⟨r1, h1⟩) (okG19Word [⟨r1, h1⟩]) applySymWord _
            (fun w y hw => by
              have hlt56 := okG19Word_lt56 [⟨r1, h1⟩] w hw
              have hfix1 : applySymWord w ⟨r1, h1⟩ = ⟨r1, h1⟩ := applyG19Word_fixes [⟨r1, h1⟩] w hw _ (by simp)
              simp only [testBit_fMask]; rw [← hfix1, applySymWord_xor_inF w hlt56, hfix1]) hc2'
          have hm1 : m1.length = 0 ∨ inF ⟨r1, h1⟩ = true := by
            have h : m1.length = 0 ∨ (fMask 0).testBit (⟨r1, h1⟩ : Fin 1024).val = true :=
              hrep (r1, m1) (by simp) h1
            rw [testBit_fMask, zero_xor10] at h; exact h
          have hmid := hfold2 ⟨r1, h1⟩ m1 t2 init mid hrep2 hm1 ht2
          have hred2 := sum_mask_eq_of_checkOrbits (fMask ⟨r1, h1⟩) (okG19Word [⟨r1, h1⟩]) applySymWord _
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
  · have hcf : checkOrbitPartition (fMask 0) (okG19Word []) applySymWord
        (tree.map fun (r1, m1, _) => (r1, m1)) = false := Bool.eq_false_iff.mpr hc1
    simp [hcf] at heval

/-- Re-indexing `∑ x : Fin 6 → Fin 1024, F x` by shifting all 6 vertices by `z = x 0`. -/
lemma sum_fin6_shift (F : Fin 1024 → Fin 1024 → Fin 1024 → Fin 1024 → Fin 1024 → Fin 1024 → ℝ) :
    ∑ x : Fin 6 → Fin 1024, F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      ∑ a1 : Fin 1024, ∑ a2 : Fin 1024, ∑ a3 : Fin 1024, ∑ a4 : Fin 1024, ∑ a5 : Fin 1024,
        ∑ z : Fin 1024, F z (xor10 z a1) (xor10 z a2) (xor10 z a3) (xor10 z a4) (xor10 z a5) := by
  let e : (Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024 × Fin 1024) ≃ (Fin 6 → Fin 1024) :=
    { toFun := fun ⟨a1, a2, a3, a4, a5, z⟩ =>
        ![z, xor10 z a1, xor10 z a2, xor10 z a3, xor10 z a4, xor10 z a5]
      invFun := fun x =>
        (xor10 (x 0) (x 1), xor10 (x 0) (x 2), xor10 (x 0) (x 3), xor10 (x 0) (x 4), xor10 (x 0) (x 5), x 0)
      left_inv := fun ⟨a1, a2, a3, a4, a5, z⟩ => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, xor10_cancel_left]
      right_inv := fun x => by
        funext i; fin_cases i <;> simp [xor10_cancel_left] }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Exact `C_4` sign sum over `z : Fin 1024` cancels `z` completely and splits 512/512 across `part10`. -/
private lemma c4_E_sum_z (isRed : Bool) (d : ℝ) (x1 x2 x3 : Fin 1024)
    (h1 : inF x1 = true) (h12 : inF (xor10 x1 x2) = true)
    (h23 : inF (xor10 x2 x3) = true) (h3 : inF x3 = true) :
    ∑ z : Fin 1024,
      Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
      Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z =
    512 * d ^ 4 * ((signInt (betaK3 x2 (xor10 x1 x3)) + signInt (betaK3 (xor10 x1 x3) x2) : Int) : ℝ) := by
  have hp1 : part10 x1 = true := inF_imp_part10 x1 h1
  have hp12 : part10 (xor10 x1 x2) = true := inF_imp_part10 _ h12
  have hp2 : part10 x2 = false := by rw [part10_xor, hp1] at hp12; cases h : part10 x2 <;> simp_all
  have hp3 : part10 x3 = true := inF_imp_part10 x3 h3
  have hx01 : ∀ z, xor10 z (xor10 z x1) = x1 := fun z => xor10_cancel_left z x1
  have hx12 : ∀ z, xor10 (xor10 z x1) (xor10 z x2) = xor10 x1 x2 := fun z => by
    rw [xor10_assoc, xor10_comm x1 (xor10 z x2), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hx23 : ∀ z, xor10 (xor10 z x2) (xor10 z x3) = xor10 x2 x3 := fun z => by
    rw [xor10_assoc, xor10_comm x2 (xor10 z x3), xor10_assoc, xor10_cancel_left, xor10_comm]
  have hx30 : ∀ z, xor10 (xor10 z x3) z = x3 := fun z => by
    rw [xor10_comm (xor10 z x3) z, xor10_cancel_left]
  have hterm : ∀ z : Fin 1024,
      Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
      Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z =
      d ^ 4 * if part10 z = false then (signInt (betaK3 x2 (xor10 x1 x3)) : ℝ)
              else (signInt (betaK3 (xor10 x1 x3) x2) : ℝ) := by
    intro z
    rw [Ecol_eq, Ecol_eq, Ecol_eq, Ecol_eq, hx01, hx12, hx23, hx30, h1, h12, h23, h3]
    simp only [↓reduceIte]
    have hpm4 : ((if isRed then (1 : ℝ) else -1) ^ 4) = 1 := by cases isRed <;> norm_num
    have hmul : ∀ (s1 s2 s3 s4 : Int),
        ((if isRed then (1 : ℝ) else -1) * d * (s1 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s2 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s3 : ℝ)) *
        ((if isRed then (1 : ℝ) else -1) * d * (s4 : ℝ)) =
        d ^ 4 * ((s1 * s2 * s3 * s4 : Int) : ℝ) := by
      intro s1 s2 s3 s4
      have h1' : (if isRed then (1 : ℝ) else -1) ^ 4 = 1 := hpm4
      push_cast
      calc _ = ((if isRed then (1 : ℝ) else -1) ^ 4) * d ^ 4 * ((s1 : ℝ) * s2 * s3 * s4) := by ring
        _ = d ^ 4 * ((s1 : ℝ) * s2 * s3 * s4) := by rw [h1', one_mul]
    rw [hmul]
    congr 1
    cases hpz : part10 z
    · have hpz1 : part10 (xor10 z x1) = true := by rw [part10_xor, hpz, hp1]; rfl
      have hpz2 : part10 (xor10 z x2) = false := by rw [part10_xor, hpz, hp2]; rfl
      have hpz3 : part10 (xor10 z x3) = true := by rw [part10_xor, hpz, hp3]; rfl
      simp only [hpz1, hpz2, hpz3, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rw [← signInt_xor, ← signInt_xor, ← signInt_xor]
      have hbeta : xor (xor (xor (betaK3 z (xor10 z x1)) (betaK3 (xor10 z x2) (xor10 z x1)))
                            (betaK3 (xor10 z x2) (xor10 z x3)))
                       (betaK3 z (xor10 z x3)) = betaK3 x2 (xor10 x1 x3) := by
        rw [← betaK3_xor_left z (xor10 z x2) (xor10 z x1), xor10_cancel_left]
        rw [Bool.xor_assoc (betaK3 x2 (xor10 z x1)), ← betaK3_xor_left (xor10 z x2) z (xor10 z x3)]
        rw [xor10_comm (xor10 z x2) z, xor10_cancel_left]
        rw [← betaK3_xor_right x2 (xor10 z x1) (xor10 z x3), xor10_assoc, xor10_comm x1 (xor10 z x3),
            xor10_assoc, xor10_cancel_left, xor10_comm]
      rw [hbeta]
    · have hpz1 : part10 (xor10 z x1) = false := by rw [part10_xor, hpz, hp1]; rfl
      have hpz2 : part10 (xor10 z x2) = true := by rw [part10_xor, hpz, hp2]; rfl
      have hpz3 : part10 (xor10 z x3) = false := by rw [part10_xor, hpz, hp3]; rfl
      simp only [hpz1, hpz2, hpz3, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      rw [← signInt_xor, ← signInt_xor, ← signInt_xor]
      have hbeta : xor (xor (xor (betaK3 (xor10 z x1) z) (betaK3 (xor10 z x1) (xor10 z x2)))
                            (betaK3 (xor10 z x3) (xor10 z x2)))
                       (betaK3 (xor10 z x3) z) = betaK3 (xor10 x1 x3) x2 := by
        rw [← betaK3_xor_right (xor10 z x1) z (xor10 z x2), xor10_cancel_left]
        rw [Bool.xor_assoc (betaK3 (xor10 z x1) x2), ← betaK3_xor_right (xor10 z x3) (xor10 z x2) z]
        rw [xor10_comm (xor10 z x2) z, xor10_cancel_left]
        rw [← betaK3_xor_left (xor10 z x1) (xor10 z x3) x2, xor10_assoc, xor10_comm x1 (xor10 z x3),
            xor10_assoc, xor10_cancel_left, xor10_comm]
      rw [hbeta]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsplit : (∑ z : Fin 1024,
      if part10 z = false then (signInt (betaK3 x2 (xor10 x1 x3)) : ℝ)
      else (signInt (betaK3 (xor10 x1 x3) x2) : ℝ)) =
      512 * ((signInt (betaK3 x2 (xor10 x1 x3)) + signInt (betaK3 (xor10 x1 x3) x2) : Int) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun z : Fin 1024 => part10 z = false).card = 512 := part10_card_false
    have hc2 : (Finset.univ.filter fun z : Fin 1024 => ¬ part10 z = false).card = 512 := by
      convert part10_card_true using 2; ext z; cases part10 z <;> simp
    rw [hc1, hc2]; push_cast; ring
  rw [hsplit]; ring

theorem c4Sum_Wcol_Ecol (isRed : Bool) (p d : ℝ) :
    c4Sum (Wcol isRed p) (Ecol isRed d) =
      512 * d ^ 4 * Z6.evalPoly (d4HistSpec isRed) (rcol isRed p) := by
  unfold c4Sum c4Term
  rw [sum_fin6_shift (fun v0 v1 v2 v3 v4 v5 =>
    Ecol isRed d v0 v1 * Ecol isRed d v1 v2 * Ecol isRed d v2 v3 * Ecol isRed d v3 v0 *
    Wcol isRed p v0 v2 * Wcol isRed p v1 v3 *
    Wcol isRed p v0 v4 * Wcol isRed p v1 v4 * Wcol isRed p v2 v4 * Wcol isRed p v3 v4 *
    Wcol isRed p v0 v5 * Wcol isRed p v1 v5 * Wcol isRed p v2 v5 * Wcol isRed p v3 v5 * Wcol isRed p v4 v5)]
  unfold d4HistSpec
  rw [Z6.evalPoly_sum]
  simp_rw [Z6.evalPoly_sum, Finset.mul_sum]
  -- Pull `Wcol` (independent of `z`) out of `∑ z`, vanish outside `inF` support
  have hzero_out : ∀ (x1 x2 x3 : Fin 1024),
      ¬ (inF x1 = true ∧ inF (xor10 x1 x2) = true ∧ inF x3 = true ∧ inF (xor10 x2 x3) = true) →
      (∑ y4 : Fin 1024, ∑ y5 : Fin 1024, ∑ z : Fin 1024,
        Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
        Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z *
        Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
        Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
        Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
        Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
        Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
        Wcol isRed p (xor10 z y4) (xor10 z y5)) = 0 := by
    intro x1 x2 x3 hnot
    refine Finset.sum_eq_zero fun y4 _ => Finset.sum_eq_zero fun y5 _ => Finset.sum_eq_zero fun z _ => ?_
    have hE0 : Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
               Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z = 0 := by
      have hx01 : xor10 z (xor10 z x1) = x1 := xor10_cancel_left z x1
      have hx12 : xor10 (xor10 z x1) (xor10 z x2) = xor10 x1 x2 := by
        rw [xor10_assoc, xor10_comm x1 (xor10 z x2), xor10_assoc, xor10_cancel_left, xor10_comm]
      have hx23 : xor10 (xor10 z x2) (xor10 z x3) = xor10 x2 x3 := by
        rw [xor10_assoc, xor10_comm x2 (xor10 z x3), xor10_assoc, xor10_cancel_left, xor10_comm]
      have hx30 : xor10 (xor10 z x3) z = x3 := by rw [xor10_comm (xor10 z x3) z, xor10_cancel_left]
      by_cases h1 : inF x1 = true
      · by_cases h12 : inF (xor10 x1 x2) = true
        · by_cases h3 : inF x3 = true
          · have h23 : inF (xor10 x2 x3) ≠ true := fun h => hnot ⟨h1, h12, h3, h⟩
            rw [Ecol_eq isRed d (xor10 z x2) (xor10 z x3), hx23, if_neg h23]; ring
          · rw [Ecol_eq isRed d (xor10 z x3) z, hx30, if_neg h3]; ring
        · rw [Ecol_eq isRed d (xor10 z x1) (xor10 z x2), hx12, if_neg h12]; ring
      · rw [Ecol_eq isRed d z (xor10 z x1), hx01, if_neg h1]; ring
    rw [show Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
             Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z *
             Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
             Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
             Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
             Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
             Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
             Wcol isRed p (xor10 z y4) (xor10 z y5) =
            (Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
             Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z) *
            (Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
             Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
             Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
             Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
             Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
             Wcol isRed p (xor10 z y4) (xor10 z y5)) by ring, hE0, zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun x1 : Fin 1024 => inF x1 = true) Finset.univ)]
  · refine Finset.sum_congr rfl fun x1 hx1 => ?_
    have h1 : inF x1 = true := (Finset.mem_filter.mp hx1).2
    rw [← Finset.sum_subset (Finset.filter_subset (fun x2 : Fin 1024 => inF (xor10 x1 x2) = true) Finset.univ)]
    · refine Finset.sum_congr rfl fun x2 hx2 => ?_
      have h12 : inF (xor10 x1 x2) = true := (Finset.mem_filter.mp hx2).2
      rw [← Finset.sum_subset (Finset.filter_subset (fun x3 : Fin 1024 => inF x3 && inF (xor10 x2 x3)) Finset.univ)]
      · refine Finset.sum_congr rfl fun x3 hx3 => ?_
        have hx3' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hx3).2
        obtain ⟨h3, h23⟩ := hx3'
        -- Now evaluate the `(y4, y5, z)` sum!
        have hWshift : ∀ z y4 y5,
            Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
            Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
            Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
            Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
            Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
            Wcol isRed p (xor10 z y4) (xor10 z y5) =
            Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
            Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
            Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
            Wcol isRed p y4 y5 := fun z y4 y5 => by
          have h0 : ∀ a, Wcol isRed p z (xor10 z a) = Wcol isRed p 0 a := fun a => by
            simpa [xor10_zero] using Wcol_xor isRed p z 0 a
          simp only [Wcol_xor, h0]
        have hstep1 : (∑ y4 : Fin 1024, ∑ y5 : Fin 1024, ∑ z : Fin 1024,
            Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
            Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z *
            Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
            Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
            Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
            Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
            Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
            Wcol isRed p (xor10 z y4) (xor10 z y5)) =
          512 * d ^ 4 * ((signInt (betaK3 x2 (xor10 x1 x3)) + signInt (betaK3 (xor10 x1 x3) x2) : Int) : ℝ) *
          ∑ y4 : Fin 1024, ∑ y5 : Fin 1024,
            Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
            Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
            Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
            Wcol isRed p y4 y5 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y4 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y5 _ => ?_
          have hpull : ∀ z,
              Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
              Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z *
              Wcol isRed p z (xor10 z x2) * Wcol isRed p (xor10 z x1) (xor10 z x3) *
              Wcol isRed p z (xor10 z y4) * Wcol isRed p (xor10 z x1) (xor10 z y4) *
              Wcol isRed p (xor10 z x2) (xor10 z y4) * Wcol isRed p (xor10 z x3) (xor10 z y4) *
              Wcol isRed p z (xor10 z y5) * Wcol isRed p (xor10 z x1) (xor10 z y5) *
              Wcol isRed p (xor10 z x2) (xor10 z y5) * Wcol isRed p (xor10 z x3) (xor10 z y5) *
              Wcol isRed p (xor10 z y4) (xor10 z y5) =
              (Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) *
               Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z) *
              (Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
               Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
               Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
               Wcol isRed p y4 y5) := fun z => by
            have := hWshift z y4 y5; linear_combination (Ecol isRed d z (xor10 z x1) * Ecol isRed d (xor10 z x1) (xor10 z x2) * Ecol isRed d (xor10 z x2) (xor10 z x3) * Ecol isRed d (xor10 z x3) z) * this
          simp_rw [hpull, ← Finset.sum_mul, c4_E_sum_z isRed d x1 x2 x3 h1 h12 h23 h3]
        rw [hstep1, mul_assoc]
        apply congrArg (512 * d ^ 4 * ·)
        unfold evalD4L3Spec
        have hkd0 : b2n (inF x2) + b2n (inF (xor10 x1 x3)) = 0 := by
          have hp1 := inF_imp_part10 x1 h1
          have hp12 := inF_imp_part10 _ h12
          have hp2 : part10 x2 = false := by rw [part10_xor, hp1] at hp12; cases h : part10 x2 <;> simp_all
          have hp3 := inF_imp_part10 x3 h3
          have hf2 : inF x2 = false := by
            cases h : inF x2
            · rfl
            · have := inF_imp_part10 _ h; rw [hp2] at this; exact absurd this (by decide)
          have hf13 : inF (xor10 x1 x3) = false := by
            cases h : inF (xor10 x1 x3)
            · rfl
            · have := inF_imp_part10 _ h; rw [part10_xor, hp1, hp3] at this; exact absurd this (by decide)
          simp [hf2, hf13, b2n]
        by_cases hok0213 : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = true
        · simp only [hok0213, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [Z6.evalPoly_sum]; simp_rw [Z6.evalPoly_sum]
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
          have hnb_sub : ∀ y4 : Fin 1024,
              ¬ (okEdge isRed 0 y4 && okEdge isRed x1 y4 && okEdge isRed x2 y4 && okEdge isRed x3 y4) = true →
              (∑ y5 : Fin 1024,
                Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
                Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
                Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
                Wcol isRed p y4 y5) = 0 := by
            intro y4 hy4; refine Finset.sum_eq_zero fun y5 _ => ?_
            simp only [Bool.and_eq_true, not_and] at hy4
            by_cases e0 : okEdge isRed 0 y4 = true
            · by_cases e1 : okEdge isRed x1 y4 = true
              · by_cases e2 : okEdge isRed x2 y4 = true
                · have e3 := hy4 ⟨⟨e0, e1⟩, e2⟩
                  rw [Wcol_eq isRed p x3 y4, if_neg e3]; ring
                · rw [Wcol_eq isRed p x2 y4, if_neg e2]; ring
              · rw [Wcol_eq isRed p x1 y4, if_neg e1]; ring
            · rw [Wcol_eq isRed p 0 y4, if_neg e0]; ring
          rw [← Finset.sum_subset (Finset.filter_subset
            (fun y : Fin 1024 => okEdge isRed 0 y && okEdge isRed x1 y && okEdge isRed x2 y && okEdge isRed x3 y) Finset.univ)]
          · refine Finset.sum_congr rfl fun y4 hy4 => ?_
            have hy4' := (Finset.mem_filter.mp hy4).2
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun y : Fin 1024 => okEdge isRed 0 y && okEdge isRed x1 y && okEdge isRed x2 y && okEdge isRed x3 y) Finset.univ)]
            · refine Finset.sum_congr rfl fun y5 hy5 => ?_
              have hy5' := (Finset.mem_filter.mp hy5).2
              simp only [Bool.and_eq_true] at hok0213 hy4' hy5'
              have hW11 : Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
                  Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
                  Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
                  Wcol isRed p y4 y5 =
                  if okEdge isRed y4 y5 = true then
                    (rcol isRed p) ^ (b2n (inF x2) + b2n (inF (xor10 x1 x3)) +
                      degF4Cycle x1 x2 x3 y4 + degF4Cycle x1 x2 x3 y5 + b2n (inF (xor10 y4 y5)))
                  else 0 := by
                have hpow : ∀ b : Bool, (if b = true then rcol isRed p else 1) = (rcol isRed p) ^ b2n b := fun b => by
                  cases b <;> simp [b2n]
                rw [Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq, Wcol_eq]
                simp only [hok0213.1, hok0213.2, hy4'.1.1.1, hy4'.1.1.2, hy4'.1.2, hy4'.2,
                  hy5'.1.1.1, hy5'.1.1.2, hy5'.1.2, hy5'.2, ↓reduceIte, zero_xor10, hpow]
                by_cases h45 : okEdge isRed y4 y5 = true
                · simp only [h45, ↓reduceIte, degF4Cycle, pow_add]; ring
                · simp [h45]
              rw [hW11]
              by_cases h45 : okEdge isRed y4 y5 = true
              · simp only [h45, ↓reduceIte]
                have hlt6 : b2n (inF x2) + b2n (inF (xor10 x1 x3)) +
                    degF4Cycle x1 x2 x3 y4 + degF4Cycle x1 x2 x3 y5 + b2n (inF (xor10 y4 y5)) < 6 := by
                  have h4 := degF4Cycle_le_two_of_cycle x1 x2 x3 y4 h1 h12 h3
                  have h5 := degF4Cycle_le_two_of_cycle x1 x2 x3 y5 h1 h12 h3
                  have h45b : b2n (inF (xor10 y4 y5)) ≤ 1 := by unfold b2n; split_ifs <;> omega
                  omega
                rw [Z6.evalPoly_single _ hlt6]
              · simp [h45, Z6.evalPoly_zero]
            · intro y5 _ hy5; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy5
              simp only [Bool.and_eq_true, not_and] at hy5
              by_cases e0 : okEdge isRed 0 y5 = true
              · by_cases e1 : okEdge isRed x1 y5 = true
                · by_cases e2 : okEdge isRed x2 y5 = true
                  · have e3 := hy5 ⟨⟨e0, e1⟩, e2⟩
                    rw [Wcol_eq isRed p x3 y5, if_neg e3]; ring
                  · rw [Wcol_eq isRed p x2 y5, if_neg e2]; ring
                · rw [Wcol_eq isRed p x1 y5, if_neg e1]; ring
              · rw [Wcol_eq isRed p 0 y5, if_neg e0]; ring
          · intro y4 _ hy4; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy4
            rw [← Finset.mul_sum, hnb_sub y4 hy4, mul_zero]
        · have hokf : (okEdge isRed 0 x2 && okEdge isRed x1 x3) = false := Bool.eq_false_iff.mpr hok0213
          simp only [hokf, Bool.not_false, ↓reduceIte, Z6.evalPoly_zero]
          have hW0 : Wcol isRed p 0 x2 * Wcol isRed p x1 x3 = 0 := by
            simp only [Bool.and_eq_true, not_and] at hok0213
            by_cases e0 : okEdge isRed 0 x2 = true
            · rw [Wcol_eq isRed p x1 x3, if_neg (hok0213 e0), mul_zero]
            · rw [Wcol_eq isRed p 0 x2, if_neg e0, zero_mul]
          have hsum0 : (∑ y4 : Fin 1024, ∑ y5 : Fin 1024,
              Wcol isRed p 0 x2 * Wcol isRed p x1 x3 *
              Wcol isRed p 0 y4 * Wcol isRed p x1 y4 * Wcol isRed p x2 y4 * Wcol isRed p x3 y4 *
              Wcol isRed p 0 y5 * Wcol isRed p x1 y5 * Wcol isRed p x2 y5 * Wcol isRed p x3 y5 *
              Wcol isRed p y4 y5) = 0 :=
            Finset.sum_eq_zero fun y4 _ => Finset.sum_eq_zero fun y5 _ => by rw [hW0]; ring
          rw [hsum0, mul_zero]
      · intro x3 _ hx3; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hx3
        exact hzero_out x1 x2 x3 fun h => hx3 ⟨h.2.2.1, h.2.2.2⟩
    · intro x2 _ hx2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      exact Finset.sum_eq_zero fun x3 _ => hzero_out x1 x2 x3 fun h => hx2 h.2.1
  · intro x1 _ hx1; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun x3 _ => hzero_out x1 x2 x3 fun h => hx1 h.1

/-- Combined exact `C_4` perturbation sum for `(W1024 p, E2048 d)` and its complement! -/
theorem c4Sum_W1024_plus_compl (p d : ℝ) :
    c4Sum (W1024 p) (E2048 d) + c4Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      (18 - 135 * p + 108 * p ^ 2 - 56 * p ^ 3 + 24 * p ^ 4 - 4 * p ^ 5) * (2 : ℝ) ^ 26 * d ^ 4 := by
  have hWt : Wcol true p = W1024 p := by funext x y; rfl
  have hEt : Ecol true d = E2048 d := by funext x y; rfl
  have hWf : Wcol false p = fun x y => 1 - W1024 p x y := by funext x y; rfl
  have hEf : Ecol false d = fun x y => -E2048 d x y := by funext x y; rfl
  have hR : c4Sum (W1024 p) (E2048 d) = 512 * d ^ 4 * Z6.evalPoly (d4HistSpec true) p := by
    rw [← hWt, ← hEt]; exact c4Sum_Wcol_Ecol true p d
  have hB : c4Sum (fun x y => 1 - W1024 p x y) (fun x y => -E2048 d x y) =
      512 * d ^ 4 * Z6.evalPoly (d4HistSpec false) (1 - p) := by
    rw [← hWf, ← hEf]; exact c4Sum_Wcol_Ecol false p d
  have hvR : d4HistSpec true = ⟨-19267584, 0, 0, 0, 0, 0⟩ :=
    d4HistSpec_eq_of_evalD4Tree true certTreeD4 _ evalD4_red
  have hvB : d4HistSpec false = ⟨13369344, 1441792, 5767168, 0, 524288, 524288⟩ :=
    d4HistSpec_eq_of_evalD4Tree false certTreeD4 _ evalD4_blue
  rw [hR, hB, hvR, hvB]
  unfold Z6.evalPoly
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Z6.get]
  norm_num
  ring

end RamseyK6
