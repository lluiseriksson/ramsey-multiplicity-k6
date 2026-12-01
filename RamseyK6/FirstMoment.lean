import RamseyK6.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Finite First-Moment Method for Weighted Step Graphons

For any finite vertex-type space `α` (of cardinality `m ≥ 1`), any symmetric probability matrix
`W : α → α → ℝ` with `0 ≤ W u v ≤ 1`, and any clique size `t : ℕ`, this file proves via a
purely finite product-Bernoulli first-moment argument (zero measure theory) that
`IsRamseyMultUpperBound t (monoPhi t W)`.
-/

namespace RamseyK6

open Finset BigOperators

/-- Ordered pairs `(i, j)` of `Fin k` with `i < j`. -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Unnormalized `k`-clique homomorphism sum `∑_{u : Fin k → α} ∏_{i < j} W (u i) (u j)`. -/
noncomputable def cliqueSum (k : ℕ) {α : Type*} [Fintype α] (W : α → α → ℝ) : ℝ :=
  ∑ u : Fin k → α, ∏ p ∈ orderedPairs k, W (u p.1) (u p.2)

/-- Normalized `k`-clique density `t(K_k, W) = cliqueSum k W / |α|^k`. -/
noncomputable def cliqueDensity (k : ℕ) {α : Type*} [Fintype α] (W : α → α → ℝ) : ℝ :=
  cliqueSum k W / ((Fintype.card α : ℝ) ^ k)

/-- Monochromatic graphon Ramsey multiplicity `Φ_t(W) = t(K_t, W) + t(K_t, 1 - W)`. -/
noncomputable def monoPhi (t : ℕ) {α : Type*} [Fintype α] (W : α → α → ℝ) : ℝ :=
  cliqueDensity t W + cliqueDensity t (fun u v => 1 - W u v)

section FiniteProbSpace

noncomputable def bernoulliWeight {E : Type*} [Fintype E] (p : E → ℝ) (f : E → Bool) : ℝ :=
  ∏ e : E, if f e then p e else (1 - p e)

lemma bernoulliWeight_nonneg {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (f : E → Bool) :
    0 ≤ bernoulliWeight p f := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro e _
  cases f e
  · simp; linarith [(hp e).2]
  · simp; exact (hp e).1

lemma sum_bernoulliWeight {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) :
    ∑ f : E → Bool, bernoulliWeight p f = 1 := by
  have h := (Fintype.prod_sum (fun (e : E) (b : Bool) => if b then p e else (1 - p e))).symm
  calc ∑ f : E → Bool, bernoulliWeight p f
      = ∏ e : E, ∑ b : Bool, (if b then p e else (1 - p e)) := h
    _ = 1 := by
        apply Finset.prod_eq_one
        intro e _
        simp

lemma sum_bernoulliWeight_indicator {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (S : Finset E) (b : Bool) :
    ∑ f : E → Bool, (if ∀ e ∈ S, f e = b then bernoulliWeight p f else 0) =
      ∏ e ∈ S, (if b then p e else (1 - p e)) := by
  let g : E → Bool → ℝ := fun e x =>
    if e ∈ S then (if x = b then (if b then p e else 1 - p e) else 0)
    else (if x then p e else 1 - p e)
  have hind : ∀ f : E → Bool,
      (if ∀ e ∈ S, f e = b then bernoulliWeight p f else 0) = ∏ e : E, g e (f e) := by
    intro f
    by_cases h : ∀ e ∈ S, f e = b
    · rw [if_pos h]
      unfold bernoulliWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S
      · simp [g, he, h e he]
      · simp [g, he]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e₀, he₀S, he₀ne⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e₀)
      simp [g, he₀S, he₀ne]
  simp_rw [hind]
  rw [← Fintype.prod_sum g, ← Finset.prod_mul_prod_compl S]
  have h1 : ∏ e ∈ S, ∑ x : Bool, g e x = ∏ e ∈ S, (if b then p e else (1 - p e)) := by
    apply Finset.prod_congr rfl
    intro e he
    rw [Fintype.sum_bool]
    cases b <;> simp [g, he]
  have h2 : ∏ e ∈ Sᶜ, ∑ x : Bool, g e x = 1 := by
    apply Finset.prod_eq_one
    intro e he
    have hnot : e ∉ S := Finset.mem_compl.mp he
    rw [Fintype.sum_bool]
    simp [g, hnot]
  rw [h1, h2, mul_one]

lemma exists_le_of_weighted_sum_le {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (X : (E → Bool) → ℝ) (B : ℝ)
    (hsum : ∑ f : E → Bool, bernoulliWeight p f * X f ≤ B) :
    ∃ f : E → Bool, X f ≤ B := by
  by_contra h
  push Not at h
  have hgt : B < ∑ f : E → Bool, bernoulliWeight p f * X f := by
    have h1 : ∑ f : E → Bool, bernoulliWeight p f * B = B := by
      rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]
    rw [← h1]
    apply Finset.sum_lt_sum
    · intro f _
      exact mul_le_mul_of_nonneg_left (le_of_lt (h f)) (bernoulliWeight_nonneg p hp f)
    · by_contra hno
      push Not at hno
      have hzero : ∑ f : E → Bool, bernoulliWeight p f = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        have hle := hno f (Finset.mem_univ f)
        have hnn := bernoulliWeight_nonneg p hp f
        have hlt := h f
        by_contra hne
        have hpos : 0 < bernoulliWeight p f := lt_of_le_of_ne hnn (Ne.symm hne)
        linarith [mul_lt_mul_of_pos_left hlt hpos]
      linarith [sum_bernoulliWeight p]
  linarith

end FiniteProbSpace

section GraphConstruction

abbrev EdgeIdx (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

def graphOfBool {N : ℕ} (f : EdgeIdx N → Bool) : SimpleGraph (Fin N) where
  Adj u v :=
    if hlt : u < v then f ⟨(u, v), hlt⟩ = true
    else if hgt : v < u then f ⟨(v, u), hgt⟩ = true
    else False
  symm := ⟨by
    intro u v h
    by_cases hlt : u < v
    · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
      simpa [hlt, hnot] using h
    · by_cases hgt : v < u
      · simpa [hlt, hgt] using h
      · simp [hlt, hgt] at h⟩
  loopless := ⟨by intro u; simp⟩

instance decRel_graphOfBool {N : ℕ} (f : EdgeIdx N → Bool) :
    DecidableRel (graphOfBool f).Adj := by
  intro u v; unfold graphOfBool; dsimp only; infer_instance

def subsetEdges {N : ℕ} (S : Finset (Fin N)) : Finset (EdgeIdx N) :=
  Finset.univ.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S

lemma isClique_graphOfBool_iff {N : ℕ} (f : EdgeIdx N → Bool) (S : Finset (Fin N)) :
    (graphOfBool f).IsClique (S : Set (Fin N)) ↔ ∀ e ∈ subsetEdges S, f e = true := by
  constructor
  · intro h e he
    simp only [subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hadj := h (Finset.mem_coe.mpr he.1) (Finset.mem_coe.mpr he.2) hne
    simpa [graphOfBool, e.2] using hadj
  · intro h u hu v hv hne
    have huS : u ∈ S := Finset.mem_coe.mp hu
    have hvS : v ∈ S := Finset.mem_coe.mp hv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : (⟨(u, v), hlt⟩ : EdgeIdx N) ∈ subsetEdges S := by simp [subsetEdges, huS, hvS]
      simpa [graphOfBool, hlt] using h _ he
    · have he : (⟨(v, u), hgt⟩ : EdgeIdx N) ∈ subsetEdges S := by simp [subsetEdges, huS, hvS]
      have hnot : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simpa [graphOfBool, hnot, hgt] using h _ he

lemma isClique_compl_graphOfBool_iff {N : ℕ} (f : EdgeIdx N → Bool) (S : Finset (Fin N)) :
    (graphOfBool f)ᶜ.IsClique (S : Set (Fin N)) ↔ ∀ e ∈ subsetEdges S, f e = false := by
  constructor
  · intro h e he
    simp only [subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hadj := h (Finset.mem_coe.mpr he.1) (Finset.mem_coe.mpr he.2) hne
    simp only [SimpleGraph.compl_adj, graphOfBool, e.2, dite_true] at hadj
    cases hfe : f e
    · rfl
    · exact False.elim (hadj.2 hfe)
  · intro h u hu v hv hne
    have huS : u ∈ S := Finset.mem_coe.mp hu
    have hvS : v ∈ S := Finset.mem_coe.mp hv
    rw [SimpleGraph.compl_adj]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : (⟨(u, v), hlt⟩ : EdgeIdx N) ∈ subsetEdges S := by simp [subsetEdges, huS, hvS]
      have hfe := h _ he
      simp [graphOfBool, hlt, hfe]
    · have he : (⟨(v, u), hgt⟩ : EdgeIdx N) ∈ subsetEdges S := by simp [subsetEdges, huS, hvS]
      have hfe := h _ he
      have hnot : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simp [graphOfBool, hnot, hgt, hfe]

lemma prod_subsetEdges_eq_prod_orderedPairs {N k : ℕ} (P : Fin N → Fin N → ℝ)
    (hPsym : ∀ x y, P x y = P y x) (S : Finset (Fin N)) (g : Fin k → Fin N)
    (hginj : Function.Injective g) (hgimg : Finset.univ.image g = S) :
    ∏ e ∈ subsetEdges S, P e.1.1 e.1.2 = ∏ p ∈ orderedPairs k, P (g p.1) (g p.2) := by
  symm
  refine Finset.prod_bij
    (fun (p : Fin k × Fin k) (hp : p ∈ orderedPairs k) =>
      have hne : g p.1 ≠ g p.2 := fun heq =>
        ne_of_lt (Finset.mem_filter.mp hp).2 (hginj heq)
      if hlt : g p.1 < g p.2 then ⟨(g p.1, g p.2), hlt⟩
      else ⟨(g p.2, g p.1), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : g p.1 ∈ S := by rw [← hgimg]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    have h2 : g p.2 ∈ S := by rw [← hgimg]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hpair : (if g p₁.1 < g p₁.2 then (g p₁.1, g p₁.2) else (g p₁.2, g p₁.1)) =
                 (if g p₂.1 < g p₂.2 then (g p₂.1, g p₂.2) else (g p₂.2, g p₂.1)) := by
      have := congrArg Subtype.val heq
      split_ifs at this ⊢ <;> exact this
    split_ifs at hpair with h1 h2 h2
    · exact Prod.ext (hginj (Prod.mk.inj hpair).1) (hginj (Prod.mk.inj hpair).2)
    · have e1 := hginj (Prod.mk.inj hpair).1; have e2 := hginj (Prod.mk.inj hpair).2; omega
    · have e1 := hginj (Prod.mk.inj hpair).1; have e2 := hginj (Prod.mk.inj hpair).2; omega
    · exact Prod.ext (hginj (Prod.mk.inj hpair).2) (hginj (Prod.mk.inj hpair).1)
  · intro e he
    simp only [subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [← hgimg] at he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he.1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he.2
    have hne : i ≠ j := by intro hij; subst hij; rw [hi] at hj; exact ne_of_lt e.2 hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(i, j), by simp [orderedPairs, hlt], ?_⟩
      have hltg : g i < g j := by rw [hi, hj]; exact e.2
      apply Subtype.ext; rw [dif_pos hltg]; exact Prod.ext hi hj
    · refine ⟨(j, i), by simp [orderedPairs, hgt], ?_⟩
      have hnot : ¬ g j < g i := by rw [hi, hj]; exact not_lt.mpr (le_of_lt e.2)
      apply Subtype.ext; rw [dif_neg hnot]; exact Prod.ext hi hj
  · intro p hp
    split_ifs
    · rfl
    · exact hPsym (g p.1) (g p.2)

lemma card_inj_with_image {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    (Finset.univ.filter fun g : Fin k → Fin N =>
      Function.Injective g ∧ Finset.univ.image g = S).card = Nat.factorial k := by
  have heq : (Finset.univ.filter fun g : Fin k → Fin N =>
      Function.Injective g ∧ Finset.univ.image g = S).card =
      Fintype.card (Fin k ≃ { x : Fin N // x ∈ S }) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun g hg =>
        let hmem := (Finset.mem_filter.mp hg).2
        have hmaps : ∀ i, g i ∈ S := fun i => by
          rw [← hmem.2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
        Equiv.ofBijective (fun i => ⟨g i, hmaps i⟩)
          ⟨fun a b hab => hmem.1 (congrArg Subtype.val hab),
           fun ⟨y, hy⟩ => by
             rw [← hmem.2] at hy
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
             exact ⟨i, Subtype.ext hi⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun g₁ _ g₂ _ heq => by funext i; exact congrArg Subtype.val (Equiv.congr_fun heq i))
      (fun e _ => by
        refine ⟨fun i => (e i).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
        · ext i; rfl)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hS])), Fintype.card_fin]

lemma expected_cliqueCount {N t : ℕ} (P : Fin N → Fin N → ℝ) :
    ∑ f : EdgeIdx N → Bool,
      bernoulliWeight (fun e => P e.1.1 e.1.2) f * (cliqueCount t (graphOfBool f) : ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = t),
        ∏ e ∈ subsetEdges S, P e.1.1 e.1.2 := by
  let p : EdgeIdx N → ℝ := fun e => P e.1.1 e.1.2
  have hcount : ∀ f : EdgeIdx N → Bool,
      (cliqueCount t (graphOfBool f) : ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = t),
        if ∀ e ∈ subsetEdges S, f e = true then (1 : ℝ) else 0 := by
    intro f; unfold cliqueCount; rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases hcard : S.card = t
    · simp only [hcard, true_and, if_true, isClique_graphOfBool_iff]
    · simp [hcard]
  simp_rw [hcount, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  have hterm : ∑ f : EdgeIdx N → Bool,
      bernoulliWeight p f * (if ∀ e ∈ subsetEdges S, f e = true then (1 : ℝ) else 0) =
      ∑ f : EdgeIdx N → Bool,
        if ∀ e ∈ subsetEdges S, f e = true then bernoulliWeight p f else 0 := by
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  rw [hterm, sum_bernoulliWeight_indicator p (subsetEdges S) true]; simp [p]

lemma expected_cliqueCount_compl {N t : ℕ} (P : Fin N → Fin N → ℝ) :
    ∑ f : EdgeIdx N → Bool,
      bernoulliWeight (fun e => P e.1.1 e.1.2) f * (cliqueCount t (graphOfBool f)ᶜ : ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = t),
        ∏ e ∈ subsetEdges S, (1 - P e.1.1 e.1.2) := by
  let p : EdgeIdx N → ℝ := fun e => P e.1.1 e.1.2
  have hcount : ∀ f : EdgeIdx N → Bool,
      (cliqueCount t (graphOfBool f)ᶜ : ℝ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = t),
        if ∀ e ∈ subsetEdges S, f e = false then (1 : ℝ) else 0 := by
    intro f; unfold cliqueCount; rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases hcard : S.card = t
    · simp only [hcard, true_and, if_true, isClique_compl_graphOfBool_iff]
    · simp [hcard]
  simp_rw [hcount, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  have hterm : ∑ f : EdgeIdx N → Bool,
      bernoulliWeight p f * (if ∀ e ∈ subsetEdges S, f e = false then (1 : ℝ) else 0) =
      ∑ f : EdgeIdx N → Bool,
        if ∀ e ∈ subsetEdges S, f e = false then bernoulliWeight p f else 0 := by
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  rw [hterm, sum_bernoulliWeight_indicator p (subsetEdges S) false]; simp [p]

lemma sum_subset_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 0 < Fintype.card α) (k N : ℕ) (W : α → α → ℝ)
    (hWnn : ∀ u v, 0 ≤ W u v) (hWsym : ∀ u v, W u v = W v u) :
    let n := Fintype.card α
    let π : Fin N → α := fun i => (Fintype.equivFin α).symm ⟨i.1 % n, Nat.mod_lt i.1 hcard⟩
    (Nat.factorial k : ℝ) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = k),
        ∏ e ∈ subsetEdges S, W (π e.1.1) (π e.1.2) ≤
      (((N + n - 1) / n : ℕ) : ℝ) ^ k * cliqueSum k W := by
  intro n π
  let P : Fin N → Fin N → ℝ := fun x y => W (π x) (π y)
  have hPsym : ∀ x y, P x y = P y x := fun x y => hWsym (π x) (π y)
  let F : (Fin k → α) → ℝ := fun u => ∏ p ∈ orderedPairs k, W (u p.1) (u p.2)
  have hFnn : ∀ u, 0 ≤ F u := fun u => Finset.prod_nonneg fun p _ => hWnn _ _
  have hsub :
      (Nat.factorial k : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = k),
          ∏ e ∈ subsetEdges S, P e.1.1 e.1.2 ≤
      ∑ g : Fin k → Fin N, F (π ∘ g) := by
    rw [Finset.mul_sum]
    have hstep :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = k),
          (Nat.factorial k : ℝ) * (∏ e ∈ subsetEdges S, P e.1.1 e.1.2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = k),
          ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin N =>
            Function.Injective g ∧ Finset.univ.image g = S), F (π ∘ g) := by
      apply Finset.sum_congr rfl; intro S hS
      have hcardS : S.card = k := (Finset.mem_filter.mp hS).2
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin k → Fin N =>
          Function.Injective g ∧ Finset.univ.image g = S),
          F (π ∘ g) = ∏ e ∈ subsetEdges S, P e.1.1 e.1.2 := by
        intro g hg
        have ⟨hinj, himg⟩ := (Finset.mem_filter.mp hg).2
        have h1 := prod_subsetEdges_eq_prod_orderedPairs P hPsym S g hinj himg
        simp only [F, Function.comp_apply, P, ← h1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          card_inj_with_image S hcardS]
    rw [hstep, ← Finset.sum_biUnion]
    · apply Finset.sum_le_univ_sum_of_nonneg; intro g; exact hFnn (π ∘ g)
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      exact hne ((Finset.mem_filter.mp hg₁).2.2.symm.trans (Finset.mem_filter.mp hg₂).2.2)
  have hfiber : ∀ a : α,
      (Finset.univ.filter fun i : Fin N => π i = a).card ≤ (N + n - 1) / n := by
    intro a
    let eα : Fin n ≃ α := (Fintype.equivFin α).symm
    let r := (eα.symm a).1
    have hsub_card : (Finset.univ.filter fun i : Fin N => π i = a).card ≤
        (Finset.range ((N + n - 1) / n)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N => i.1 / n) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range]
        have hdm : n * (i.1 / n) + i.1 % n = i.1 := Nat.div_add_mod i.1 n
        have hltN : (i.1 / n) * n < N := by
          have hiN : i.1 < N := i.2; have hcomm : (i.1 / n) * n = n * (i.1 / n) := Nat.mul_comm _ _; omega
        exact (Nat.lt_div_iff_mul_lt hcard).mpr (by change (i.1 / n) * n < N + n - 1 - (n - 1); omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hm₁ : i₁.1 % n = r := by simpa [π, eα, r] using congrArg (fun x => (eα.symm x).1) hi₁
        have hm₂ : i₂.1 % n = r := by simpa [π, eα, r] using congrArg (fun x => (eα.symm x).1) hi₂
        apply Fin.ext
        have d1 : n * (i₁.1 / n) + i₁.1 % n = i₁.1 := Nat.div_add_mod i₁.1 n
        have d2 : n * (i₂.1 / n) + i₂.1 % n = i₂.1 := Nat.div_add_mod i₂.1 n
        have hdiv : i₁.1 / n = i₂.1 / n := heq
        rw [hdiv, hm₁] at d1; rw [hm₂] at d2; omega
    simpa using hsub_card
  have hgroup :
      ∑ g : Fin k → Fin N, F (π ∘ g) ≤
        (((N + n - 1) / n : ℕ) : ℝ) ^ k * cliqueSum k W := by
    have hby : ∑ g : Fin k → Fin N, F (π ∘ g) =
        ∑ u : Fin k → α,
          ((Finset.univ.filter fun g : Fin k → Fin N => π ∘ g = u).card : ℝ) * F u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin k → Fin N => π ∘ g)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro u _
      have hc : ∀ g ∈ Finset.univ.filter (fun g : Fin k → Fin N => π ∘ g = u),
          F (π ∘ g) = F u := by intro g hg; rw [(Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [hby, cliqueSum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    apply mul_le_mul_of_nonneg_right _ (hFnn u)
    have hprod_card : (Finset.univ.filter fun g : Fin k → Fin N => π ∘ g = u).card =
        ∏ j : Fin k, (Finset.univ.filter fun i : Fin N => π i = u j).card := by
      have heq_set : (Finset.univ.filter fun g : Fin k → Fin N => π ∘ g = u) =
          Fintype.piFinset (fun j : Fin k => Finset.univ.filter fun i : Fin N => π i = u j) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          funext_iff, Function.comp_apply]
      rw [heq_set, Fintype.card_piFinset]
    rw [hprod_card]; norm_cast
    calc ∏ j : Fin k, (Finset.univ.filter fun i : Fin N => π i = u j).card
        ≤ ∏ _j : Fin k, ((N + n - 1) / n) := Finset.prod_le_prod' fun j _ => hfiber (u j)
      _ = ((N + n - 1) / n) ^ k := by simp
  exact hsub.trans hgroup

lemma density_ratio_le {α : Type*} [Fintype α] (hcard : 0 < Fintype.card α)
    (k N : ℕ) (hNgt : k < N) (W : α → α → ℝ) (hWnn : ∀ u v, 0 ≤ W u v) (x : ℝ)
    (hx : (Nat.factorial k : ℝ) * x ≤
      (((N + Fintype.card α - 1) / Fintype.card α : ℕ) : ℝ) ^ k * cliqueSum k W) :
    x / (Nat.choose N k : ℝ) ≤
      (((N : ℝ) + Fintype.card α) / ((N : ℝ) - k)) ^ k * cliqueDensity k W := by
  let n := Fintype.card α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hcard
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hNgt)
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hdesc_eq : (Nat.factorial k : ℝ) * (Nat.choose N k : ℝ) = (Nat.descFactorial N k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N k).symm
  have hdesc_ge : ((N : ℝ) - k) ^ k ≤ (Nat.descFactorial N k : ℝ) := by
    have hnat : (N - k) ^ k ≤ Nat.descFactorial N k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc (N - k) ^ k = ∏ _i ∈ Finset.range k, (N - k) := by simp
        _ ≤ ∏ i ∈ Finset.range k, (N - i) :=
          Finset.prod_le_prod' fun i hi => Nat.sub_le_sub_left (le_of_lt (Finset.mem_range.mp hi)) N
    have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hNgt)
    rw [← hcast]; exact_mod_cast hnat
  have hNmk_pos : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hNgt
    linarith
  have hceil_le : (((N + n - 1) / n : ℕ) : ℝ) ≤ ((N : ℝ) + n) / (n : ℝ) := by
    have h1 : ((N + n - 1) / n) * n ≤ N + n := by
      calc ((N + n - 1) / n) * n ≤ N + n - 1 := Nat.div_mul_le_self _ _
        _ ≤ N + n := Nat.sub_le _ _
    rw [le_div_iff₀ hn_pos]; exact_mod_cast h1
  have hSnn : 0 ≤ cliqueSum k W := by
    unfold cliqueSum; apply Finset.sum_nonneg; intro u _
    exact Finset.prod_nonneg fun p _ => hWnn _ _
  have hDnn : 0 ≤ cliqueDensity k W := by unfold cliqueDensity; positivity
  rw [div_le_iff₀ hchoose_pos, ← mul_le_mul_iff_right₀ hfac_pos]
  have hL : (Nat.factorial k : ℝ) * x ≤ (((N : ℝ) + n) / (n : ℝ)) ^ k * cliqueSum k W :=
    hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hceil_le k) hSnn)
  have hR : (((N : ℝ) + n) / (n : ℝ)) ^ k * cliqueSum k W ≤
      (((N : ℝ) + n) / ((N : ℝ) - k)) ^ k * cliqueDensity k W *
        ((Nat.choose N k : ℝ) * (Nat.factorial k : ℝ)) := by
    rw [mul_comm (Nat.choose N k : ℝ), hdesc_eq]; unfold cliqueDensity
    have hsimp : (((N : ℝ) + n) / (n : ℝ)) ^ k * cliqueSum k W =
        (((N : ℝ) + n) / ((N : ℝ) - k)) ^ k * (cliqueSum k W / (n : ℝ) ^ k) *
          ((N : ℝ) - k) ^ k := by
      have hntne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
      have hmtne : ((N : ℝ) - k) ^ k ≠ 0 := pow_ne_zero k hNmk_pos.ne'
      rw [div_pow, div_pow]; field_simp [hntne, hmtne]
    rw [hsimp]
    exact mul_le_mul_of_nonneg_left hdesc_ge (mul_nonneg (by positivity) hDnn)
  have hfinal := hL.trans hR
  linarith

theorem exists_graph_mono_le {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 0 < Fintype.card α) (t N : ℕ) (hNt : t < N)
    (W : α → α → ℝ) (hW01 : ∀ u v, 0 ≤ W u v ∧ W u v ≤ 1) (hWsym : ∀ u v, W u v = W v u) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      monoDensity t G ≤
        (((N : ℝ) + Fintype.card α) / ((N : ℝ) - t)) ^ t * monoPhi t W := by
  let n := Fintype.card α
  let π : Fin N → α := fun i => (Fintype.equivFin α).symm ⟨i.1 % n, Nat.mod_lt i.1 hcard⟩
  let P : Fin N → Fin N → ℝ := fun x y => W (π x) (π y)
  have hP01 : ∀ x y, 0 ≤ P x y ∧ P x y ≤ 1 := fun x y => hW01 (π x) (π y)
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v => (hW01 u v).1
  have hBnn : ∀ u v, 0 ≤ 1 - W u v := fun u v => by linarith [(hW01 u v).2]
  have hBsym : ∀ u v, 1 - W u v = 1 - W v u := fun u v => by rw [hWsym]
  have hE1 := expected_cliqueCount (t := t) P
  have hE2 := expected_cliqueCount_compl (t := t) P
  have hB1 := sum_subset_prod_le hcard t N W hWnn hWsym
  have hB2 := sum_subset_prod_le hcard t N (fun u v => 1 - W u v) hBnn hBsym
  have hD1 := density_ratio_le hcard t N hNt W hWnn
    (∑ f : EdgeIdx N → Bool, bernoulliWeight (fun e => P e.1.1 e.1.2) f *
      (cliqueCount t (graphOfBool f) : ℝ))
    (by rw [hE1]; exact hB1)
  have hD2 := density_ratio_le hcard t N hNt (fun u v => 1 - W u v) hBnn
    (∑ f : EdgeIdx N → Bool, bernoulliWeight (fun e => P e.1.1 e.1.2) f *
      (cliqueCount t (graphOfBool f)ᶜ : ℝ))
    (by rw [hE2]; exact hB2)
  have hsum : ∑ f : EdgeIdx N → Bool,
      bernoulliWeight (fun e => P e.1.1 e.1.2) f * monoDensity t (graphOfBool f) ≤
      (((N : ℝ) + n) / ((N : ℝ) - t)) ^ t * monoPhi t W := by
    have hsplit : ∑ f : EdgeIdx N → Bool,
        bernoulliWeight (fun e => P e.1.1 e.1.2) f * monoDensity t (graphOfBool f) =
        (∑ f : EdgeIdx N → Bool, bernoulliWeight (fun e => P e.1.1 e.1.2) f *
          (cliqueCount t (graphOfBool f) : ℝ)) / (Nat.choose N t : ℝ) +
        (∑ f : EdgeIdx N → Bool, bernoulliWeight (fun e => P e.1.1 e.1.2) f *
          (cliqueCount t (graphOfBool f)ᶜ : ℝ)) / (Nat.choose N t : ℝ) := by
      unfold monoDensity
      simp_rw [add_div, mul_add, Finset.sum_add_distrib, Finset.sum_div]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro f _ <;> ring
    rw [hsplit, monoPhi, mul_add]
    exact add_le_add hD1 hD2
  obtain ⟨f, hf⟩ := exists_le_of_weighted_sum_le
    (fun e : EdgeIdx N => P e.1.1 e.1.2)
    (fun e => hP01 e.1.1 e.1.2)
    (fun f => monoDensity t (graphOfBool f))
    _ hsum
  exact ⟨graphOfBool f, decRel_graphOfBool f, hf⟩

lemma tendsto_factor_mul (n k : ℕ) (c : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) + n) / ((N : ℝ) - k)) ^ k * c)
      Filter.atTop (nhds c) := by
  have hlim : Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) + n) / ((N : ℝ) - k)) ^ k * c)
      Filter.atTop (nhds (1 ^ k * c)) := by
    apply Filter.Tendsto.mul_const
    apply Filter.Tendsto.pow
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (n : ℝ) * ((1 : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hden : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - (k : ℝ) * ((1 : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNk : (N : ℝ) - k ≠ 0 := by
      have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (show k < N by omega)
      linarith
    dsimp only [Pi.div_apply]
    field_simp [hNpos.ne', hNk]
  simpa using hlim

/-- Asymptotic Ramsey multiplicity upper bound from any finite symmetric graphon `W`. -/
theorem graphon_isRamseyMultUpperBound {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 0 < Fintype.card α) (t : ℕ) (W : α → α → ℝ)
    (hW01 : ∀ u v, 0 ≤ W u v ∧ W u v ≤ 1) (hWsym : ∀ u v, W u v = W v u) :
    IsRamseyMultUpperBound t (monoPhi t W) := by
  let n := Fintype.card α
  intro ε hε
  have hlim := tendsto_factor_mul n t (monoPhi t W)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₁, hN₁⟩ := hlim ε hε
  refine ⟨max N₁ (t + 1), fun N hN => ?_⟩
  have hNge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNt : t < N := lt_of_lt_of_le (Nat.lt_succ_self t) (le_trans (le_max_right _ _) hN)
  obtain ⟨G, decG, hG⟩ := exists_graph_mono_le hcard t N hNt W hW01 hWsym
  have hdist := hN₁ N hNge1
  rw [Real.dist_eq, abs_lt] at hdist
  exact ⟨G, decG, by linarith⟩

end GraphConstruction

end RamseyK6
