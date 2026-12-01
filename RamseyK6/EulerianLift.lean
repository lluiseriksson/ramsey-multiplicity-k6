import RamseyK6.FirstMoment
import Mathlib.Tactic

/-!
# Exact Bipartite Eulerian Lift Identity for K_6

Let `α` be a finite type equipped with a bipartition `part : α → Bool`, a symmetric base graphon
`W : α → α → ℝ`, and a symmetric perturbation `E : α → α → ℝ` supported strictly across parts
(`part x = part y → E x y = 0`). Consider the doubled step graphon on `Bool × α`:

  `liftedGraphon W E (a, x) (b, y) := W x y + (if a = b then 1 else -1) * E x y`.

Because every vertex of a surviving perturbation subgraph must have even degree (averaging over
`a : Fin 6 → Bool`) and `E` is bipartite, the only non-empty bipartite Eulerian subgraphs of `K_6`
are `C_4` (45 labeled copies), `C_6` (60 labeled copies), and `K_{2,4}` (15 labeled copies).
This file proves the exact algebraic identity:

  `cliqueSum 6 (liftedGraphon W E) = 64 * (cliqueSum 6 W + 45 * c4Sum W E + 60 * c6Sum W E + 15 * k24Sum W E)`.
-/

namespace RamseyK6

open Finset BigOperators

/-- Sign factor `+1` if `a = b`, `-1` if `a ≠ b`. -/
def boolSign (a b : Bool) : ℝ := if a = b then 1 else -1

/-- Doubled step graphon on `Bool × α` with balanced sign perturbation `E`. -/
def liftedGraphon {α : Type*} (W E : α → α → ℝ) (u v : Bool × α) : ℝ :=
  W u.2 v.2 + boolSign u.1 v.1 * E u.2 v.2

lemma liftedGraphon_symm {α : Type*} {W E : α → α → ℝ}
    (hW : ∀ x y, W x y = W y x) (hE : ∀ x y, E x y = E y x) (u v : Bool × α) :
    liftedGraphon W E u v = liftedGraphon W E v u := by
  unfold liftedGraphon boolSign
  cases u.1 <;> cases v.1 <;> simp [hW u.2 v.2, hE u.2 v.2]

lemma liftedGraphon_compl {α : Type*} (W E : α → α → ℝ) (u v : Bool × α) :
    1 - liftedGraphon W E u v = liftedGraphon (fun x y => 1 - W x y) (fun x y => -E x y) u v := by
  unfold liftedGraphon
  ring

/-- Canonical labeled `C_4` contribution (cycle `0-1-2-3-0` in `E`, remaining 11 edges in `W`). -/
def c4Term {α : Type*} (W E : α → α → ℝ) (x : Fin 6 → α) : ℝ :=
  E (x 0) (x 1) * E (x 1) (x 2) * E (x 2) (x 3) * E (x 3) (x 0) *
  W (x 0) (x 2) * W (x 1) (x 3) *
  W (x 0) (x 4) * W (x 1) (x 4) * W (x 2) (x 4) * W (x 3) (x 4) *
  W (x 0) (x 5) * W (x 1) (x 5) * W (x 2) (x 5) * W (x 3) (x 5) * W (x 4) (x 5)

/-- Canonical labeled `C_6` contribution (cycle `0-1-2-3-4-5-0` in `E`, remaining 9 edges in `W`). -/
def c6Term {α : Type*} (W E : α → α → ℝ) (x : Fin 6 → α) : ℝ :=
  E (x 0) (x 1) * E (x 1) (x 2) * E (x 2) (x 3) * E (x 3) (x 4) * E (x 4) (x 5) * E (x 5) (x 0) *
  W (x 0) (x 2) * W (x 0) (x 3) * W (x 0) (x 4) *
  W (x 1) (x 3) * W (x 1) (x 4) * W (x 1) (x 5) *
  W (x 2) (x 4) * W (x 2) (x 5) * W (x 3) (x 5)

/-- Canonical labeled `K_{2,4}` contribution (`{0,1} × {2,3,4,5}` in `E`, remaining 7 edges in `W`). -/
def k24Term {α : Type*} (W E : α → α → ℝ) (x : Fin 6 → α) : ℝ :=
  E (x 0) (x 2) * E (x 0) (x 3) * E (x 0) (x 4) * E (x 0) (x 5) *
  E (x 1) (x 2) * E (x 1) (x 3) * E (x 1) (x 4) * E (x 1) (x 5) *
  W (x 0) (x 1) *
  W (x 2) (x 3) * W (x 2) (x 4) * W (x 2) (x 5) *
  W (x 3) (x 4) * W (x 3) (x 5) * W (x 4) (x 5)

noncomputable def c4Sum {α : Type*} [Fintype α] (W E : α → α → ℝ) : ℝ := ∑ x : Fin 6 → α, c4Term W E x
noncomputable def c6Sum {α : Type*} [Fintype α] (W E : α → α → ℝ) : ℝ := ∑ x : Fin 6 → α, c6Term W E x
noncomputable def k24Sum {α : Type*} [Fintype α] (W E : α → α → ℝ) : ℝ := ∑ x : Fin 6 → α, k24Term W E x

/-- Explicit 15-edge product over `orderedPairs 6`. -/
lemma prod_orderedPairs_six {α : Type*} (f : α → α → ℝ) (x : Fin 6 → α) :
    ∏ p ∈ orderedPairs 6, f (x p.1) (x p.2) =
      f (x 0) (x 1) * f (x 0) (x 2) * f (x 0) (x 3) * f (x 0) (x 4) * f (x 0) (x 5) *
      f (x 1) (x 2) * f (x 1) (x 3) * f (x 1) (x 4) * f (x 1) (x 5) *
      f (x 2) (x 3) * f (x 2) (x 4) * f (x 2) (x 5) *
      f (x 3) (x 4) * f (x 3) (x 5) * f (x 4) (x 5) := by
  have hlist : orderedPairs 6 =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 3), (2, 4), (2, 5),
       (3, 4), (3, 5), (4, 5)} := by decide
  rw [hlist]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  ring

/-- Rewriting `∑ a : Fin 6 → Bool` as 6 nested Boolean sums. -/
lemma sum_fin6_bool (F : (Fin 6 → Bool) → ℝ) :
    ∑ a : Fin 6 → Bool, F a =
      ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
        F ![a0, a1, a2, a3, a4, a5] := by
  let e : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ (Fin 6 → Bool) :=
    { toFun := fun ⟨a0, a1, a2, a3, a4, a5⟩ => ![a0, a1, a2, a3, a4, a5]
      invFun := fun a => (a 0, a 1, a 2, a 3, a 4, a 5)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Helper: `∑ a : Bool, (w + boolSign b a * e) = 2 * w`. -/
lemma sum_bool_lin (b : Bool) (w e : ℝ) :
    ∑ a : Bool, (w + boolSign b a * e) = 2 * w := by
  cases b <;> simp [boolSign] <;> ring

/-- Helper: `∑ a : Bool, (w0 + boolSign b0 a * e0) * (w1 + boolSign b1 a * e1)`. -/
lemma sum_bool_quad (b0 b1 : Bool) (w0 e0 w1 e1 : ℝ) :
    ∑ a : Bool, (w0 + boolSign b0 a * e0) * (w1 + boolSign b1 a * e1) =
      2 * (w0 * w1 + boolSign b0 b1 * (e0 * e1)) := by
  cases b0 <;> cases b1 <;> simp [boolSign] <;> ring

/-- Helper: `∑ a : Bool, ∏_{i=0..2} (w_i + boolSign b_i a * e_i)`. -/
lemma sum_bool_cubic (b0 b1 b2 : Bool) (w0 e0 w1 e1 w2 e2 : ℝ) :
    ∑ a : Bool,
      (w0 + boolSign b0 a * e0) * (w1 + boolSign b1 a * e1) * (w2 + boolSign b2 a * e2) =
      2 * (w0 * w1 * w2 +
           boolSign b0 b1 * (e0 * e1 * w2) +
           boolSign b0 b2 * (e0 * w1 * e2) +
           boolSign b1 b2 * (w0 * e1 * e2)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [boolSign] <;> ring

lemma sum_bool_prod4 (c : ℝ) (f2 f3 f4 f5 : Bool → ℝ) :
    (∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool, c * f2 a2 * f3 a3 * f4 a4 * f5 a5) =
    c * (∑ a2 : Bool, f2 a2) * (∑ a3 : Bool, f3 a3) * (∑ a4 : Bool, f4 a4) * (∑ a5 : Bool, f5 a5) := by
  simp only [Fintype.sum_bool]; ring

lemma sum_bool_prod3 (c : ℝ) (f3 f4 f5 : Bool → ℝ) :
    (∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool, c * f3 a3 * f4 a4 * f5 a5) =
    c * (∑ a3 : Bool, f3 a3) * (∑ a4 : Bool, f4 a4) * (∑ a5 : Bool, f5 a5) := by
  simp only [Fintype.sum_bool]; ring

lemma sum_bool_prod5 (c : ℝ) (f1 f2 f3 f4 f5 : Bool → ℝ) :
    (∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
      c * f1 a1 * f2 a2 * f3 a3 * f4 a4 * f5 a5) =
    c * (∑ a1 : Bool, f1 a1) * (∑ a2 : Bool, f2 a2) * (∑ a3 : Bool, f3 a3) *
        (∑ a4 : Bool, f4 a4) * (∑ a5 : Bool, f5 a5) := by
  simp only [Fintype.sum_bool]; ring

/-- Case (4, 2): averaging over `a : Fin 6 → Bool` when `E` is supported on `{0, 1} × {2, 3, 4, 5}`. -/
lemma inner_sum_42
    (w01 w02 w03 w04 w05 w12 w13 w14 w15 w23 w24 w25 w34 w35 w45
     e02 e03 e04 e05 e12 e13 e14 e15 : ℝ) :
    (∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
      w01 * (w02 + boolSign a0 a2 * e02) * (w03 + boolSign a0 a3 * e03) *
      (w04 + boolSign a0 a4 * e04) * (w05 + boolSign a0 a5 * e05) *
      (w12 + boolSign a1 a2 * e12) * (w13 + boolSign a1 a3 * e13) *
      (w14 + boolSign a1 a4 * e14) * (w15 + boolSign a1 a5 * e15) *
      w23 * w24 * w25 * w34 * w35 * w45) =
    64 * (w01 * w02 * w03 * w04 * w05 * w12 * w13 * w14 * w15 * w23 * w24 * w25 * w34 * w35 * w45 +
      w01 * w23 * w24 * w25 * w34 * w35 * w45 * (
        (e02 * e12) * (e03 * e13) * (w04 * w14) * (w05 * w15) +
        (e02 * e12) * (w03 * w13) * (e04 * e14) * (w05 * w15) +
        (e02 * e12) * (w03 * w13) * (w04 * w14) * (e05 * e15) +
        (w02 * w12) * (e03 * e13) * (e04 * e14) * (w05 * w15) +
        (w02 * w12) * (e03 * e13) * (w04 * w14) * (e05 * e15) +
        (w02 * w12) * (w03 * w13) * (e04 * e14) * (e05 * e15) +
        (e02 * e12) * (e03 * e13) * (e04 * e14) * (e05 * e15))) := by
  have hfact : ∀ a0 a1 : Bool,
      (∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
        w01 * (w02 + boolSign a0 a2 * e02) * (w03 + boolSign a0 a3 * e03) *
        (w04 + boolSign a0 a4 * e04) * (w05 + boolSign a0 a5 * e05) *
        (w12 + boolSign a1 a2 * e12) * (w13 + boolSign a1 a3 * e13) *
        (w14 + boolSign a1 a4 * e14) * (w15 + boolSign a1 a5 * e15) *
        w23 * w24 * w25 * w34 * w35 * w45) =
      w01 * w23 * w24 * w25 * w34 * w35 * w45 *
        (∑ a2 : Bool, (w02 + boolSign a0 a2 * e02) * (w12 + boolSign a1 a2 * e12)) *
        (∑ a3 : Bool, (w03 + boolSign a0 a3 * e03) * (w13 + boolSign a1 a3 * e13)) *
        (∑ a4 : Bool, (w04 + boolSign a0 a4 * e04) * (w14 + boolSign a1 a4 * e14)) *
        (∑ a5 : Bool, (w05 + boolSign a0 a5 * e05) * (w15 + boolSign a1 a5 * e15)) := by
    intro a0 a1
    rw [← sum_bool_prod4]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ =>
      Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun a5 _ => by ring
  simp_rw [hfact, sum_bool_quad]
  simp [boolSign]
  ring

/-- Case (3, 3): averaging over `a : Fin 6 → Bool` when `E` is supported on `{0, 1, 2} × {3, 4, 5}`. -/
lemma inner_sum_33
    (w01 w02 w03 w04 w05 w12 w13 w14 w15 w23 w24 w25 w34 w35 w45
     e03 e04 e05 e13 e14 e15 e23 e24 e25 : ℝ) :
    (∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
      w01 * w02 * (w03 + boolSign a0 a3 * e03) * (w04 + boolSign a0 a4 * e04) * (w05 + boolSign a0 a5 * e05) *
      w12 * (w13 + boolSign a1 a3 * e13) * (w14 + boolSign a1 a4 * e14) * (w15 + boolSign a1 a5 * e15) *
      (w23 + boolSign a2 a3 * e23) * (w24 + boolSign a2 a4 * e24) * (w25 + boolSign a2 a5 * e25) *
      w34 * w35 * w45) =
    64 * (w01 * w02 * w03 * w04 * w05 * w12 * w13 * w14 * w15 * w23 * w24 * w25 * w34 * w35 * w45 +
      w01 * w02 * w12 * w34 * w35 * w45 * (
        -- 9 copies of C_4
        (e03 * e13 * w23) * (e04 * e14 * w24) * (w05 * w15 * w25) +
        (e03 * e13 * w23) * (w04 * w14 * w24) * (e05 * e15 * w25) +
        (w03 * w13 * w23) * (e04 * e14 * w24) * (e05 * e15 * w25) +
        (e03 * w13 * e23) * (e04 * w14 * e24) * (w05 * w15 * w25) +
        (e03 * w13 * e23) * (w04 * w14 * w24) * (e05 * w15 * e25) +
        (w03 * w13 * w23) * (e04 * w14 * e24) * (e05 * w15 * e25) +
        (w03 * e13 * e23) * (w04 * e14 * e24) * (w05 * w15 * w25) +
        (w03 * e13 * e23) * (w04 * w14 * w24) * (w05 * e15 * e25) +
        (w03 * w13 * w23) * (w04 * e14 * e24) * (w05 * e15 * e25) +
        -- 6 copies of C_6
        (e03 * e13 * w23) * (e04 * w14 * e24) * (w05 * e15 * e25) +
        (e03 * e13 * w23) * (w04 * e14 * e24) * (e05 * w15 * e25) +
        (e03 * w13 * e23) * (e04 * e14 * w24) * (w05 * e15 * e25) +
        (e03 * w13 * e23) * (w04 * e14 * e24) * (e05 * e15 * w25) +
        (w03 * e13 * e23) * (e04 * e14 * w24) * (e05 * w15 * e25) +
        (w03 * e13 * e23) * (e04 * w14 * e24) * (e05 * e15 * w25))) := by
  have hfact : ∀ a0 a1 a2 : Bool,
      (∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
        w01 * w02 * (w03 + boolSign a0 a3 * e03) * (w04 + boolSign a0 a4 * e04) * (w05 + boolSign a0 a5 * e05) *
        w12 * (w13 + boolSign a1 a3 * e13) * (w14 + boolSign a1 a4 * e14) * (w15 + boolSign a1 a5 * e15) *
        (w23 + boolSign a2 a3 * e23) * (w24 + boolSign a2 a4 * e24) * (w25 + boolSign a2 a5 * e25) *
        w34 * w35 * w45) =
      w01 * w02 * w12 * w34 * w35 * w45 *
        (∑ a3 : Bool, (w03 + boolSign a0 a3 * e03) * (w13 + boolSign a1 a3 * e13) * (w23 + boolSign a2 a3 * e23)) *
        (∑ a4 : Bool, (w04 + boolSign a0 a4 * e04) * (w14 + boolSign a1 a4 * e14) * (w24 + boolSign a2 a4 * e24)) *
        (∑ a5 : Bool, (w05 + boolSign a0 a5 * e05) * (w15 + boolSign a1 a5 * e15) * (w25 + boolSign a2 a5 * e25)) := by
    intro a0 a1 a2
    rw [← sum_bool_prod3]
    refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a4 _ =>
      Finset.sum_congr rfl fun a5 _ => by ring
  simp_rw [hfact, sum_bool_cubic]
  simp [boolSign]
  ring

/-- Invariance of `∏ p ∈ orderedPairs 6, f (x p.1) (x p.2)` under `Equiv.Perm (Fin 6)` for symmetric `f`. -/
lemma prod_orderedPairs_perm {α : Type*} (f : α → α → ℝ) (hf : ∀ u v, f u v = f v u)
    (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → α) :
    ∏ p ∈ orderedPairs 6, f (x (σ p.1)) (x (σ p.2)) =
    ∏ p ∈ orderedPairs 6, f (x p.1) (x p.2) := by
  refine Finset.prod_bij
    (fun p hp =>
      if h : σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hlt (σ.injective h)
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · exact h1
    · exact lt_of_le_of_ne (not_lt.mp h1) hne.symm
  · intro p1 hp1 p2 hp2 heq
    have h1 : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
    have h2 : p2.1 < p2.2 := (Finset.mem_filter.mp hp2).2
    split_ifs at heq with a b b
    · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
    · have e1 := σ.injective (Prod.mk.inj heq).1
      have e2 := σ.injective (Prod.mk.inj heq).2
      omega
    · have e1 := σ.injective (Prod.mk.inj heq).1
      have e2 := σ.injective (Prod.mk.inj heq).2
      omega
    · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1)
  · intro q hq
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h => ne_of_lt hlt (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · refine ⟨(σ.symm q.1, σ.symm q.2), by simp [orderedPairs, h1], ?_⟩
      simp [hlt]
    · refine ⟨(σ.symm q.2, σ.symm q.1), by simp [orderedPairs, h2], ?_⟩
      have hnot : ¬ q.2 < q.1 := not_lt.mpr (le_of_lt hlt)
      simp [hnot]
  · intro p _
    split_ifs
    · rfl
    · exact hf _ _

/-- Helper: reindexing `∑ x with part ∘ x = c` by a permutation `σ : Equiv.Perm (Fin 6)`. -/
lemma sum_fiber_perm {α : Type*} [Fintype α] (part : α → Bool) (c : Fin 6 → Bool)
    (σ : Equiv.Perm (Fin 6)) (F : (Fin 6 → α) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), F x =
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c ∘ σ), F (x ∘ σ.symm) := by
  refine Finset.sum_bij (fun x _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    funext i
    simpa [Function.comp_apply] using congrFun hx (σ i)
  · intro x1 _ x2 _ heq
    funext i
    have := congrFun heq (σ.symm i)
    simpa [Function.comp_apply] using this
  · intro y hy
    refine ⟨y ∘ σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      funext i
      have := congrFun hy (σ.symm i)
      simpa [Function.comp_apply] using this
    · funext i; simp [Function.comp_apply]
  · intro x _
    congr 1; funext i; simp [Function.comp_apply]

/-- For ANY fixed `c : Fin 6 → Bool` with `k = (univ.filter (c · = true)).card`, we can sort `c`
so all `true` entries come first (or all `false` if `k > 3`). -/
lemma exists_perm_canonical (c : Fin 6 → Bool) :
    ∃ (σ : Equiv.Perm (Fin 6)) (b : Bool),
      (c ∘ σ = fun _ => b) ∨
      (c ∘ σ = ![b, !b, !b, !b, !b, !b]) ∨
      (c ∘ σ = ![b, b, !b, !b, !b, !b]) ∨
      (c ∘ σ = ![b, b, b, !b, !b, !b]) := by
  -- Decide finitely over all 64 functions `c : Fin 6 → Bool`!
  let S : Finset (Fin 6) := Finset.univ.filter fun i => c i = true
  have hcard : S.card ≤ 6 := (Finset.card_le_univ S).trans (by simp)
  -- Helper: given a finset T of size k, there is a perm putting T at 0..k-1
  have hput : ∀ (T : Finset (Fin 6)), ∃ σ : Equiv.Perm (Fin 6),
      ∀ i : Fin 6, σ i ∈ T ↔ i.1 < T.card := by
    intro T
    let e1 : Fin T.card ≃ { x : Fin 6 // x ∈ T } := (Fintype.equivFinOfCardEq (by simp)).symm
    let e2 : Fin (6 - T.card) ≃ { x : Fin 6 // x ∉ T } :=
      (Fintype.equivFinOfCardEq (by
        have hc := Finset.card_compl_add_card T
        have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
        have : (Tᶜ : Finset (Fin 6)).card = 6 - T.card := by omega
        simp [← this])).symm
    let f : Fin 6 → Fin 6 := fun i =>
      if h : i.1 < T.card then (e1 ⟨i.1, h⟩).1
      else (e2 ⟨i.1 - T.card, by omega⟩).1
    have hfinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with hi hj hj
      · have := e1.injective (Subtype.ext hij)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · exact False.elim ((e2 _).2 (hij ▸ (e1 _).2))
      · exact False.elim ((e2 _).2 (hij.symm ▸ (e1 _).2))
      · have := e2.injective (Subtype.ext hij)
        have hv : i.1 - T.card = j.1 - T.card := congrArg Fin.val this
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, fun i => ?_⟩
    change f i ∈ T ↔ i.1 < T.card
    dsimp only [f]
    split_ifs with hi
    · simp [hi, (e1 _).2]
    · simp [hi, (e2 _).2]
  by_cases hle : S.card ≤ 3
  · obtain ⟨σ, hσ⟩ := hput S
    have hval : ∀ i : Fin 6, c (σ i) = decide (i.1 < S.card) := by
      intro i
      have hmem : c (σ i) = true ↔ i.1 < S.card := by
        simpa [S] using hσ i
      cases hc : c (σ i)
      · have hnot : ¬ (i.1 < S.card) := by intro hlt; exact Bool.false_ne_true (hc ▸ hmem.mpr hlt)
        simp [hnot]
      · simp [hmem.mp hc]
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · refine ⟨σ, false, Or.inl ?_⟩
      funext i; rw [Function.comp_apply, hval i, h0]; simp
    · refine ⟨σ, true, Or.inr (Or.inl ?_)⟩
      funext i; rw [Function.comp_apply, hval i, h1]; fin_cases i <;> rfl
    · refine ⟨σ, true, Or.inr (Or.inr (Or.inl ?_))⟩
      funext i; rw [Function.comp_apply, hval i, h2]; fin_cases i <;> rfl
    · refine ⟨σ, true, Or.inr (Or.inr (Or.inr ?_))⟩
      funext i; rw [Function.comp_apply, hval i, h3]; fin_cases i <;> rfl
  · let T := Sᶜ
    have hTcard : T.card ≤ 3 := by
      have hc := Finset.card_compl_add_card S
      have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
      change Sᶜ.card ≤ 3; omega
    obtain ⟨σ, hσ⟩ := hput T
    have hval : ∀ i : Fin 6, c (σ i) = !(decide (i.1 < T.card)) := by
      intro i
      have hmem : c (σ i) = false ↔ i.1 < T.card := by
        simpa [T, S] using hσ i
      cases hc : c (σ i)
      · simp [hmem.mp hc]
      · have hnot : ¬ (i.1 < T.card) := by intro hlt; exact Bool.false_ne_true (hc.symm.trans (hmem.mpr hlt)).symm
        simp [hnot]
    have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · refine ⟨σ, true, Or.inl ?_⟩
      funext i; rw [Function.comp_apply, hval i, h0]; simp
    · refine ⟨σ, false, Or.inr (Or.inl ?_)⟩
      funext i; rw [Function.comp_apply, hval i, h1]; fin_cases i <;> rfl
    · refine ⟨σ, false, Or.inr (Or.inr (Or.inl ?_))⟩
      funext i; rw [Function.comp_apply, hval i, h2]; fin_cases i <;> rfl
    · refine ⟨σ, false, Or.inr (Or.inr (Or.inr ?_))⟩
      funext i; rw [Function.comp_apply, hval i, h3]; fin_cases i <;> rfl

/-- Helper: every fiber `part ∘ x = c` with a fixed pattern `(b, b, !b, !b, !b, !b)` contributes
identically to `c4Term` and `k24Term` under permutations of `Fin 6`. -/
lemma sum_fiber_eq_of_perm {α : Type*} [Fintype α] (part : α → Bool)
    (c1 c2 : Fin 6 → Bool) (σ : Equiv.Perm (Fin 6)) (hσ : c1 ∘ σ = c2)
    (F : (Fin 6 → α) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c2), F x =
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c1), F (x ∘ σ) := by
  subst hσ
  rw [sum_fiber_perm part c1 σ (fun x => F (x ∘ σ))]
  apply Finset.sum_congr rfl
  intro x _
  congr 1; funext i; simp [Function.comp_apply]

/-- Helper: `c4Sum W E` restricted to each color fiber `c : Fin 6 → Bool`. -/
lemma c4Term_eq_zero_of_part {α : Type*} (part : α → Bool) {W E : α → α → ℝ}
    (hEbip : ∀ u v, part u = part v → E u v = 0) (x : Fin 6 → α)
    (h : ¬ (part (x 0) ≠ part (x 1) ∧ part (x 1) ≠ part (x 2) ∧
            part (x 2) ≠ part (x 3) ∧ part (x 3) ≠ part (x 0))) :
    c4Term W E x = 0 := by
  unfold c4Term
  by_cases h01 : part (x 0) = part (x 1)
  · simp [hEbip _ _ h01]
  · by_cases h12 : part (x 1) = part (x 2)
    · simp [hEbip _ _ h12]
    · by_cases h23 : part (x 2) = part (x 3)
      · simp [hEbip _ _ h23]
      · by_cases h30 : part (x 3) = part (x 0)
        · simp [hEbip _ _ h30]
        · exact False.elim (h ⟨h01, h12, h23, h30⟩)

lemma c6Term_eq_zero_of_part {α : Type*} (part : α → Bool) {W E : α → α → ℝ}
    (hEbip : ∀ u v, part u = part v → E u v = 0) (x : Fin 6 → α)
    (h : ¬ (part (x 0) ≠ part (x 1) ∧ part (x 1) ≠ part (x 2) ∧
            part (x 2) ≠ part (x 3) ∧ part (x 3) ≠ part (x 4) ∧
            part (x 4) ≠ part (x 5) ∧ part (x 5) ≠ part (x 0))) :
    c6Term W E x = 0 := by
  unfold c6Term
  by_cases h01 : part (x 0) = part (x 1); · simp [hEbip _ _ h01]
  by_cases h12 : part (x 1) = part (x 2); · simp [hEbip _ _ h12]
  by_cases h23 : part (x 2) = part (x 3); · simp [hEbip _ _ h23]
  by_cases h34 : part (x 3) = part (x 4); · simp [hEbip _ _ h34]
  by_cases h45 : part (x 4) = part (x 5); · simp [hEbip _ _ h45]
  by_cases h50 : part (x 5) = part (x 0); · simp [hEbip _ _ h50]
  exact False.elim (h ⟨h01, h12, h23, h34, h45, h50⟩)

lemma k24Term_eq_zero_of_part {α : Type*} (part : α → Bool) {W E : α → α → ℝ}
    (hEbip : ∀ u v, part u = part v → E u v = 0) (x : Fin 6 → α)
    (h : ¬ (part (x 0) ≠ part (x 2) ∧ part (x 0) ≠ part (x 3) ∧
            part (x 0) ≠ part (x 4) ∧ part (x 0) ≠ part (x 5) ∧
            part (x 1) ≠ part (x 2))) :
    k24Term W E x = 0 := by
  unfold k24Term
  by_cases h02 : part (x 0) = part (x 2); · simp [hEbip _ _ h02]
  by_cases h03 : part (x 0) = part (x 3); · simp [hEbip _ _ h03]
  by_cases h04 : part (x 0) = part (x 4); · simp [hEbip _ _ h04]
  by_cases h05 : part (x 0) = part (x 5); · simp [hEbip _ _ h05]
  by_cases h12 : part (x 1) = part (x 2); · simp [hEbip _ _ h12]
  exact False.elim (h ⟨h02, h03, h04, h05, h12⟩)

/-- Helper: fiber sum of a fixed canonical `(4, 2)` pattern equals `6 * c4 + k24` (plus base). -/
lemma fiber_sum_42 {α : Type*} [Fintype α] (part : α → Bool) {W E : α → α → ℝ}
    (hW : ∀ u v, W u v = W v u) (hE : ∀ u v, E u v = E v u)
    (hEbip : ∀ u v, part u = part v → E u v = 0) (b : Bool) :
    let c42 : Fin 6 → Bool := ![b, b, !b, !b, !b, !b]
    let cC4 : Fin 6 → Bool := ![b, !b, b, !b, !b, !b]
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c42),
      (∑ a : Fin 6 → Bool, ∏ p ∈ orderedPairs 6,
        liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2)) =
    64 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c42),
            ∏ p ∈ orderedPairs 6, W (x p.1) (x p.2)) +
    64 * 6 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC4), c4Term W E x) +
    64 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c42), k24Term W E x) := by
  intro c42 cC4
  -- Rewrite inner sum for each x in fiber c42 using inner_sum_42
  have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c42),
      (∑ a : Fin 6 → Bool, ∏ p ∈ orderedPairs 6, liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2)) =
      64 * (∏ p ∈ orderedPairs 6, W (x p.1) (x p.2)) +
      64 * (c4Term W E (fun i => x (![0, 2, 1, 3, 4, 5] i)) +
            c4Term W E (fun i => x (![0, 2, 1, 4, 3, 5] i)) +
            c4Term W E (fun i => x (![0, 2, 1, 5, 3, 4] i)) +
            c4Term W E (fun i => x (![0, 3, 1, 4, 2, 5] i)) +
            c4Term W E (fun i => x (![0, 3, 1, 5, 2, 4] i)) +
            c4Term W E (fun i => x (![0, 4, 1, 5, 2, 3] i))) +
      64 * k24Term W E x := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hp : ∀ i : Fin 6, part (x i) = c42 i := fun i => congrFun hx i
    have hz01 : E (x 0) (x 1) = 0 := hEbip _ _ (by rw [hp 0, hp 1]; rfl)
    have hz23 : E (x 2) (x 3) = 0 := hEbip _ _ (by rw [hp 2, hp 3]; rfl)
    have hz24 : E (x 2) (x 4) = 0 := hEbip _ _ (by rw [hp 2, hp 4]; rfl)
    have hz25 : E (x 2) (x 5) = 0 := hEbip _ _ (by rw [hp 2, hp 5]; rfl)
    have hz34 : E (x 3) (x 4) = 0 := hEbip _ _ (by rw [hp 3, hp 4]; rfl)
    have hz35 : E (x 3) (x 5) = 0 := hEbip _ _ (by rw [hp 3, hp 5]; rfl)
    have hz45 : E (x 4) (x 5) = 0 := hEbip _ _ (by rw [hp 4, hp 5]; rfl)
    rw [sum_fin6_bool]
    have hprod : ∀ (a0 a1 a2 a3 a4 a5 : Bool),
        (∏ p ∈ orderedPairs 6, liftedGraphon W E (![a0, a1, a2, a3, a4, a5] p.1, x p.1)
                                                 (![a0, a1, a2, a3, a4, a5] p.2, x p.2)) =
        liftedGraphon W E (a0, x 0) (a1, x 1) * liftedGraphon W E (a0, x 0) (a2, x 2) *
        liftedGraphon W E (a0, x 0) (a3, x 3) * liftedGraphon W E (a0, x 0) (a4, x 4) *
        liftedGraphon W E (a0, x 0) (a5, x 5) * liftedGraphon W E (a1, x 1) (a2, x 2) *
        liftedGraphon W E (a1, x 1) (a3, x 3) * liftedGraphon W E (a1, x 1) (a4, x 4) *
        liftedGraphon W E (a1, x 1) (a5, x 5) * liftedGraphon W E (a2, x 2) (a3, x 3) *
        liftedGraphon W E (a2, x 2) (a4, x 4) * liftedGraphon W E (a2, x 2) (a5, x 5) *
        liftedGraphon W E (a3, x 3) (a4, x 4) * liftedGraphon W E (a3, x 3) (a5, x 5) *
        liftedGraphon W E (a4, x 4) (a5, x 5) := fun a0 a1 a2 a3 a4 a5 =>
      prod_orderedPairs_six (liftedGraphon W E) (fun i => (![a0, a1, a2, a3, a4, a5] i, x i))
    simp_rw [hprod]
    simp only [liftedGraphon, hz01, hz23, hz24, hz25, hz34, hz35, hz45, mul_zero, add_zero]
    rw [inner_sum_42, prod_orderedPairs_six W x]
    unfold c4Term k24Term
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hE (x 2) (x 1), hE (x 3) (x 1), hE (x 4) (x 1),
        hE (x 3) (x 0), hE (x 4) (x 0), hE (x 5) (x 0),
        hW (x 3) (x 2), hW (x 4) (x 2), hW (x 5) (x 2),
        hW (x 4) (x 3), hW (x 5) (x 3), hW (x 5) (x 4)]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Each of the 6 permuted c4Term sums over c42 equals the c4Term sum over cC4!
  have hperm : ∀ (σ : Equiv.Perm (Fin 6)), c42 ∘ σ = cC4 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c42), c4Term W E (x ∘ σ) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC4), c4Term W E x :=
    fun σ hσ => (sum_fiber_eq_of_perm part c42 cC4 σ hσ (c4Term W E)).symm
  let p1 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 2, 1, 3, 4, 5] (by decide)
  let p2 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 2, 1, 4, 3, 5] (by decide)
  let p3 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 2, 1, 5, 3, 4] (by decide)
  let p4 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 4, 2, 5] (by decide)
  let p5 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 5, 2, 4] (by decide)
  let p6 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 4, 1, 5, 2, 3] (by decide)
  have h1 := hperm p1 (by funext i; fin_cases i <;> rfl)
  have h2 := hperm p2 (by funext i; fin_cases i <;> rfl)
  have h3 := hperm p3 (by funext i; fin_cases i <;> rfl)
  have h4 := hperm p4 (by funext i; fin_cases i <;> rfl)
  have h5 := hperm p5 (by funext i; fin_cases i <;> rfl)
  have h6 := hperm p6 (by funext i; fin_cases i <;> rfl)
  change 64 * _ + 64 * (
    (∑ x ∈ _, c4Term W E (x ∘ p1)) + (∑ x ∈ _, c4Term W E (x ∘ p2)) +
    (∑ x ∈ _, c4Term W E (x ∘ p3)) + (∑ x ∈ _, c4Term W E (x ∘ p4)) +
    (∑ x ∈ _, c4Term W E (x ∘ p5)) + (∑ x ∈ _, c4Term W E (x ∘ p6))) + 64 * _ = _
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Helper: fiber sum of the canonical `(3, 3)` pattern equals `9 * c4 + 6 * c6` (plus base). -/
lemma fiber_sum_33 {α : Type*} [Fintype α] (part : α → Bool) {W E : α → α → ℝ}
    (hW : ∀ u v, W u v = W v u) (hE : ∀ u v, E u v = E v u)
    (hEbip : ∀ u v, part u = part v → E u v = 0) (b : Bool) :
    let c33 : Fin 6 → Bool := ![b, b, b, !b, !b, !b]
    let cC4 : Fin 6 → Bool := ![b, !b, b, !b, b, !b]
    let cC6 : Fin 6 → Bool := ![b, !b, b, !b, b, !b]
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c33),
      (∑ a : Fin 6 → Bool, ∏ p ∈ orderedPairs 6,
        liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2)) =
    64 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c33),
            ∏ p ∈ orderedPairs 6, W (x p.1) (x p.2)) +
    64 * 9 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC4), c4Term W E x) +
    64 * 6 * (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC6), c6Term W E x) := by
  intro c33 cC4 cC6
  have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c33),
      (∑ a : Fin 6 → Bool, ∏ p ∈ orderedPairs 6, liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2)) =
      64 * (∏ p ∈ orderedPairs 6, W (x p.1) (x p.2)) +
      64 * (c4Term W E (fun i => x (![0, 3, 1, 4, 2, 5] i)) +
            c4Term W E (fun i => x (![0, 3, 1, 5, 2, 4] i)) +
            c4Term W E (fun i => x (![0, 4, 1, 5, 2, 3] i)) +
            c4Term W E (fun i => x (![0, 3, 2, 4, 1, 5] i)) +
            c4Term W E (fun i => x (![0, 3, 2, 5, 1, 4] i)) +
            c4Term W E (fun i => x (![0, 4, 2, 5, 1, 3] i)) +
            c4Term W E (fun i => x (![1, 3, 2, 4, 0, 5] i)) +
            c4Term W E (fun i => x (![1, 3, 2, 5, 0, 4] i)) +
            c4Term W E (fun i => x (![1, 4, 2, 5, 0, 3] i))) +
      64 * (c6Term W E (fun i => x (![0, 3, 1, 5, 2, 4] i)) +
            c6Term W E (fun i => x (![0, 3, 1, 4, 2, 5] i)) +
            c6Term W E (fun i => x (![0, 4, 1, 5, 2, 3] i)) +
            c6Term W E (fun i => x (![0, 4, 1, 3, 2, 5] i)) +
            c6Term W E (fun i => x (![0, 5, 1, 4, 2, 3] i)) +
            c6Term W E (fun i => x (![0, 5, 1, 3, 2, 4] i))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hp : ∀ i : Fin 6, part (x i) = c33 i := fun i => congrFun hx i
    have hz01 : E (x 0) (x 1) = 0 := hEbip _ _ (by rw [hp 0, hp 1]; rfl)
    have hz02 : E (x 0) (x 2) = 0 := hEbip _ _ (by rw [hp 0, hp 2]; rfl)
    have hz12 : E (x 1) (x 2) = 0 := hEbip _ _ (by rw [hp 1, hp 2]; rfl)
    have hz34 : E (x 3) (x 4) = 0 := hEbip _ _ (by rw [hp 3, hp 4]; rfl)
    have hz35 : E (x 3) (x 5) = 0 := hEbip _ _ (by rw [hp 3, hp 5]; rfl)
    have hz45 : E (x 4) (x 5) = 0 := hEbip _ _ (by rw [hp 4, hp 5]; rfl)
    rw [sum_fin6_bool]
    have hprod : ∀ (a0 a1 a2 a3 a4 a5 : Bool),
        (∏ p ∈ orderedPairs 6, liftedGraphon W E (![a0, a1, a2, a3, a4, a5] p.1, x p.1)
                                                 (![a0, a1, a2, a3, a4, a5] p.2, x p.2)) =
        liftedGraphon W E (a0, x 0) (a1, x 1) * liftedGraphon W E (a0, x 0) (a2, x 2) *
        liftedGraphon W E (a0, x 0) (a3, x 3) * liftedGraphon W E (a0, x 0) (a4, x 4) *
        liftedGraphon W E (a0, x 0) (a5, x 5) * liftedGraphon W E (a1, x 1) (a2, x 2) *
        liftedGraphon W E (a1, x 1) (a3, x 3) * liftedGraphon W E (a1, x 1) (a4, x 4) *
        liftedGraphon W E (a1, x 1) (a5, x 5) * liftedGraphon W E (a2, x 2) (a3, x 3) *
        liftedGraphon W E (a2, x 2) (a4, x 4) * liftedGraphon W E (a2, x 2) (a5, x 5) *
        liftedGraphon W E (a3, x 3) (a4, x 4) * liftedGraphon W E (a3, x 3) (a5, x 5) *
        liftedGraphon W E (a4, x 4) (a5, x 5) := fun a0 a1 a2 a3 a4 a5 =>
      prod_orderedPairs_six (liftedGraphon W E) (fun i => (![a0, a1, a2, a3, a4, a5] i, x i))
    simp_rw [hprod]
    simp only [liftedGraphon, hz01, hz02, hz12, hz34, hz35, hz45, mul_zero, add_zero]
    rw [inner_sum_33, prod_orderedPairs_six W x]
    unfold c4Term c6Term
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    -- Normalize all reversed symmetric calls `E (x j) (x i)` and `W (x j) (x i)` with `j > i`
    have he30 := hE (x 3) (x 0); have he40 := hE (x 4) (x 0); have he50 := hE (x 5) (x 0)
    have he31 := hE (x 3) (x 1); have he41 := hE (x 4) (x 1); have he51 := hE (x 5) (x 1)
    have he32 := hE (x 3) (x 2); have he42 := hE (x 4) (x 2); have he52 := hE (x 5) (x 2)
    have hw10 := hW (x 1) (x 0); have hw20 := hW (x 2) (x 0); have hw30 := hW (x 3) (x 0)
    have hw40 := hW (x 4) (x 0); have hw50 := hW (x 5) (x 0); have hw21 := hW (x 2) (x 1)
    have hw31 := hW (x 3) (x 1); have hw41 := hW (x 4) (x 1); have hw51 := hW (x 5) (x 1)
    have hw32 := hW (x 3) (x 2); have hw42 := hW (x 4) (x 2); have hw52 := hW (x 5) (x 2)
    have hw43 := hW (x 4) (x 3); have hw53 := hW (x 5) (x 3); have hw54 := hW (x 5) (x 4)
    rw [he30, he40, he50, he31, he41, he51, he32, he42, he52,
        hw10, hw20, hw30, hw40, hw50, hw21, hw31, hw41, hw51, hw32, hw42, hw52, hw43, hw53, hw54]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpC4 : ∀ (σ : Equiv.Perm (Fin 6)), c33 ∘ σ = cC4 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c33), c4Term W E (x ∘ σ) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC4), c4Term W E x :=
    fun σ hσ => (sum_fiber_eq_of_perm part c33 cC4 σ hσ (c4Term W E)).symm
  have hpC6 : ∀ (σ : Equiv.Perm (Fin 6)), c33 ∘ σ = cC6 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c33), c6Term W E (x ∘ σ) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = cC6), c6Term W E x :=
    fun σ hσ => (sum_fiber_eq_of_perm part c33 cC6 σ hσ (c6Term W E)).symm
  let q1 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 4, 2, 5] (by decide)
  let q2 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 5, 2, 4] (by decide)
  let q3 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 4, 1, 5, 2, 3] (by decide)
  let q4 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 2, 4, 1, 5] (by decide)
  let q5 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 2, 5, 1, 4] (by decide)
  let q6 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 4, 2, 5, 1, 3] (by decide)
  let q7 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 3, 2, 4, 0, 5] (by decide)
  let q8 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 3, 2, 5, 0, 4] (by decide)
  let q9 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 4, 2, 5, 0, 3] (by decide)
  let r1 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 5, 2, 4] (by decide)
  let r2 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 3, 1, 4, 2, 5] (by decide)
  let r3 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 4, 1, 5, 2, 3] (by decide)
  let r4 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 4, 1, 3, 2, 5] (by decide)
  let r5 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 5, 1, 4, 2, 3] (by decide)
  let r6 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 5, 1, 3, 2, 4] (by decide)
  change 64 * _ + 64 * (
    (∑ x ∈ _, c4Term W E (x ∘ q1)) + (∑ x ∈ _, c4Term W E (x ∘ q2)) +
    (∑ x ∈ _, c4Term W E (x ∘ q3)) + (∑ x ∈ _, c4Term W E (x ∘ q4)) +
    (∑ x ∈ _, c4Term W E (x ∘ q5)) + (∑ x ∈ _, c4Term W E (x ∘ q6)) +
    (∑ x ∈ _, c4Term W E (x ∘ q7)) + (∑ x ∈ _, c4Term W E (x ∘ q8)) +
    (∑ x ∈ _, c4Term W E (x ∘ q9))) + 64 * (
    (∑ x ∈ _, c6Term W E (x ∘ r1)) + (∑ x ∈ _, c6Term W E (x ∘ r2)) +
    (∑ x ∈ _, c6Term W E (x ∘ r3)) + (∑ x ∈ _, c6Term W E (x ∘ r4)) +
    (∑ x ∈ _, c6Term W E (x ∘ r5)) + (∑ x ∈ _, c6Term W E (x ∘ r6))) = _
  rw [hpC4 q1 (by funext i; fin_cases i <;> rfl),
      hpC4 q2 (by funext i; fin_cases i <;> rfl),
      hpC4 q3 (by funext i; fin_cases i <;> rfl),
      hpC4 q4 (by funext i; fin_cases i <;> rfl),
      hpC4 q5 (by funext i; fin_cases i <;> rfl),
      hpC4 q6 (by funext i; fin_cases i <;> rfl),
      hpC4 q7 (by funext i; fin_cases i <;> rfl),
      hpC4 q8 (by funext i; fin_cases i <;> rfl),
      hpC4 q9 (by funext i; fin_cases i <;> rfl),
      hpC6 r1 (by funext i; fin_cases i <;> rfl),
      hpC6 r2 (by funext i; fin_cases i <;> rfl),
      hpC6 r3 (by funext i; fin_cases i <;> rfl),
      hpC6 r4 (by funext i; fin_cases i <;> rfl),
      hpC6 r5 (by funext i; fin_cases i <;> rfl),
      hpC6 r6 (by funext i; fin_cases i <;> rfl)]
  ring

/-- Main Exact Bipartite Eulerian Lift Theorem for `K_6`. -/
theorem cliqueSum_liftedGraphon {α : Type*} [Fintype α] [DecidableEq α]
    (part : α → Bool) {W E : α → α → ℝ}
    (hW : ∀ u v, W u v = W v u) (hE : ∀ u v, E u v = E v u)
    (hEbip : ∀ u v, part u = part v → E u v = 0) :
    cliqueSum 6 (liftedGraphon W E) =
      64 * (cliqueSum 6 W + 45 * c4Sum W E + 60 * c6Sum W E + 15 * k24Sum W E) := by
  -- 1. Split `u : Fin 6 → Bool × α` into `x : Fin 6 → α` and `a : Fin 6 → Bool`
  unfold cliqueSum
  let eSplit : ((Fin 6 → α) × (Fin 6 → Bool)) ≃ (Fin 6 → Bool × α) :=
    { toFun := fun ⟨x, a⟩ i => (a i, x i)
      invFun := fun u => (fun i => (u i).2, fun i => (u i).1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  -- 2. Group `x : Fin 6 → α` by `c = part ∘ x : Fin 6 → Bool`
  let F_lift : (Fin 6 → α) → ℝ := fun x =>
    ∑ a : Fin 6 → Bool, ∏ p ∈ orderedPairs 6, liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2)
  let F_base : (Fin 6 → α) → ℝ := fun x => ∏ p ∈ orderedPairs 6, W (x p.1) (x p.2)
  have hF_lift_perm : ∀ (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → α), F_lift (x ∘ σ) = F_lift x := by
    intro σ x
    dsimp only [F_lift]
    let eA : (Fin 6 → Bool) ≃ (Fin 6 → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp eA]
    apply Finset.sum_congr rfl; intro a _
    have h1 := prod_orderedPairs_perm (liftedGraphon W E) (liftedGraphon_symm hW hE) σ (fun i => (a i, x i))
    simpa [eA, Function.comp_apply] using h1
  have hF_base_perm : ∀ (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → α), F_base (x ∘ σ) = F_base x := by
    intro σ x
    exact prod_orderedPairs_perm W hW σ x
  -- Define fiber sums
  let SL (c : Fin 6 → Bool) : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), F_lift x
  let SB (c : Fin 6 → Bool) : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), F_base x
  let SC4 (c : Fin 6 → Bool) : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), c4Term W E x
  let SC6 (c : Fin 6 → Bool) : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), c6Term W E x
  let SK (c : Fin 6 → Bool) : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → α => part ∘ x = c), k24Term W E x
  -- Fiber decomposition for each of the 5 sums
  have hfib : ∀ (G : (Fin 6 → α) → ℝ),
      ∑ x : Fin 6 → α, G x = ∑ c : Fin 6 → Bool, ∑ x ∈ Finset.univ.filter (fun x => part ∘ x = c), G x := by
    intro G
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin 6 → α => part ∘ x)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  -- Fiber invariance of SL and SB under permutation of c
  have hSL_perm : ∀ (c : Fin 6 → Bool) (σ : Equiv.Perm (Fin 6)), SL (c ∘ σ) = SL c := by
    intro c σ
    dsimp only [SL]
    rw [sum_fiber_eq_of_perm part c (c ∘ σ) σ rfl F_lift]
    apply Finset.sum_congr rfl; intro x _; exact hF_lift_perm σ x
  have hSB_perm : ∀ (c : Fin 6 → Bool) (σ : Equiv.Perm (Fin 6)), SB (c ∘ σ) = SB c := by
    intro c σ
    dsimp only [SB]
    rw [sum_fiber_eq_of_perm part c (c ∘ σ) σ rfl F_base]
    apply Finset.sum_congr rfl; intro x _; exact hF_base_perm σ x
  -- Fiber evaluations for card 0 (constant b) and card 1 (singleton b)
  have hSL_0 : ∀ b : Bool, SL (fun _ => b) = 64 * SB (fun _ => b) := by
    intro b; dsimp only [SL, SB, F_lift, F_base]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hzero : ∀ i j : Fin 6, E (x i) (x j) = 0 := fun i j =>
      hEbip _ _ (by
        have hi : part (x i) = b := congrFun hx i
        have hj : part (x j) = b := congrFun hx j
        rw [hi, hj])
    have hconst : ∀ a : Fin 6 → Bool,
        ∏ p ∈ orderedPairs 6, liftedGraphon W E (a p.1, x p.1) (a p.2, x p.2) =
        ∏ p ∈ orderedPairs 6, W (x p.1) (x p.2) := by
      intro a; apply Finset.prod_congr rfl; intro p _
      simp [liftedGraphon, hzero]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hSL_1 : ∀ b : Bool, SL ![b, !b, !b, !b, !b, !b] = 64 * SB ![b, !b, !b, !b, !b, !b] := by
    intro b; dsimp only [SL, SB, F_lift, F_base]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hp : ∀ i : Fin 6, part (x i) = (![b, !b, !b, !b, !b, !b] : Fin 6 → Bool) i :=
      fun i => congrFun hx i
    have hz : ∀ i j : Fin 6, 1 ≤ i.1 → 1 ≤ j.1 → E (x i) (x j) = 0 := by
      intro i j hi hj
      apply hEbip; rw [hp i, hp j]; fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
    rw [sum_fin6_bool]
    have hprod : ∀ (a0 a1 a2 a3 a4 a5 : Bool),
        (∏ p ∈ orderedPairs 6, liftedGraphon W E (![a0, a1, a2, a3, a4, a5] p.1, x p.1)
                                                 (![a0, a1, a2, a3, a4, a5] p.2, x p.2)) =
        liftedGraphon W E (a0, x 0) (a1, x 1) * liftedGraphon W E (a0, x 0) (a2, x 2) *
        liftedGraphon W E (a0, x 0) (a3, x 3) * liftedGraphon W E (a0, x 0) (a4, x 4) *
        liftedGraphon W E (a0, x 0) (a5, x 5) * liftedGraphon W E (a1, x 1) (a2, x 2) *
        liftedGraphon W E (a1, x 1) (a3, x 3) * liftedGraphon W E (a1, x 1) (a4, x 4) *
        liftedGraphon W E (a1, x 1) (a5, x 5) * liftedGraphon W E (a2, x 2) (a3, x 3) *
        liftedGraphon W E (a2, x 2) (a4, x 4) * liftedGraphon W E (a2, x 2) (a5, x 5) *
        liftedGraphon W E (a3, x 3) (a4, x 4) * liftedGraphon W E (a3, x 3) (a5, x 5) *
        liftedGraphon W E (a4, x 4) (a5, x 5) := fun a0 a1 a2 a3 a4 a5 =>
      prod_orderedPairs_six (liftedGraphon W E) (fun i => (![a0, a1, a2, a3, a4, a5] i, x i))
    simp_rw [hprod]
    simp only [liftedGraphon,
      hz 1 2 (by omega) (by omega), hz 1 3 (by omega) (by omega), hz 1 4 (by omega) (by omega),
      hz 1 5 (by omega) (by omega), hz 2 3 (by omega) (by omega), hz 2 4 (by omega) (by omega),
      hz 2 5 (by omega) (by omega), hz 3 4 (by omega) (by omega), hz 3 5 (by omega) (by omega),
      hz 4 5 (by omega) (by omega), mul_zero, add_zero]
    have hfact : ∀ a0 : Bool,
        (∑ a1 : Bool, ∑ a2 : Bool, ∑ a3 : Bool, ∑ a4 : Bool, ∑ a5 : Bool,
          (W (x 0) (x 1) + boolSign a0 a1 * E (x 0) (x 1)) *
          (W (x 0) (x 2) + boolSign a0 a2 * E (x 0) (x 2)) *
          (W (x 0) (x 3) + boolSign a0 a3 * E (x 0) (x 3)) *
          (W (x 0) (x 4) + boolSign a0 a4 * E (x 0) (x 4)) *
          (W (x 0) (x 5) + boolSign a0 a5 * E (x 0) (x 5)) *
          W (x 1) (x 2) * W (x 1) (x 3) * W (x 1) (x 4) * W (x 1) (x 5) *
          W (x 2) (x 3) * W (x 2) (x 4) * W (x 2) (x 5) *
          W (x 3) (x 4) * W (x 3) (x 5) * W (x 4) (x 5)) =
        W (x 1) (x 2) * W (x 1) (x 3) * W (x 1) (x 4) * W (x 1) (x 5) *
        W (x 2) (x 3) * W (x 2) (x 4) * W (x 2) (x 5) *
        W (x 3) (x 4) * W (x 3) (x 5) * W (x 4) (x 5) *
        (∑ a1 : Bool, (W (x 0) (x 1) + boolSign a0 a1 * E (x 0) (x 1))) *
        (∑ a2 : Bool, (W (x 0) (x 2) + boolSign a0 a2 * E (x 0) (x 2))) *
        (∑ a3 : Bool, (W (x 0) (x 3) + boolSign a0 a3 * E (x 0) (x 3))) *
        (∑ a4 : Bool, (W (x 0) (x 4) + boolSign a0 a4 * E (x 0) (x 4))) *
        (∑ a5 : Bool, (W (x 0) (x 5) + boolSign a0 a5 * E (x 0) (x 5))) := by
      intro a0
      rw [← sum_bool_prod5]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a4 _ =>
        Finset.sum_congr rfl fun a5 _ => by ring
    simp_rw [hfact, sum_bool_lin, Fintype.sum_bool, prod_orderedPairs_six W x]
    ring
  -- Now evaluate SL c - 64 * SB c for EVERY c : Fin 6 → Bool!
  have hdiff_c : ∀ c : Fin 6 → Bool,
      SL c - 64 * SB c =
        let k := (Finset.univ.filter fun i : Fin 6 => c i = true).card
        if k = 2 then 64 * 6 * SC4 ![true, false, true, false, false, false] +
                      64 * SK ![true, true, false, false, false, false]
        else if k = 4 then 64 * 6 * SC4 ![false, true, false, true, true, true] +
                           64 * SK ![false, false, true, true, true, true]
        else if k = 3 then 64 * 9 * SC4 ![true, false, true, false, true, false] +
                           64 * 6 * SC6 ![true, false, true, false, true, false]
        else 0 := by
    intro c
    -- Notice `c33 true` and `c33 false` are equivalent by reversing the 6 entries!
    obtain ⟨σ, b, hcases⟩ := exists_perm_canonical c
    have hcard_eq : (Finset.univ.filter fun i : Fin 6 => c i = true).card =
        (Finset.univ.filter fun i : Fin 6 => (c ∘ σ) i = true).card := by
      refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; simpa using hi
      · intro i _ j _ h; exact σ.symm.injective h
      · intro j hj; exact ⟨σ j, by simpa using hj, by simp⟩
    have hsl := (hSL_perm c σ).symm
    have hsb := (hSB_perm c σ).symm
    rw [hsl, hsb, hcard_eq]
    rcases hcases with h0 | h1 | h2 | h3
    · -- Case 0: constant b
      rw [h0, hSL_0 b]
      cases b <;> simp [Finset.card_univ]
    · -- Case 1: singleton b
      rw [h1, hSL_1 b]
      have hc1 : (Finset.univ.filter fun i : Fin 6 => (![b, !b, !b, !b, !b, !b] : Fin 6 → Bool) i = true).card =
          if b then 1 else 5 := by cases b <;> decide
      rw [hc1]; cases b <;> simp
    · -- Case 2: pair b
      rw [h2]
      have hSL42 : SL ![b, b, !b, !b, !b, !b] =
          64 * SB ![b, b, !b, !b, !b, !b] +
          64 * 6 * SC4 ![b, !b, b, !b, !b, !b] +
          64 * SK ![b, b, !b, !b, !b, !b] := fiber_sum_42 part hW hE hEbip b
      rw [hSL42]
      have hc2 : (Finset.univ.filter fun i : Fin 6 => (![b, b, !b, !b, !b, !b] : Fin 6 → Bool) i = true).card =
          if b then 2 else 4 := by cases b <;> decide
      rw [hc2]
      cases b <;> simp <;> ring
    · -- Case 3: triple b
      rw [h3]
      have hc3 : (Finset.univ.filter fun i : Fin 6 => (![b, b, b, !b, !b, !b] : Fin 6 → Bool) i = true).card = 3 := by
        cases b <;> decide
      rw [hc3]
      have hSL33 : SL ![true, true, true, false, false, false] =
          64 * SB ![true, true, true, false, false, false] +
          64 * 9 * SC4 ![true, false, true, false, true, false] +
          64 * 6 * SC6 ![true, false, true, false, true, false] := by
        simpa using fiber_sum_33 part hW hE hEbip true
      cases b
      · simp only [Bool.not_false]
        let rev : Equiv.Perm (Fin 6) := Equiv.ofBijective ![3, 4, 5, 0, 1, 2] (by decide)
        have hrev : (![false, false, false, true, true, true] : Fin 6 → Bool) ∘ rev =
            ![true, true, true, false, false, false] := by funext i; fin_cases i <;> rfl
        rw [← hSL_perm _ rev, ← hSB_perm _ rev, hrev, hSL33]
        simp; ring
      · simp only [Bool.not_true]
        rw [hSL33]
        simp; ring
  -- Now relate `c4Sum`, `c6Sum`, `k24Sum` to those exact canonical fibers!
  have hC4_tot : c4Sum W E =
      2 * SC4 ![true, false, true, false, false, false] +
      2 * SC4 ![false, true, false, true, true, true] +
      4 * SC4 ![true, false, true, false, true, false] := by
    unfold c4Sum
    rw [hfib (c4Term W E)]
    have hc4_swap0123 : ∀ x : Fin 6 → α,
        c4Term W E (x ∘ (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide))) = c4Term W E x := by
      intro x; unfold c4Term; simp only [Function.comp_apply, Equiv.ofBijective_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hE (x 1) (x 0), hE (x 0) (x 3), hE (x 3) (x 2), hE (x 2) (x 1),
          hW (x 1) (x 3), hW (x 0) (x 2), hW (x 3) (x 1)]
      ring
    have hc4_swap45 : ∀ x : Fin 6 → α,
        c4Term W E (x ∘ (Equiv.ofBijective ![0, 1, 2, 3, 5, 4] (by decide))) = c4Term W E x := by
      intro x; unfold c4Term; simp only [Function.comp_apply, Equiv.ofBijective_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hW (x 5) (x 4)]; ring
    have hzero_other : ∀ c : Fin 6 → Bool,
        SC4 c = if (c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 0) then SC4 c else 0 := by
      intro c; split_ifs with hc
      · rfl
      · dsimp only [SC4]
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hp : ∀ i : Fin 6, part (x i) = c i := fun i => congrFun hx i
        exact c4Term_eq_zero_of_part part hEbip x (by simpa [hp] using hc)
    change ∑ c : Fin 6 → Bool, SC4 c = _
    rw [Finset.sum_congr rfl fun c _ => hzero_other c]
    rw [sum_fin6_bool]
    simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
      and_self, and_false, false_and, true_and, ↓reduceIte, add_zero, zero_add]
    let s1 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide)
    let s2 : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0, 1, 2, 3, 5, 4] (by decide)
    have hSC4_s1 : ∀ c : Fin 6 → Bool, SC4 (c ∘ s1) = SC4 c := by
      intro c; dsimp only [SC4]; rw [sum_fiber_eq_of_perm part c (c ∘ s1) s1 rfl (c4Term W E)]
      apply Finset.sum_congr rfl; intro x _; exact hc4_swap0123 x
    have hSC4_s2 : ∀ c : Fin 6 → Bool, SC4 (c ∘ s2) = SC4 c := by
      intro c; dsimp only [SC4]; rw [sum_fiber_eq_of_perm part c (c ∘ s2) s2 rfl (c4Term W E)]
      apply Finset.sum_congr rfl; intro x _; exact hc4_swap45 x
    have e1 : SC4 ![false, true, false, true, false, false] = SC4 ![true, false, true, false, false, false] := by
      simpa [show (![true, false, true, false, false, false] : Fin 6 → Bool) ∘ s1 =
        ![false, true, false, true, false, false] by funext i; fin_cases i <;> rfl] using
        hSC4_s1 ![true, false, true, false, false, false]
    have e2 : SC4 ![true, false, true, false, true, true] = SC4 ![false, true, false, true, true, true] := by
      simpa [show (![false, true, false, true, true, true] : Fin 6 → Bool) ∘ s1 =
        ![true, false, true, false, true, true] by funext i; fin_cases i <;> rfl] using
        hSC4_s1 ![false, true, false, true, true, true]
    have e3 : SC4 ![true, false, true, false, false, true] = SC4 ![true, false, true, false, true, false] := by
      simpa [show (![true, false, true, false, true, false] : Fin 6 → Bool) ∘ s2 =
        ![true, false, true, false, false, true] by funext i; fin_cases i <;> rfl] using
        hSC4_s2 ![true, false, true, false, true, false]
    have e4 : SC4 ![false, true, false, true, true, false] = SC4 ![true, false, true, false, true, false] := by
      simpa [show (![true, false, true, false, true, false] : Fin 6 → Bool) ∘ s1 =
        ![false, true, false, true, true, false] by funext i; fin_cases i <;> rfl] using
        hSC4_s1 ![true, false, true, false, true, false]
    have e5 : SC4 ![false, true, false, true, false, true] = SC4 ![true, false, true, false, true, false] := by
      rw [← e4]
      simpa [show (![false, true, false, true, true, false] : Fin 6 → Bool) ∘ s2 =
        ![false, true, false, true, false, true] by funext i; fin_cases i <;> rfl] using
        hSC4_s2 ![false, true, false, true, true, false]
    rw [e1, e2, e3, e4, e5]
    ring
  have hC6_tot : c6Sum W E = 2 * SC6 ![true, false, true, false, true, false] := by
    unfold c6Sum
    rw [hfib (c6Term W E)]
    let rot : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 2, 3, 4, 5, 0] (by decide)
    have hc6_rot : ∀ x : Fin 6 → α, c6Term W E (x ∘ rot) = c6Term W E x := by
      intro x; unfold c6Term; simp only [rot, Function.comp_apply, Equiv.ofBijective_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hW (x 2) (x 0), hW (x 3) (x 0), hW (x 4) (x 0)]
      ring
    have hzero_other : ∀ c : Fin 6 → Bool,
        SC6 c = if (c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 4 ∧ c 4 ≠ c 5 ∧ c 5 ≠ c 0) then SC6 c else 0 := by
      intro c; split_ifs with hc
      · rfl
      · dsimp only [SC6]
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hp : ∀ i : Fin 6, part (x i) = c i := fun i => congrFun hx i
        exact c6Term_eq_zero_of_part part hEbip x (by simpa [hp] using hc)
    change ∑ c : Fin 6 → Bool, SC6 c = _
    rw [Finset.sum_congr rfl fun c _ => hzero_other c]
    rw [sum_fin6_bool]
    simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
      and_self, and_false, false_and, true_and, ↓reduceIte, add_zero, zero_add]
    have hSC6_rot : SC6 ![false, true, false, true, false, true] =
        SC6 ![true, false, true, false, true, false] := by
      have h1 : SC6 ((![true, false, true, false, true, false] : Fin 6 → Bool) ∘ rot) =
          SC6 ![true, false, true, false, true, false] := by
        dsimp only [SC6]
        rw [sum_fiber_eq_of_perm part _ _ rot rfl (c6Term W E)]
        apply Finset.sum_congr rfl; intro x _; exact hc6_rot x
      simpa [show (![true, false, true, false, true, false] : Fin 6 → Bool) ∘ rot =
        ![false, true, false, true, false, true] by funext i; fin_cases i <;> rfl] using h1
    rw [hSC6_rot]; ring
  have hK24_tot : k24Sum W E =
      SK ![true, true, false, false, false, false] +
      SK ![false, false, true, true, true, true] := by
    unfold k24Sum
    rw [hfib (k24Term W E)]
    have hzero_other : ∀ c : Fin 6 → Bool,
        SK c = if (c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 0 ≠ c 4 ∧ c 0 ≠ c 5 ∧ c 1 ≠ c 2) then SK c else 0 := by
      intro c; split_ifs with hc
      · rfl
      · dsimp only [SK]
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hp : ∀ i : Fin 6, part (x i) = c i := fun i => congrFun hx i
        exact k24Term_eq_zero_of_part part hEbip x (by simpa [hp] using hc)
    change ∑ c : Fin 6 → Bool, SK c = _
    rw [Finset.sum_congr rfl fun c _ => hzero_other c]
    rw [sum_fin6_bool]
    simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
      and_self, and_false, and_true, ↓reduceIte, add_zero, zero_add]
  -- Finally sum `SL c - 64 * SB c` over all `c : Fin 6 → Bool`!
  have hcard2 : (Finset.univ.filter fun c : Fin 6 → Bool =>
      (Finset.univ.filter fun i : Fin 6 => c i = true).card = 2).card = 15 := by decide
  have hcard4 : (Finset.univ.filter fun c : Fin 6 → Bool =>
      (Finset.univ.filter fun i : Fin 6 => c i = true).card = 4).card = 15 := by decide
  have hcard3 : (Finset.univ.filter fun c : Fin 6 → Bool =>
      (Finset.univ.filter fun i : Fin 6 => c i = true).card = 3).card = 20 := by decide
  have hsum_ite : ∀ (m : ℕ) (v : ℝ),
      (∑ c : Fin 6 → Bool, if (Finset.univ.filter fun i : Fin 6 => c i = true).card = m then v else 0) =
      ((Finset.univ.filter fun c : Fin 6 → Bool =>
        (Finset.univ.filter fun i : Fin 6 => c i = true).card = m).card : ℝ) * v := by
    intro m v
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdiff_split : ∀ c : Fin 6 → Bool,
      SL c - 64 * SB c =
        (if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 2 then
          64 * 6 * SC4 ![true, false, true, false, false, false] +
          64 * SK ![true, true, false, false, false, false] else 0) +
        (if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 4 then
          64 * 6 * SC4 ![false, true, false, true, true, true] +
          64 * SK ![false, false, true, true, true, true] else 0) +
        (if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 3 then
          64 * 9 * SC4 ![true, false, true, false, true, false] +
          64 * 6 * SC6 ![true, false, true, false, true, false] else 0) := by
    intro c
    rw [hdiff_c c]
    set k := (Finset.univ.filter fun i : Fin 6 => c i = true).card
    by_cases h2 : k = 2
    · simp [h2]
    · by_cases h4 : k = 4
      · simp [h4]
      · by_cases h3 : k = 3
        · simp [h3]
        · simp [h2, h4, h3]
  have hmain : (∑ c : Fin 6 → Bool, SL c) - 64 * (∑ c : Fin 6 → Bool, SB c) =
      64 * (45 * c4Sum W E + 60 * c6Sum W E + 15 * k24Sum W E) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlhs : (∑ c : Fin 6 → Bool, (SL c - 64 * SB c)) =
        (∑ c : Fin 6 → Bool, if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 2 then
          64 * 6 * SC4 ![true, false, true, false, false, false] +
          64 * SK ![true, true, false, false, false, false] else 0) +
        (∑ c : Fin 6 → Bool, if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 4 then
          64 * 6 * SC4 ![false, true, false, true, true, true] +
          64 * SK ![false, false, true, true, true, true] else 0) +
        (∑ c : Fin 6 → Bool, if (Finset.univ.filter fun i : Fin 6 => c i = true).card = 3 then
          64 * 9 * SC4 ![true, false, true, false, true, false] +
          64 * 6 * SC6 ![true, false, true, false, true, false] else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun c _ => hdiff_split c)
    -- Wait: `← Finset.sum_sub_distrib` rewrote `∑ SL - 64 * ∑ SB` only if `64 * ∑ SB` is pushed inside first!
    rw [hlhs, hsum_ite 2, hsum_ite 4, hsum_ite 3, hcard2, hcard4, hcard3, hC4_tot, hC6_tot, hK24_tot]
    norm_num
    ring
  -- Connect `∑ c, SL c` and `∑ c, SB c` back to the goal
  have hSL_eq : (∑ x : Fin 6 → α, F_lift x) = ∑ c : Fin 6 → Bool, SL c := hfib F_lift
  have hSB_eq : (∑ x : Fin 6 → α, F_base x) = ∑ c : Fin 6 → Bool, SB c := hfib F_base
  change (∑ x : Fin 6 → α, F_lift x) =
    64 * ((∑ x : Fin 6 → α, F_base x) + 45 * c4Sum W E + 60 * c6Sum W E + 15 * k24Sum W E)
  rw [hSL_eq, hSB_eq]
  linarith

end RamseyK6
