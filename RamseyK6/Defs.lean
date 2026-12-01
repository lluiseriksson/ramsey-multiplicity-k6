import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ramsey Multiplicity Definitions for K_t

This file defines the finite-`N` `t`-clique count `cliqueCount t G`, the monochromatic
`t`-clique density `monoDensity t G = (k_t(G) + k_t(Gᶜ)) / C(N, t)`, and the asymptotic
upper-bound predicate `IsRamseyMultUpperBound t c`, corresponding to the Ramsey multiplicity
constant `c_t = lim_{N → ∞} min_{|V(G)| = N} (k_t(G) + k_t(Gᶜ)) / C(N, t)`.
-/

namespace RamseyK6

open Finset

/-- Number of `t`-cliques in a finite simple graph `G` on `Fin N`. -/
def cliqueCount (t : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin N) =>
    S.card = t ∧ G.IsClique (S : Set (Fin N))).card

/-- The monochromatic `t`-clique density `(k_t(G) + k_t(Gᶜ)) / C(N, t)`. -/
noncomputable def monoDensity (t : ℕ) {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] : ℝ :=
  ((cliqueCount t G : ℝ) + (cliqueCount t Gᶜ : ℝ)) / (Nat.choose N t : ℝ)

/-- `IsRamseyMultUpperBound t c` states that for every `ε > 0`, for all sufficiently
large `N`, there exists a simple graph `G` on `N` vertices with `monoDensity t G ≤ c + ε`. -/
def IsRamseyMultUpperBound (t : ℕ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      monoDensity t G ≤ c + ε

/-- Monotonicity of `IsRamseyMultUpperBound` in the upper bound `c`. -/
theorem IsRamseyMultUpperBound.mono {t : ℕ} {c₁ c₂ : ℝ}
    (h : IsRamseyMultUpperBound t c₁) (hle : c₁ ≤ c₂) :
    IsRamseyMultUpperBound t c₂ := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := h ε hε
  refine ⟨N₀, fun N hge => ?_⟩
  obtain ⟨G, decG, hG⟩ := hN N hge
  exact ⟨G, decG, hG.trans (by linarith)⟩

/-- Any limit `L` of a sequence `m(N)` bounding `monoDensity t` from below satisfies `L ≤ c`. -/
theorem limit_le_of_isRamseyMultUpperBound {t : ℕ} {c L : ℝ}
    (hb : IsRamseyMultUpperBound t c)
    (m : ℕ → ℝ)
    (hm_le : ∀ N : ℕ, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], m N ≤ monoDensity t G)
    (hlim : Filter.Tendsto m Filter.atTop (nhds L)) : L ≤ c := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (L - c) / 3
  have hεdef : ε = (L - c) / 3 := rfl
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨N₁, hN₁⟩ := hb ε hε
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₂, hN₂⟩ := hlim ε hε
  let N := max N₁ N₂
  obtain ⟨G, decG, hG⟩ := hN₁ N (le_max_left _ _)
  have hdist : dist (m N) L < ε := hN₂ N (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hdist
  have hmN : m N ≤ c + ε := (hm_le N G).trans hG
  linarith [hdist.1, hmN, hεdef]

end RamseyK6
