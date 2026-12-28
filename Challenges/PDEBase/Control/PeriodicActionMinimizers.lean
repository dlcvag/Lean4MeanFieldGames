/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli

/-!
# Challenge: minimizers of the action of a periodic Tonelli Lagrangian

Targets from `PDEBase.Control.MinimizerRegularity` and the modules it imports, for Appendix D
(`appendix-minimizers.tex`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*: Theorem D.1, Lemmas D.2 to D.5, and Theorem D.6. Paths are in `ℝⁿ`, as lifts of
paths on the torus. Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped Interval NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

section AppendixD

variable {n : ℕ} {L : Euc n → Euc n → ℝ} {θ : ℝ}

/-- **Lemma D.5** (Tran, `appendix-minimizers.tex`, lines 161 to 164, proof lines 167 to 178):
paths with bounded action are equi-absolutely continuous. The book proves the bound on `∫_B ‖γ'‖`
by Cauchy–Schwarz; the `ε`-`δ` form on disjoint intervals is Mathlib's `disjWithin` form. -/
theorem equiAbsolutelyContinuous_of_action_le (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {C : ℝ} {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n} (hω : ∀ k, Admissible 2 T 0 (ω k))
    (hC : ∀ k, lagAction L T (x k) (ω k) ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ k, ∫ s in (0 : ℝ)..T, ‖ω k s‖ ^ 2 ≤ M ^ 2) ∧
      (∀ k (B : Set ℝ), MeasurableSet B → B ⊆ Ioc 0 T →
        ∫ s in B, ‖ω k s‖ ≤ M * (volume B).toReal ^ (1 / 2 : ℝ)) ∧
      (∀ k, ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
        ‖path (x k) 0 (ω k) b - path (x k) 0 (ω k) a‖ ≤ M * |b - a| ^ (1 / 2 : ℝ)) ∧
      EquiAbsolutelyContinuousOnInterval (fun k => path (x k) 0 (ω k)) 0 T := by
  sorry

/-- **Lemma D.3** (Tran, `appendix-minimizers.tex`, lines 79 to 93, proof lines 181 to 203):
paths ending at `x₁` with action at most `C` have a subsequence converging uniformly to a path with
`L²` velocity ending at `x₁`, whose action is at most the liminf of the actions along the whole
sequence (the book's statement; its proof gives the liminf along the subsequence, and we first pass
to a subsequence realizing the liminf of the whole sequence). The paths are in `ℝⁿ` (lifts), and
`path x₀ 0 ω₀` is absolutely continuous with derivative `ω₀`. -/
theorem exists_subseq_lsc (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {C : ℝ}
    {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n} {x₁ : Euc n}
    (hω : ∀ k, Admissible 2 T 0 (ω k)) (hend : ∀ k, path (x k) 0 (ω k) T = x₁)
    (hC : ∀ k, lagAction L T (x k) (ω k) ≤ C) :
    ∃ (φ : ℕ → ℕ) (x₀ : Euc n) (ω₀ : ℝ → Euc n), StrictMono φ ∧ Admissible 2 T 0 ω₀ ∧
      path x₀ 0 ω₀ T = x₁ ∧
      TendstoUniformlyOn (fun j => path (x (φ j)) 0 (ω (φ j))) (path x₀ 0 ω₀) atTop
        (Icc 0 T) ∧
      lagAction L T x₀ ω₀ ≤ liminf (fun k => lagAction L T (x k) (ω k)) atTop := by
  sorry

/-- **Lemma D.2** (Tran, `appendix-minimizers.tex`, lines 59 to 66, proof lines 100 to 117): a
minimizer with both endpoints fixed. The proof follows the book: a minimizing sequence, Lemma D.3
for the limit, and the uniform convergence for the endpoints. -/
theorem exists_minimizer_fixedEndpoints (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₀ x₁ : Euc n) :
    ∃ ω : ℝ → Euc n, Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      ∀ ω' : ℝ → Euc n, Admissible 2 T 0 ω' → path x₀ 0 ω' T = x₁ →
        lagAction L T x₀ ω ≤ lagAction L T x₀ ω' := by
  sorry

/-- **Lemma D.4** (Tran, `appendix-minimizers.tex`, lines 121 to 123): the fixed-endpoint value is
lower semicontinuous in the starting point. -/
theorem lowerSemicontinuous_fixedEndpointValue (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₁ : Euc n) : LowerSemicontinuous fun x₀ => fixedEndpointValue L T x₀ x₁ := by
  sorry

/-- **Theorem D.1** (Tran, `appendix-minimizers.tex`, lines 50 to 53, proof lines 150 to 157): the
action plus a Lipschitz initial cost has a minimizer among paths ending at `x₁`. As in the book,
`V + g` is lower semicontinuous (Lemma D.4) and attains its minimum, and Lemma D.2 gives the path.
On `ℝⁿ` the compactness of the torus is replaced by the quadratic growth of `V` from the
coercivity of the action, so the minimum of `V + g` is attained on a closed ball. Periodicity of
`g` makes this the torus problem; the proof does not use it. -/
theorem exists_minimizer_initialCost (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₁ : Euc n) {g : Euc n → ℝ} {Kg : NNReal} (hg : LipschitzWith Kg g)
    (_hgper : AnalysisBase.Domains.IsPeriodic g) :
    ∃ (x₀ : Euc n) (ω : ℝ → Euc n), Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      ∀ (x : Euc n) (ω' : ℝ → Euc n), Admissible 2 T 0 ω' → path x 0 ω' T = x₁ →
        lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x := by
  sorry

end AppendixD

/-- A minimizer of the initial-cost problem (as in `exists_minimizer_initialCost`, Theorem D.1)
is an `IsActionMinimizer`: it minimizes the action among paths from `x₀` that end at the same
point of the torus. A competitor ending at `x₁ + k` is a competitor of the initial-cost problem
from `x₀ - k`, with the same action and the same initial cost, by the periodicity of `L` and
`g`. -/
theorem isActionMinimizer_of_initialCost {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {T : ℝ} (hT : 0 < T) {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgper : AnalysisBase.Domains.IsPeriodic g)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : Admissible 2 T 0 ω) (hend : path x₀ 0 ω T = x₁)
    (hopt : ∀ (x : EuclideanSpace ℝ (Fin n)) (ω' : ℝ → EuclideanSpace ℝ (Fin n)),
      Admissible 2 T 0 ω' → path x 0 ω' T = x₁ →
        lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x) :
    IsActionMinimizer L T x₀ ω := by
  sorry

/-- **Theorem D.6** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: regularity of minimizing paths`, `appendix-minimizers.tex`, lines 210–241; also
`chapter-weakkam.tex`, lines 121–142):
under `IsPeriodicTonelli L θ`, for `T > 0` and any action minimizer `ω` (Definition 7.1),
the path `γ = path x₀ 0 ω` is `C²` on `[0, T]`, `ω = γ'` a.e. on `(0, T]`, the momentum
`P(t) = DvL L (γ t) (γ' t)` is `C¹` on `[0, T]`, `(γ, P)` satisfies the Euler–Lagrange equation
and Hamilton's system at every `t ∈ [0, T]`, and the energy `t ↦ H(γ t, P t)` is constant on
`[0, T]`. -/
theorem minimizer_regularity {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsActionMinimizer L T x₀ ω) :
    let γ := path x₀ 0 ω
    let H := hamOfTonelli L
    ∃ P : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 γ (Set.Icc 0 T) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 T),
        ω t = derivWithin γ (Set.Icc 0 T) t) ∧
      ContDiffOn ℝ 1 P (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, P t = DvL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin P (Set.Icc 0 T) t = DxL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin γ (Set.Icc 0 T) t = DvL H (γ t) (P t) ∧
        derivWithin P (Set.Icc 0 T) t = -DxL H (γ t) (P t)) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, H (γ t₁) (P t₁) = H (γ t₂) (P t₂)) := by
  sorry

end PDEBase.Control

end
