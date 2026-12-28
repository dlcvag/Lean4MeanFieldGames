/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Front
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.UnitSpeed
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionFormula
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.NormSquare
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.LocalSmoothing
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetSolution
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionOnSet
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.FrontOnSet

/-!
# Representation formulas for maximal subsolutions

Section 2.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 1704–1985). The statements are those of
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean`; this module proves the ones
listed below, with helper modules in `PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas/`.

## Main declarations

* `PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet`: Theorem 2.47.
* `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet`: Corollary 2.48.
* `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_minimalTimeSet`: Theorem 2.49.
* `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed`: Remark 2.50.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution`: Theorem 2.52.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet`: Theorem 2.53.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet`: Theorem 2.54.

## Helper modules

* `Smoothing`: mollification of a Lipschitz subsolution, and the bound `u(γ(t)) - u(γ(0)) ≤ ∫ F`
  along absolutely continuous paths (Step 1 of the proof of Theorem 2.47).
* `Paths`: gluing absolutely continuous paths and straight segments.
* `Front`: the front propagation Hamiltonian `a(x) ‖p‖`, Theorem 2.49.
* `UnitSpeed`: Remark 2.50.
* `Lagrangian`, `ActionFormula`: the Fenchel inequality and Theorem 2.47.
* `NormSquare`: Corollary 2.48.
* `LocalSmoothing`: smoothing a subsolution on an open set (groundwork for Theorems 2.52-2.54).
* `LocalLipschitz`, `OnSetBasic`, `OnSetSolution`: Theorem 2.52 (bounded supergradients in a ball,
  Lipschitz bounds and finiteness of `m_μ(·, K)`, subsolution and Perron supersolution off `K`).
* `OnSetPath`: Step 1 along a path avoiding `K`, and the last time a path is in `K`.
* `ActionOnSet`, `FrontOnSet`: Theorems 2.53 and 2.54.
* `Glb`: `m_μ(x)` as a greatest lower bound.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 2.47** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: representation of m-mu`, `chapter2-HJ.tex`, lines 1719–1727): let `H` be bounded and
uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, convex in `p` and uniformly
superlinear (`con:H-maximal-sub-superlinear`), with Legendre transform `L`. For `μ ≥ μ_*` and
every `x`, the maximal subsolution `m_μ(x)` is the infimum of `∫₀ᵗ (L(γ, γ') + μ) ds` over `t > 0`
and absolutely continuous paths from `0` to `x`. -/
theorem maximalSubsolution_isGLB_pathActionSet {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {μ : ℝ} (hμ : criticalSubsolutionLevel H ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (pathActionSet (lagrangianOfHamiltonian H) μ {0} x) (maximalSubsolution H μ x) :=
  maximalSubsolution_isGLB_pathActionSet_aux hH_bdd hH_uc hH_conv hH_sup hμ x

/-- **Corollary 2.48, with `V²`** (Tran, `chapter2-HJ.tex`, lines 1812–1826, and its proof,
lines 1828–1839): for `V` bounded, uniformly continuous and nonnegative, the maximal solution of
`|Du| = V(x)` in `ℝⁿ \ {0}`, `u(0) = 0`, which is the maximal subsolution `m_0` of
`H(x, p) = |p| - V(x)`, is the infimum of `∫₀ᵗ (|γ'|²/4 + V(γ)²) ds` over `t > 0` and absolutely
continuous paths from `0` to `x`. The book prints `V(γ)` in the integrand; its proof gives
`V(γ)²` (finding `TRAN-COR-2-48-SQUARE`). -/
theorem maximalSubsolution_norm_sub_isGLB_pathActionSet {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_bdd : ∃ C, ∀ x, |V x| ≤ C)
    (hV_uc : UniformContinuous V) (hV_nonneg : ∀ x, 0 ≤ V x) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (pathActionSet (fun y v => ‖v‖ ^ 2 / 4 + V y ^ 2) 0 {0} x)
      (maximalSubsolution (fun y p => ‖p‖ - V y) 0 x) :=
  maximalSubsolution_norm_sub_isGLB_pathActionSet_aux hV_bdd hV_uc hV_nonneg x

/-- **Theorem 2.49** (Tran, label `thm: representation of m-1 front`, `chapter2-HJ.tex`,
lines 1888–1895): for `a` uniformly continuous with `0 < α ≤ a ≤ β`, the maximal subsolution
`m_1` of `H(x, p) = a(x)|p|` at level `1`, the maximal solution of `a(x)|Du| = 1` in
`ℝⁿ \ {0}`, `u(0) = 0`, is the minimal time to reach `x` from `0` with speed `|γ'| ≤ a(γ)`. -/
theorem maximalSubsolution_front_isGLB_minimalTimeSet {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a)
    (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (minimalTimeSet a {0} x) (maximalSubsolution (fun y p => a y * ‖p‖) 1 x) :=
  front_isGLB_minimalTimeSet_aux ha_uc hα haα haβ x

/-- **Remark 2.50** (Tran, label `rem: change of variable m-1 front`, `chapter2-HJ.tex`,
lines 1900–1907): under the hypotheses of Theorem 2.49, `m_1(x)` is also the infimum of
`∫₀ᵀ 1/a(ξ(s)) ds` over `T > 0` and absolutely continuous paths `ξ` from `0` to `x` with
`|ξ'| ≤ 1` almost everywhere. -/
theorem maximalSubsolution_front_isGLB_unitSpeed {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a)
    (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB {A | ∃ T : ℝ, 0 < T ∧ ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        AbsolutelyContinuousOnInterval ξ 0 T ∧ ξ 0 = 0 ∧ ξ T = x ∧
        (∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) T)), ‖deriv ξ s‖ ≤ 1) ∧
        A = ∫ s in (0 : ℝ)..T, 1 / a (ξ s)}
      (maximalSubsolution (fun y p => a y * ‖p‖) 1 x) :=
  unitSpeed_isGLB_aux ha_uc hα haα haβ x

/-- **Theorem 2.52, with a nonempty class** (Tran, label `thm: maximal subsolution m-mu K`,
`chapter2-HJ.tex`, lines 1950–1953): for `H` coercive (`IsCoerciveStaticHamiltonian`) and convex
in `p`, `K` closed and nonempty, and `μ ≥ μ_*(K)` such that `H(x, Du) = μ` in `ℝⁿ \ K`, `u ≤ 0`
on `K`, has a subsolution in the class of Definition 2.51, the maximal subsolution `m_μ(·, K)` is
Lipschitz near each point of `ℝⁿ \ K` with one constant (the book's
`m_μ(·, K) ∈ C^{0,1}(ℝⁿ \ K)`), is a viscosity solution of `H(x, Du) = μ` in `ℝⁿ \ K`, and is
`≤ 0` on `K`. The book assumes only `μ ≥ μ_*(K)`; for unbounded `K` the infimum `μ_*(K)` need not
be attained, the class is then empty at `μ = μ_*(K)`, and the theorem is false there (finding
`TRAN-THM-2-52-ATTAINED`). -/
theorem maximalSubsolutionOn_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty)
    {μ : ℝ} (hμ : criticalSubsolutionLevelOn H K ≤ μ)
    (hne : (constrainedSubsolutions H μ K).Nonempty) :
    (∃ C : ℝ≥0, ∀ x ∈ Kᶜ, ∃ t ∈ 𝓝 x, LipschitzOnWith C (maximalSubsolutionOn H μ K) t) ∧
      IsStaticViscositySolution Kᶜ (fun x _ p => H x p - μ) (maximalSubsolutionOn H μ K) ∧
      ∀ x ∈ K, maximalSubsolutionOn H μ K x ≤ 0 :=
  maximalSubsolutionOn_isStaticViscositySolution_aux hH hK hK_ne hne

/-- **Theorem 2.53, with `H(x, 0) ≤ μ`** (Tran, label `thm: representation of m-mu K`,
`chapter2-HJ.tex`, lines 1960–1969): under `con:H-maximal-sub-superlinear`, for `K` closed and
nonempty, `μ` with `H(y, 0) ≤ μ` for every `y`, and `x ∉ K`, `m_μ(x, K)` is the infimum of
`∫₀ᵗ (L(γ, γ') + μ) ds` over `t > 0` and absolutely continuous paths from `K` to `x`. The book
assumes only `μ ≥ μ_*(K)`, under which the formula is false (finding `TRAN-THM-2-53-PATHS`); the
added hypothesis makes `L + μ ≥ 0`, and implies `μ ≥ μ_*(K)`. -/
theorem maximalSubsolutionOn_isGLB_pathActionSet {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty)
    {μ : ℝ} (hμ : ∀ y, H y 0 ≤ μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    IsGLB (pathActionSet (lagrangianOfHamiltonian H) μ K x) (maximalSubsolutionOn H μ K x) :=
  maximalSubsolutionOn_isGLB_pathActionSet_aux hH_bdd hH_uc hH_conv hH_sup hK hK_ne hμ hx

/-- **Theorem 2.54** (Tran, label `thm: representation of m-1 front K`, `chapter2-HJ.tex`,
lines 1974–1982): for `a` uniformly continuous with `0 < α ≤ a ≤ β`, `K` closed and nonempty,
and `x ∉ K`, the maximal subsolution `m_1(x, K)` of `H(x, p) = a(x)|p|` at level `1` is the
minimal time to reach `x` from `K` with speed `|γ'| ≤ a(γ)`. -/
theorem maximalSubsolutionOn_front_isGLB_minimalTimeSet {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a)
    (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    IsGLB (minimalTimeSet a K x) (maximalSubsolutionOn (fun y p => a y * ‖p‖) 1 K x) :=
  maximalSubsolutionOn_front_isGLB_minimalTimeSet_aux ha_uc hα haα haβ hK hK_ne hx

end PDEBase.HamiltonJacobi

end
