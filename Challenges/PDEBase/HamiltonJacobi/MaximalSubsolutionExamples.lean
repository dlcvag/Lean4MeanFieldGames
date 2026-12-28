/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions

/-!
# Challenge: maximal subsolutions for the norm Hamiltonian and for `|Dv| = V`

Targets from `PDEBase.HamiltonJacobi.MaximalSubsolutionExamples`, for Example 2.42 and
Proposition 2.43 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 1548–1592). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Example 2.42, existence** (Tran, label `ex: m-mu`, `chapter2-HJ.tex`, lines 1548–1560):
for `H(x, p) = ‖p‖`, the equation `‖Dv‖ = μ` has a Lipschitz viscosity subsolution on `ℝⁿ`
exactly when `μ ≥ 0`. (The book states `μ_* = 0`; this is the same statement for every level,
and it is valid in every dimension.) -/
theorem norm_mem_admissibleSubsolutionLevels_iff {n : ℕ} {μ : ℝ} :
    μ ∈ admissibleSubsolutionLevels
        (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) ↔ 0 ≤ μ := by
  sorry

/-- **Example 2.42, the maximal subsolution with a vertex** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1560–1563, with the vertex of Definition 2.44): for `H(x, p) = ‖p‖` and
`μ ≥ 0`, `m_μ(x, y) = μ ‖x - y‖`. -/
theorem metricSubsolution_norm {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) μ x
        y = μ * ‖x - y‖ := by
  sorry

/-- **Example 2.42, the maximal subsolution with vertex `0`** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1560–1563): for `H(x, p) = ‖p‖` and `μ ≥ 0`, `m_μ(x) = μ ‖x‖`. -/
theorem maximalSubsolution_norm {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    maximalSubsolution (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) μ
        x = μ * ‖x‖ := by
  sorry

/-- **Example 2.42, `m_1 = ‖·‖` solves `‖Du‖ = 1` away from the origin** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1564–1569): `x ↦ ‖x‖` is a viscosity solution of `‖Du‖ - 1 = 0` in
`ℝⁿ \ {0}`. (The book does not state this away from the origin; it is the contrast with the next
result and is Theorem 2.39 for this `H`.) For `n = 0` the set `ℝⁿ \ {0}` is empty and the
statement is vacuous. -/
theorem norm_isStaticViscositySolution_eikonal_punctured {n : ℕ} :
    IsStaticViscositySolution (Set.univ \ {(0 : EuclideanSpace ℝ (Fin n))})
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1) (fun x => ‖x‖) := by
  sorry

/-- **Example 2.42, `m_1 = ‖·‖` is not a viscosity supersolution of `‖Du‖ = 1` in `ℝⁿ`**
(Tran, label `ex: m-mu`, `chapter2-HJ.tex`, lines 1567–1570): it fails the supersolution test
at `x = 0`, for every `n` (in dimension `0`, too, since `0` is a subgradient there). -/
theorem norm_not_isStaticViscositySupersolution_eikonal_univ {n : ℕ} :
    ¬ IsStaticViscositySupersolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1) (fun x => ‖x‖) := by
  sorry

/-- **Proposition 2.43, `μ = 0` is admissible** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581, "It is clear that `0` is a global subsolution"): for `H(x, p) = ‖p‖ - V(x)` with
`V ≥ 0`, the zero function is a Lipschitz viscosity subsolution of `H(x, Dv) = 0`. -/
theorem zero_mem_globalLipschitzSubsolutions_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) ∈
      globalLipschitzSubsolutions
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 := by
  sorry

/-- **Proposition 2.43, the level `μ = 0` is admissible** (Tran, label `prop: m-0`,
`chapter2-HJ.tex`, lines 1575–1581): `0 ∈ admissibleSubsolutionLevels H`, which says `μ_* ≤ 0`
in the book's words. -/
theorem zero_mem_admissibleSubsolutionLevels_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    (0 : ℝ) ∈ admissibleSubsolutionLevels
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) := by
  sorry

/-- **Proposition 2.43, `m₀ ≥ 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, `m₀(x) ≥ 0` for all `x`. -/
theorem maximalSubsolution_norm_sub_nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maximalSubsolution
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 x := by
  sorry

/-- **Proposition 2.43, `m₀(0) = 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581): for `H(x, p) = ‖p‖ - V(x)` with `V ≥ 0`, `m₀(0) = 0`. -/
theorem maximalSubsolution_norm_sub_zero {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    maximalSubsolution
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 0 =
        0 := by
  sorry

/-- **Proposition 2.43, the case `V(0) > 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1583–1592): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, and `V(0) > 0`, `m₀` is not a viscosity supersolution of `‖Dv‖ - V = 0` in `ℝⁿ`: the
zero function touches it from below at the origin. No condition on `n` is needed. -/
theorem maximalSubsolution_norm_sub_not_isStaticViscositySupersolution {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV0 : 0 < V 0) :
    ¬ IsStaticViscositySupersolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) := by
  sorry

/-- **Proposition 2.43, the case `V(0) = 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1594–1612): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, and `V(0) = 0`, `m₀` is a viscosity solution of `‖Dv‖ - V = 0` in `ℝⁿ`.

It is a subsolution in `ℝⁿ` (Corollary 2.41) and a supersolution in `ℝⁿ \ {0}` (Theorem 2.39).
At the origin the book shows that `m₀` is differentiable with `Dm₀(0) = 0`, and concludes; the
test there reads `‖p‖ - V(0) = ‖p‖ ≥ 0` for every subgradient `p`, which holds for every `p`, so
the differentiability is not needed. -/
theorem maximalSubsolution_norm_sub_isStaticViscositySolution {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV0 : V 0 = 0) :
    IsStaticViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) := by
  sorry

/-- **Proposition 2.43** (Tran, label `prop: m-0`, `chapter2-HJ.tex`, lines 1575–1612): for
`H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and nonnegative, `m₀` is a viscosity
solution of `‖Dv‖ - V = 0` in `ℝⁿ` if and only if `V(0) = 0`. -/
theorem maximalSubsolution_norm_sub_isStaticViscositySolution_iff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    IsStaticViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) ↔
      V 0 = 0 := by
  sorry

end PDEBase.HamiltonJacobi

end
