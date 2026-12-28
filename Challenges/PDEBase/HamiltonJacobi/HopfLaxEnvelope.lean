/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.HopfLax
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: the Hopf–Lax formula for quadratic and for compactly supported data

Targets from `PDEBase.HamiltonJacobi.HopfLaxEnvelope`, for Example 2.27 and Corollary 2.37 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Example 2.27, first item (attainment)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 939–946):
For `H(p) = ½‖p‖²` (with Legendre transform `L(v) = ½‖v‖²`), bounded continuous `u₀`, and `t > 0`,
`hopfLax L u₀ x t` is the least element of `{‖x - y‖² / (2 t) + u₀(y) | y ∈ ℝⁿ}`. -/
theorem hopfLax_quadratic_isLeast {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ 2 / (2 * t) + u₀ y)
      (hopfLax (lagrangianOfHamiltonian (fun _ p => (1 / 2 : ℝ) * ‖p‖ ^ 2) 0) u₀ x t) := by
  sorry

/-- **Example 2.27, first item (formula)** (Tran, `chapter2-HJ.tex`, lines 939–946):
For `H(p) = ½‖p‖²`, bounded continuous `u₀`, and `t > 0`,
`hopfLax L u₀ x t = ⨅ y, (‖x - y‖² / (2 t) + u₀(y))`. -/
theorem hopfLax_quadratic_eq_iInf {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    hopfLax (lagrangianOfHamiltonian (fun _ p => (1 / 2 : ℝ) * ‖p‖ ^ 2) 0) u₀ x t =
      ⨅ y : EuclideanSpace ℝ (Fin n), (‖x - y‖ ^ 2 / (2 * t) + u₀ y) := by
  sorry

/-- **Corollary 2.37 (compact minimum attainment)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1442–1456):
for a compact nonempty `K ⊆ ℝⁿ`, continuous `u₀` on `K`, convex `L`, and `t > 0`, the minimum
`min_{y ∈ K} (t L((x - y)/t) + u₀(y))` is attained. -/
theorem hopfLax_compact_isLeast {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL_conv : ConvexOn ℝ Set.univ L)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ K)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (_ht : 0 < t) :
    IsLeast ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K)
      (sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K)) := by
  sorry

/-- **Corollary 2.37 (equality with singular-datum `WithTop ℝ` infimum)** (Tran, `chapter2-HJ.tex`,
lines 1442–1456):
for compact nonempty `K`, continuous `u₀` on `K`, convex `L`, and `t > 0`, the minimum over `K`
equals the global `WithTop ℝ` infimum with `u₀` replaced by `u₀^K` (`u₀` on `K`, `⊤` off `K`). -/
theorem hopfLax_compact_eq_iInf_withTop {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL_conv : ConvexOn ℝ Set.univ L)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ K)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ((sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K) : ℝ) : WithTop ℝ) =
      ⨅ y : EuclideanSpace ℝ (Fin n),
        ((t * L (t⁻¹ • (x - y)) : ℝ) : WithTop ℝ) +
          (open Classical in if y ∈ K then (u₀ y : WithTop ℝ) else ⊤) := by
  sorry

end PDEBase.HamiltonJacobi

end
