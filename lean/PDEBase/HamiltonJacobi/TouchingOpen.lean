/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.FrechetTouching

/-!
# Touching a continuous function by `C¹` functions on an open set

Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.15
(`chapter1-HJ.tex`, lines 736–741): for `u` continuous on an open `Ω` and differentiable at
`x₀ ∈ Ω` there are `C¹` functions touching `u` strictly from above and from below at `x₀`, and their
gradients at `x₀` equal `Du(x₀)`. The whole-space version is
`exists_contDiff_one_touching_above` in `ViscosityBasics`.

## Main results

* `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above_of_isOpen`
* `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_strict_of_isOpen`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private lemma gradient_neg_fun {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gradient (fun y => -w y) x = -gradient w x := by
  simp [gradient, fderiv_fun_neg]

/-- **Touching strictly from above on an open set**: for `u` continuous on the open set `Ω` and
differentiable at `x₀ ∈ Ω`, there is a globally `C¹` function `ψ` with `ψ x₀ = u x₀`,
`∇ψ(x₀) = ∇u(x₀)` and `u < ψ` on a punctured neighbourhood of `x₀`. It comes from Theorem 1.8
(`mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`) with `p = ∇u(x₀)`, plus the quadratic
`‖x - x₀‖²` for strictness. -/
theorem exists_contDiff_one_touching_above_of_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hd : DifferentiableAt ℝ u x₀) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ ∧ ψ x₀ = u x₀ ∧
      gradient ψ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, u x < ψ x := by
  have hmem : gradient u x₀ ∈ AnalysisBase.Convex.frechetSuperdiff u x₀ := by
    rw [(AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd).1]
    exact Set.mem_singleton _
  obtain ⟨φ₀, hφ₀, hgrad, hmax⟩ :=
    (mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax hΩ hu hx₀ (gradient u x₀)).mp hmem
  refine ⟨fun x => φ₀ x + (u x₀ - φ₀ x₀) + ‖x - x₀‖ ^ 2, ?_, by simp, ?_, ?_⟩
  · have hq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact (hφ₀.add contDiff_const).add (hq.of_le (by simp))
  · have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
        ((hasFDerivAt_id x₀).sub (hasFDerivAt_const x₀ x₀)).congr_fderiv (by simp)
      convert h1.norm_sq using 1
      simp
    have h3 := ((hφ₀.differentiable one_ne_zero x₀).hasFDerivAt.add_const
      (u x₀ - φ₀ x₀)).add h2
    have hfd : fderiv ℝ (fun x => φ₀ x + (u x₀ - φ₀ x₀) + ‖x - x₀‖ ^ 2) x₀ = fderiv ℝ φ₀ x₀ := by
      have h3' := h3.fderiv
      rw [add_zero] at h3'
      exact h3'
    rw [← hgrad]
    simp [gradient, hfd]
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with x hx hne
    have hpos : 0 < ‖x - x₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hx' : u x - φ₀ x ≤ u x₀ - φ₀ x₀ := hx
    linarith


/-- **Touching strictly from above and below at a point of differentiability, on an open set**
(Tran, Lemma 1.15, `chapter1-HJ.tex`, lines 736–741).

Let `Ω ⊆ ℝⁿ` be open, `u` continuous on `Ω` and differentiable at `x₀ ∈ Ω`. Then there are `C¹`
functions `φ` and `ψ` on `ℝⁿ` (so also `C¹(Ω)`) with `φ x₀ = u x₀ = ψ x₀`,
`φ < u < ψ` on a punctured neighbourhood of `x₀`, and
`∇φ(x₀) = ∇u(x₀) = ∇ψ(x₀)`. -/
theorem exists_contDiff_one_touching_strict_of_isOpen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hd : DifferentiableAt ℝ u x₀) :
    (∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧ φ x₀ = u x₀ ∧
        gradient φ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, φ x < u x) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ ∧ ψ x₀ = u x₀ ∧
        gradient ψ x₀ = gradient u x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, u x < ψ x := by
  refine ⟨?_, exists_contDiff_one_touching_above_of_isOpen hΩ hu hx₀ hd⟩
  obtain ⟨w, hw, hw0, hwg, hwl⟩ :=
    exists_contDiff_one_touching_above_of_isOpen hΩ hu.neg hx₀ hd.neg
  refine ⟨fun x => -w x, hw.neg, by simp [hw0], ?_, ?_⟩
  · have h1 : gradient (-u) x₀ = -gradient u x₀ := gradient_neg_fun u x₀
    rw [gradient_neg_fun, hwg, h1]
    simp
  · filter_upwards [hwl] with x hx
    simp only [Pi.neg_apply] at hx ⊢
    linarith

end PDEBase.HamiltonJacobi

end
