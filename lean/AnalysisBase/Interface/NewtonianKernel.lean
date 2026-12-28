/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Newtonian kernels: interface to TauCeti for `AnalysisBase`

Thin interface layer re-exporting, in `AnalysisBase.Newtonian`, the facts about the Newtonian
kernel of `-Δ` that `AnalysisBase` needs: the Euclidean kernel `newtonianKernel n` (a fundamental
solution of `-Δ` for `3 ≤ n`) and the planar logarithmic kernel `planarNewtonianKernel` on `ℂ`
(`n = 2`); see L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1, Theorem 1.
`PDEBase` has its own interface file for the same upstream results, which `AnalysisBase` cannot
import.

## Main declarations

* `AnalysisBase.Newtonian.locallyIntegrable_newtonianKernel`,
  `AnalysisBase.Newtonian.locallyIntegrable_planarNewtonianKernel`: the kernel is locally
  integrable.
* `AnalysisBase.Newtonian.locallyIntegrable_fderiv_newtonianKernel`,
  `AnalysisBase.Newtonian.locallyIntegrable_fderiv_planarNewtonianKernel`: the gradient of the
  kernel is locally integrable.
* `AnalysisBase.Newtonian.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul`,
  `AnalysisBase.Newtonian.integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul`:
  integration by parts across the pole.
* `AnalysisBase.Newtonian.contDiff_newtonianKernel_convolution`,
  `AnalysisBase.Newtonian.laplacian_newtonianKernel_convolution` and the planar analogues:
  regularity of the Newtonian potential of a compactly supported source and `-Δ(K ⋆ f) = f`.
-/

open MeasureTheory
open scoped Convolution Laplacian

namespace AnalysisBase.Newtonian

noncomputable section

/-- **Euclidean Newtonian kernel** (upstream `TauCeti.newtonianKernel`): the fundamental solution
of `-Δ` on `ℝⁿ` for `3 ≤ n`. -/
abbrev newtonianKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.newtonianKernel n x

/-- **Planar Newtonian kernel** (upstream `TauCeti.planarNewtonianKernel`):
`-(2π)⁻¹ log ‖z‖` on `ℂ`, the fundamental solution of `-Δ` for `n = 2`. -/
abbrev planarNewtonianKernel (z : ℂ) : ℝ :=
  TauCeti.planarNewtonianKernel z

/-- The Euclidean Newtonian kernel is locally integrable (upstream
`TauCeti.locallyIntegrable_newtonianKernel`). -/
theorem locallyIntegrable_newtonianKernel (n : ℕ) : LocallyIntegrable (newtonianKernel n) :=
  TauCeti.locallyIntegrable_newtonianKernel n

/-- The planar Newtonian kernel is locally integrable (upstream
`TauCeti.locallyIntegrable_planarNewtonianKernel`). -/
theorem locallyIntegrable_planarNewtonianKernel : LocallyIntegrable planarNewtonianKernel :=
  TauCeti.locallyIntegrable_planarNewtonianKernel

/-- The gradient of the Euclidean Newtonian kernel is locally integrable (upstream
`TauCeti.locallyIntegrable_fderiv_newtonianKernel`). -/
theorem locallyIntegrable_fderiv_newtonianKernel (n : ℕ) :
    LocallyIntegrable (fun x => fderiv ℝ (newtonianKernel n) x) :=
  TauCeti.locallyIntegrable_fderiv_newtonianKernel n

/-- The gradient of the planar Newtonian kernel is locally integrable (upstream
`TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel`). -/
theorem locallyIntegrable_fderiv_planarNewtonianKernel :
    LocallyIntegrable (fderiv ℝ planarNewtonianKernel) :=
  TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel

/-- Integration by parts against the Euclidean Newtonian kernel (upstream
`TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul`): for `3 ≤ n` and `g` of class
`C¹` with compact support, `∫ G ∂ᵥg = -∫ (∂ᵥG) g`. -/
theorem integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul {n : ℕ} (hn : 3 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, newtonianKernel n x * fderiv ℝ g x v =
      -∫ x, fderiv ℝ (newtonianKernel n) x v * g x :=
  TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hn hg hc v

/-- Integration by parts against the planar Newtonian kernel (upstream
`TauCeti.integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul`). -/
theorem integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul {g : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : ℂ) :
    ∫ z, planarNewtonianKernel z * fderiv ℝ g z v =
      -∫ z, fderiv ℝ planarNewtonianKernel z v * g z :=
  TauCeti.integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg hc v

/-- Regularity of the Euclidean Newtonian potential (upstream
`TauCeti.contDiff_newtonianKernel_convolution`). -/
theorem contDiff_newtonianKernel_convolution {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ∞} (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (newtonianKernel n ⋆ f) :=
  TauCeti.contDiff_newtonianKernel_convolution hf hc

/-- The Euclidean Newtonian potential solves `-Δ(G ⋆ f) = f` for `3 ≤ n` (upstream
`TauCeti.laplacian_newtonianKernel_convolution`). -/
theorem laplacian_newtonianKernel_convolution {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 3 ≤ n) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (newtonianKernel n ⋆ f) = -f :=
  TauCeti.laplacian_newtonianKernel_convolution hn hf hc

/-- Regularity of the planar Newtonian potential (upstream
`TauCeti.contDiff_planarNewtonianKernel_convolution`). -/
theorem contDiff_planarNewtonianKernel_convolution {f : ℂ → ℝ} {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) : ContDiff ℝ k (planarNewtonianKernel ⋆ f) :=
  TauCeti.contDiff_planarNewtonianKernel_convolution hf hc

/-- The planar Newtonian potential solves `-Δ(G ⋆ f) = f` (upstream
`TauCeti.laplacian_planarNewtonianKernel_convolution`). -/
theorem laplacian_planarNewtonianKernel_convolution {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Δ (planarNewtonianKernel ⋆ f) = -f :=
  TauCeti.laplacian_planarNewtonianKernel_convolution hf hc

end

end AnalysisBase.Newtonian
