/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.QuadraticSupConvolution
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: the sup-convolution of a viscosity subsolution

Targets from `PDEBase.HamiltonJacobi.SupConvolutionSubsolution`, for Example F.3
(`appendix-sup-convolution.tex`, lines 115–144) of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications*. Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Metric AnalysisBase.Convex
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Example F.3, shifted equation `eq: HJ sup-conv 2`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `appendix-sup-convolution.tex`, lines 128–130):
If `u` is upper semicontinuous, `|u| ≤ M`, and `u` is a static viscosity subsolution of
`H(x, Du) ≤ 0` on `ℝⁿ`, then `u^ε` is a static viscosity subsolution of
`H(x + ε • Du^ε, Du^ε) ≤ 0` on `ℝⁿ`. -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_shift {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H (x + ε • p) p)
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  sorry

/-- **Example F.3, gradient bound** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 132–134):
If `u` is upper semicontinuous and `|u| ≤ M`, then `u^ε` is a static viscosity subsolution of
`‖Du^ε‖ - δ / ε ≤ 0` on `ℝⁿ`, where `δ = 2 * √(M * ε)`. -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_norm_le {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M) :
    IsStaticViscositySubsolution Set.univ (fun _ _ p => ‖p‖ - 2 * Real.sqrt (M * ε) / ε)
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  sorry

/-- **Example F.3, Lipschitz regularity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-sup-convolution.tex`, line 135):
If `u` is upper semicontinuous and `|u| ≤ M`, then `u^ε` is globally Lipschitz on `ℝⁿ` with
Lipschitz constant `δ / ε = 2 * √(M * ε) / ε`. -/
theorem lipschitzWith_quadraticSupConvolution {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M) :
    LipschitzWith ⟨2 * Real.sqrt (M * ε) / ε, by positivity⟩
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  sorry

/-- **Example F.3, perturbed Hamiltonian** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `appendix-sup-convolution.tex`, lines 136–143):
For continuous `H : ℝⁿ → ℝⁿ → ℝ`, upper semicontinuous `u` with `|u| ≤ M`, and `u` a static
viscosity subsolution of `H(x, Du) ≤ 0` on `ℝⁿ`, `u^ε` is a static viscosity subsolution of
`H̃(x, Du^ε) ≤ 0` on `ℝⁿ`, where `H̃(x, p) = inf { H(x + z, p) : ‖z‖ ≤ 2 √(M ε) }` (attained as a
minimum by continuity of `H` on the compact closed ball). -/
theorem quadraticSupConvolution_isStaticViscositySubsolution_min {n : ℕ} {ε M : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (husc : UpperSemicontinuous u) (hbound : ∀ y, |u y| ≤ M)
    (hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u) :
    IsStaticViscositySubsolution Set.univ
      (fun x _ p => sInf ((fun z => H (x + z) p) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt (M * ε))))
      (AnalysisBase.Convex.quadraticSupConvolution ε u) := by
  sorry

end PDEBase.HamiltonJacobi

end
