/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Holder

/-!
# Challenge: the refined product bound in `C^{0,α}`

Targets from `AnalysisBase.Holder.ParabolicInterpolation`: the `C^{0,α}` norm of a product
`B(a, h)` is at most `‖B‖ (‖a‖_∞ ‖h‖_{0,α} + [a]_α ‖h‖_∞)`, so that only the supremum norm of
the coefficient `a` multiplies the full norm of `h`. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

/-- **Refined bilinear product bound in `C^{0,α}`.** For a continuous bilinear map `B`,
`‖B(a, h)‖_{0,α} ≤ ‖B‖ (‖a‖_∞ ‖h‖_{0,α} + [a]_α ‖h‖_∞)`. -/
theorem norm_holderSpace_compBilinear_refined_le {α : ℝ≥0} {X G₁ G₂ G₃ : Type*} [MetricSpace X]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (a : HolderSpace α X G₁) (h : HolderSpace α X G₂) :
    ‖holderSpace_compBilinear B a h‖ ≤
      ‖B‖ * (‖holderSpace_toBCF a‖ * ‖h‖ +
        (nnHolderNorm α (a : X → G₁) : ℝ) * ‖holderSpace_toBCF h‖) := by
  sorry

/-- **Refined scalar product bound in `C^{0,α}`.**
`‖a h‖_{0,α} ≤ ‖a‖_∞ ‖h‖_{0,α} + [a]_α ‖h‖_∞` for a real-valued `a`. -/
theorem norm_holderSpace_smul_refined_le {α : ℝ≥0} {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : HolderSpace α X ℝ) (h : HolderSpace α X F) :
    ‖holderSpace_compBilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) a h‖ ≤
      ‖holderSpace_toBCF a‖ * ‖h‖ + (nnHolderNorm α (a : X → ℝ) : ℝ) * ‖holderSpace_toBCF h‖ := by
  sorry

end

end AnalysisBase.Holder
