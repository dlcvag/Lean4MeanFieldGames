/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Challenge: the Itô integral on the class `W` has a continuous version

Target statement for `AnalysisBase.Stochastic.ItoIntegralWContinuousVersion`, from Øksendal,
*Stochastic Differential Equations*, Section 3.3, p. 35, after (3.3.1): "As before there exists a
t-continuous version of this integral", for the integral of a process of the class `W` (Definition
3.3.2), "as before" referring to Theorem 3.2.5 for the class `V`. The statement has the form of the
target `exists_continuousOn_itoIntegral` of Theorem 3.2.5: the Brownian motion has almost surely
continuous paths (the book's convention on p. 15), and the version has each value measurable and
every path continuous on `[0, T]`.

* `AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral on `W` has a continuous version** (Øksendal, Section 3.3, p. 35). For a real
Brownian motion `B` for `ℱ` with almost surely continuous paths and `f ∈ W(0, T)`, there is a
process `J` with each `J t` measurable and every path continuous on `[0, T]`, such that
`J t = ∫_0^t f dB` almost surely for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P 0 T) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegralW B ℱ P 0 t f := by
  sorry

end AnalysisBase.Stochastic
