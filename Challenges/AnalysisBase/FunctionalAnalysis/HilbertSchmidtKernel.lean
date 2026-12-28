/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Hilbert–Schmidt Integral Operators (Unblocked Subset)

Target statements from `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel` that depend only on
Mathlib. The remaining theorems in `HilbertSchmidtKernel` and all theorems in
`HilbertSchmidtExpansion` depend on `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator`,
which currently lives outside `Spec/` and `Interface/`.
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter Set

/-- For a square-integrable kernel `K ∈ L²(μ × ν)` and any `f ∈ L²(ν)`, the section
`y ↦ K (x, y) * f y` is `ν`-integrable for `μ`-almost every `x : X`. -/
theorem hilbertSchmidtOperator_integrable_ae
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → 𝕜) (hK : MemLp K 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) * (f : Y → 𝕜) y) ν := by
  sorry

/-- If `K ∈ L²(μ × ν)` on `σ`-finite measure spaces, then the conjugate-transposed kernel
`(y, x) ↦ conj (K (x, y))` belongs to `L²(ν × μ)`. -/
theorem memLp_conj_swap
    {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → 𝕜} (hK : MemLp K 2 (μ.prod ν)) :
    MemLp (fun p : Y × X => conj (K p.swap)) 2 (ν.prod μ) := by
  sorry

end AnalysisBase.FunctionalAnalysis
