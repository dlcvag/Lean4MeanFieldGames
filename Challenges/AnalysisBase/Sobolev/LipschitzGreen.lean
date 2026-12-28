/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Sobolev.LipschitzTrace
import AnalysisBase.Spec.Domains.OutwardNormal
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: integration by parts with traces on bounded Lipschitz domains

`Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary, `ν` an outward unit normal
(`IsOutwardNormal`), `dS = boundaryMeasure Ω`, `1 ≤ p, q ≤ ∞` conjugate exponents, and `T`, `S`
trace operators (`IsBoundaryTrace`) on `W^{1,p}(Ω)` and `W^{1,q}(Ω)`. Then
`∫_Ω (∂_i u) v = -∫_Ω u ∂_i v + ∫_{∂Ω} (T u) (S v) ν_i dS`.
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §4.3,
Theorem 4.6(ii), states the case of `v` of class `C¹`; Evans, *Partial Differential Equations*,
2nd ed., Appendix C.2, Theorem 2, the case of `u`, `v` of class `C¹`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

section Formula

variable (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
  (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
  {ν : Ambient (n + 1) → Ambient (n + 1)}
  (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)

include hb hΩ hν

/-- **Integration by parts with traces on a bounded Lipschitz domain**: for conjugate exponents
`1 ≤ p, q ≤ ∞`, trace operators `T`, `S`, an outward unit normal `ν`, `u ∈ W^{1,p}(Ω)` and
`v ∈ W^{1,q}(Ω)`, the three integrands are integrable and
`∫_Ω (∂_i u) v = -∫_Ω u ∂_i v + ∫_{∂Ω} (T u) (S v) ν_i dS`. -/
theorem integral_gradient_mul_value_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T)
    {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hS : IsBoundaryTrace Ω q S)
    (u : W1p volume Ω p) (v : W1p volume Ω q) (i : Fin (n + 1)) :
    Integrable (fun x => TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x)
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ∧
      Integrable (fun x => TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i)
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ∧
      Integrable (fun x => T u x * S v x * ν x i)
        (boundaryMeasure (Ω : Set (Ambient (n + 1)))) ∧
      ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
        -(∫ x in (Ω : Set (Ambient (n + 1))),
            TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
          ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  sorry

end Formula

end AnalysisBase.Sobolev
