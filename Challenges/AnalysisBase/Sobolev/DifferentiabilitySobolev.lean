/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: almost everywhere differentiability of `W^{1,p}` functions for `p > n`
(Evans–Gariepy, Theorem 6.5)
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev

/-- **Theorem 6.5 on an open set** (Evans–Gariepy, Section 6.2, p. 265). For `n < p ≤ ∞` and
`u ∈ W^{1,p}(Ω)`, the precise representative of `u` (its continuous version) is Fréchet
differentiable at almost every point `x` of `Ω`, with derivative `⟪·, ∇u x⟫` given by the weak
gradient. -/
theorem w1p_ae_hasFDerivAt_preciseRepresentative {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hp : (n : ℝ≥0∞) < p) (u : W1p volume Ω p) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      HasFDerivAt (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u))
        (innerSL ℝ (TauCeti.W1p.gradient u x)) x := by
  sorry

/-- **Theorem 6.5** (Evans–Gariepy, Section 6.2, p. 265). Let `f` be locally in `W^{1,p}(ℝⁿ)`,
`n < p ≤ ∞`, with weak gradient `g`: every point has an open neighbourhood `U` and an element `w`
of `W^{1,p}(U)` whose value is `f` and whose gradient is `g` almost everywhere on `U`. Then `f` has
a continuous version `f'` which is Fréchet differentiable almost everywhere, with derivative
`⟪·, g x⟫` at almost every `x`. -/
theorem exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hloc : ∀ x, ∃ U : Opens (EuclideanSpace ℝ (Fin n)), x ∈ U ∧ ∃ w : W1p volume U p,
      ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f ∧
        ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] g) :
    ∃ f' : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f' ∧ f' =ᵐ[volume] f ∧
      ∀ᵐ x, HasFDerivAt f' (innerSL ℝ (g x)) x := by
  sorry

end AnalysisBase.Sobolev
