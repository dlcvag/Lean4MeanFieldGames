/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.IntegralFunctional
import AnalysisBase.Convex.IntegralFunctionalContinuousMap

/-!
# The conjugate of an integral functional on `C(K, E)`: the easy inequality

For `J(u) = ∫ j(x, u(x)) dμ` on `C(K, E)` and a functional `ℓ` represented by an integrable
density `ρ`, `ℓ(u) = ∫ ⟪ρ(x), u(x)⟫ dμ`, Fenchel–Young at each point gives
`J*(ℓ) ≤ ∫ j*(x, ρ(x)) dμ` (paper lines 1255–1262). The reverse inequality (Rockafellar's
interchange, which needs measurable selection and density of `C(K)` in `L¹(μ)`) and the exclusion
of singular parts are not proved here; see `docs/proposals/GR-CONVEX-1.md`.
-/

open MeasureTheory Filter Topology Set

namespace AnalysisBase.Convex

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **The easy half of the integral–conjugate interchange.** If `ℓ` is given by the density `ρ`,
then `J*(ℓ) ≤ ∫ j*(x, ρ x) dμ`, as an extended integral, for any such `ρ ∈ L¹(μ)`. -/
theorem conjugate_continuous_integral_le (μ : Measure K)
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, E)) (ρ : K → E) (hρ : Integrable ρ μ)
    (hℓ : ∀ u : C(K, E), ℓ u = ∫ x, inner ℝ (ρ x) (u x) ∂μ) :
    conjugate (fun u : C(K, E) => ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ ≤
      erealIntegral μ (fun x => conjugate (fun z => (j x z : EReal))
        (InnerProductSpace.toDual ℝ E (ρ x))) := by
  obtain ⟨hint, -⟩ := continuous_integral_continuousMap μ j hj hcont hbound
  refine iSup_le fun u => ?_
  have hinner : Integrable (fun x => inner ℝ (ρ x) (u x)) μ := by
    refine Integrable.mono' (hρ.norm.mul_const ‖u‖)
      (hρ.aestronglyMeasurable.inner u.continuous.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    calc ‖inner ℝ (ρ x) (u x)‖ ≤ ‖ρ x‖ * ‖u x‖ := norm_inner_le_norm _ _
      _ ≤ ‖ρ x‖ * ‖u‖ := by gcongr; exact u.norm_coe_le_norm x
  have hdiff : Integrable (fun x => inner ℝ (ρ x) (u x) - j x (u x)) μ := hinner.sub (hint u)
  have hval : ((ℓ u : ℝ) : EReal) - ((∫ x, j x (u x) ∂μ : ℝ) : EReal) =
      erealIntegral μ (fun x => ((inner ℝ (ρ x) (u x) - j x (u x) : ℝ) : EReal)) := by
    rw [erealIntegral_coe_eq _ hdiff, ← EReal.coe_sub, hℓ u, integral_sub hinner (hint u)]
  rw [hval]
  refine erealIntegral_mono_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [EReal.coe_sub]
  exact le_iSup (fun z => ((InnerProductSpace.toDual ℝ E (ρ x) z : ℝ) : EReal) -
    (j x z : EReal)) (u x)

end AnalysisBase.Convex
