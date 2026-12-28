/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Consistency of Riemann and Lebesgue Integrals and Lebesgue's Criterion

Independent challenge statements for `AnalysisBase.Lp.RiemannLebesgue`.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- Every function that is Riemann-integrable on a box `I` is bounded on the closed box
`Box.Icc I`. -/
theorem isBounded_image_Icc_of_boxIntegrable_riemann {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → E}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    Bornology.IsBounded (f '' BoxIntegral.Box.Icc I) := by
  sorry

/-- Every real-valued function that is Riemann-integrable on a box `I` is continuous within
`Box.Icc I` at almost every point of `Box.Icc I`. -/
theorem continuousWithinAt_ae_of_boxIntegrable_riemann {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    ∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc I),
      ContinuousWithinAt f (BoxIntegral.Box.Icc I) x := by
  sorry

/-- Box-level Lebesgue criterion: `f : (ι → ℝ) → ℝ` is Riemann-integrable on `I` if and only if
`f` is bounded on `Box.Icc I` and continuous within `Box.Icc I` almost everywhere on `Box.Icc I`. -/
theorem boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ} :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume ↔
      Bornology.IsBounded (f '' BoxIntegral.Box.Icc I) ∧
        ∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc I),
          ContinuousWithinAt f (BoxIntegral.Box.Icc I) x := by
  sorry

/-- Box-level consistency of Riemann and Lebesgue integrals: every Riemann-integrable function
`f : (ι → ℝ) → ℝ` on a box `I` is Lebesgue-integrable on `Box.Icc I` with the same integral. -/
theorem integrableOn_and_boxIntegral_eq_of_riemannIntegrable {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    IntegrableOn f (BoxIntegral.Box.Icc I) volume ∧
      BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume = ∫ x in BoxIntegral.Box.Icc I, f x := by
  sorry

/-- **Consistency of the Riemann and Lebesgue integrals**
(Friedman, Theorem 2.11.2, p. 62). -/
theorem integrableOn_and_integral_eq_of_riemannIntegrable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    IntegrableOn f (Icc a b) volume ∧
      BoxIntegral.integral ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
        BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
        BoxIntegral.BoxAdditiveMap.volume = ∫ x in Icc a b, f x := by
  sorry

/-- Unconditional characterization of Riemann integrability on `[a, b]` (`a < b`). -/
theorem riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} :
    BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume ↔
      Bornology.IsBounded (f '' Icc a b) ∧
        ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x := by
  sorry

/-- **Lebesgue's criterion for Riemann integrability**
(Friedman, Theorem 2.11.1, p. 62). -/
theorem riemannIntegrable_iff_continuousWithinAt_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hb : Bornology.IsBounded (f '' Icc a b)) :
    BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume ↔
      ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x := by
  sorry

end AnalysisBase.Lp
