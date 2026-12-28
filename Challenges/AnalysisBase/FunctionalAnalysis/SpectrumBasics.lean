/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: polynomial spectral mapping and spectra of isometries and unitaries

Spectral mapping for eigenvalues and spectra of continuous linear operators over `ℂ`, and the
eigenvalues and spectra of linear isometries and unitary operators (Brezis, Propositions 11.32 and
11.37).
-/

open Polynomial

namespace AnalysisBase.FunctionalAnalysis

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Polynomial spectral mapping for eigenvalues.** For a non-constant complex polynomial `Q`,
`EV(Q(T)) = Q(EV(T))` (Brezis, Proposition 11.32, equation (21)). -/
theorem eigenvalues_aeval_eq (T : E →L[ℂ] E) (Q : ℂ[X]) (hQ : 0 < Q.natDegree) :
    {μ : ℂ | ∃ x : E, x ≠ 0 ∧ aeval T Q x = μ • x} =
      (fun t => Q.eval t) '' {t : ℂ | ∃ x : E, x ≠ 0 ∧ T x = t • x} := by
  sorry

/-- **Polynomial spectral mapping for the spectrum.** For a continuous linear operator `T` on a
complex Banach space and any polynomial `Q ∈ ℂ[X]`, `σ(Q(T)) = Q(σ(T))` (Brezis, Proposition 11.32,
equation (22)). -/
theorem spectrum_aeval_eq [CompleteSpace E] (T : E →L[ℂ] E) (Q : ℂ[X]) :
    {μ : ℂ | ¬ Function.Bijective (aeval T Q - μ • (1 : E →L[ℂ] E))} =
      (fun t => Q.eval t) '' {t : ℂ | ¬ Function.Bijective (T - t • (1 : E →L[ℂ] E))} := by
  sorry

/-- **Eigenvalues of an isometry lie on the unit circle.** If `‖T u‖ = ‖u‖` for all `u`, every
eigenvalue of `T` has modulus `1` (Brezis, Proposition 11.37, first assertion). -/
theorem eigenvalues_subset_sphere_of_isometry {T : E →L[ℂ] E} (hT : ∀ u, ‖T u‖ = ‖u‖) :
    {μ : ℂ | ∃ x : E, x ≠ 0 ∧ T x = μ • x} ⊆ Metric.sphere (0 : ℂ) 1 := by
  sorry

/-- **Spectrum of a unitary operator lies on the unit circle.** If `T` is a surjective linear
isometry on a complex Banach space, `σ(T)` lies in the unit circle (Brezis, Proposition 11.37,
second assertion). -/
theorem spectrum_subset_sphere_of_unitary [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : ∀ u, ‖T u‖ = ‖u‖) (hs : Function.Surjective T) :
    {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E))} ⊆ Metric.sphere (0 : ℂ) 1 := by
  sorry

/-- **Spectrum of a non-surjective isometry is the closed unit disc.** If `T` is a non-surjective
linear isometry on a complex Banach space, `σ(T)` equals `Metric.closedBall 0 1` (Brezis,
Proposition 11.37, third assertion). -/
theorem spectrum_eq_closedBall_of_isometry [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : ∀ u, ‖T u‖ = ‖u‖) (hns : ¬ Function.Surjective T) :
    {μ : ℂ | ¬ Function.Bijective (T - μ • (1 : E →L[ℂ] E))} = Metric.closedBall (0 : ℂ) 1 := by
  sorry

end Spectrum

end AnalysisBase.FunctionalAnalysis
