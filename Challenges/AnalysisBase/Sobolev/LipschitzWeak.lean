/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lipschitz Functions and Essentially Bounded Weak Derivatives

Target statements for `AnalysisBase.Sobolev.LipschitzWeak`:

* `AnalysisBase.Sobolev.lipschitz_weak_gradient`
* `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz`
* `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`
-/

open Set Function Filter MeasureTheory MeasureTheory.Measure Metric ContinuousLinearMap
open scoped Topology NNReal Convolution

namespace AnalysisBase.Sobolev

/-- **Evans–Gariepy, Theorem 4.5 (first half); Evans, §5.8.2, Theorem 4**:
An `L`-Lipschitz function `u : ℝⁿ → ℝ` is almost everywhere differentiable and locally
integrable, and its almost-everywhere classical gradient is locally integrable, bounded by `L`
almost everywhere in Euclidean norm, and is the weak gradient of `u`. -/
theorem lipschitz_weak_gradient {n : ℕ} {L : ℝ≥0} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith L u) :
    (∀ᵐ x ∂volume, DifferentiableAt ℝ u x) ∧
    LocallyIntegrable u volume ∧
    LocallyIntegrable
      (fun x => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u x (EuclideanSpace.single i 1)))
      volume ∧
    (∀ᵐ x ∂volume,
      ‖WithLp.toLp 2 (fun i : Fin n => fderiv ℝ u x (EuclideanSpace.single i 1))‖ ≤ (L : ℝ)) ∧
    ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
          -∫ x, fderiv ℝ u x (EuclideanSpace.single i 1) * φ x := by
  sorry

/-- **Evans–Gariepy, Theorem 4.5 (second half); Evans, §5.8.2, Theorem 4**:
If `u : ℝⁿ → ℝ` is locally integrable with locally integrable weak gradient `g : ℝⁿ → ℝⁿ`
satisfying `‖g x‖ ≤ L` almost everywhere (in Euclidean norm), then `u` agrees almost
everywhere with an `L`-Lipschitz function `v : ℝⁿ → ℝ`. -/
theorem bounded_weak_gradient_lipschitz {n : ℕ} {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hbdd : ∀ᵐ x ∂volume, ‖g x‖ ≤ (L : ℝ))
    (hweak : ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith L v ∧ u =ᵐ[volume] v := by
  sorry

/-- **Evans–Gariepy, Theorem 4.5 (local form); Evans, §5.8.2, Remark after Theorem 4**:
On an open set `U ⊆ ℝⁿ`, a function `u : ℝⁿ → ℝ` agrees almost everywhere on `U` with a
function locally Lipschitz on `U` if and only if `u` is locally integrable on `U` and admits a
weak gradient `g` on `U` that is locally integrable and locally essentially bounded on `U`. -/
theorem local_lipschitz_iff_local_bounded_weak_gradient {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LocallyLipschitzOn U v ∧ u =ᵐ[volume.restrict U] v) ↔
    LocallyIntegrableOn u U volume ∧
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        LocallyIntegrableOn g U volume ∧
        (∀ K ⊆ U, IsCompact K → ∃ L : ℝ≥0, ∀ᵐ x ∂volume.restrict K, ‖g x‖ ≤ (L : ℝ)) ∧
        ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
            ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x := by
  sorry

end AnalysisBase.Sobolev
