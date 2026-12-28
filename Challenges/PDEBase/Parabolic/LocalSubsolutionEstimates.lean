/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Local estimates for nonnegative subsolutions of the heat equation

Targets for `PDEBase.Parabolic.LocalSubsolutionEstimates`: the localized mean-value inequality for
nonnegative subsolutions `∂ₜ w - d Δ w ≤ 0` of the heat equation on a cylinder, with an optional
downward jump in time.
-/

open MeasureTheory Set Metric

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- **Localized parabolic mean-value inequality.** Let `n ≥ 1`, `d > 0`, `r > 0`, `ρ > 0`. There is
`C > 0` such that, for every centre `x₀`, time `t₀` and splitting time `t_s ∈ [t₀ - ρ, t₀]`:
if `wL` on `closedBall x₀ r × [t₀ - ρ, t_s]` and `wR` on `closedBall x₀ r × [t_s, t₀]` are
nonnegative and continuous, `C²` in space on the open ball, with continuous time derivatives
`wtL`, `wtR` on the open time interval and `∂ₜ w - d Δ w ≤ 0` in the open ball, and if
`wR(·, t_s) ≤ wL(·, t_s)` on the closed ball (a downward jump is allowed), then
`wR(x₀, t₀) ≤ C (∫_{t₀-ρ}^{t_s} ∫_{B_r} wL + ∫_{t_s}^{t₀} ∫_{B_r} wR)`. -/
theorem parabolic_mean_value_inequality {n : ℕ} (hn : 0 < n) {d r ρ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t_s : ℝ), t_s ∈ Icc (t₀ - ρ) t₀ →
      ∀ (wL wR wtL wtR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        ContinuousOn (Function.uncurry wL) (closedBall x₀ r ×ˢ Icc (t₀ - ρ) t_s) →
        ContinuousOn (Function.uncurry wR) (closedBall x₀ r ×ˢ Icc t_s t₀) →
        (∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - ρ) t_s, 0 ≤ wL y t) →
        (∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc t_s t₀, 0 ≤ wR y t) →
        (∀ t ∈ Icc (t₀ - ρ) t_s, ContDiffOn ℝ 2 (fun y => wL y t) (ball x₀ r)) →
        (∀ t ∈ Icc t_s t₀, ContDiffOn ℝ 2 (fun y => wR y t) (ball x₀ r)) →
        ContinuousOn (Function.uncurry wtL) (closedBall x₀ r ×ˢ Icc (t₀ - ρ) t_s) →
        ContinuousOn (Function.uncurry wtR) (closedBall x₀ r ×ˢ Icc t_s t₀) →
        (∀ y ∈ closedBall x₀ r, ∀ t ∈ Ioo (t₀ - ρ) t_s, HasDerivAt (wL y) (wtL y t) t) →
        (∀ y ∈ closedBall x₀ r, ∀ t ∈ Ioo t_s t₀, HasDerivAt (wR y) (wtR y t) t) →
        (∀ y ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - ρ) t_s,
          wtL y t - d * Laplacian.laplacian (fun z => wL z t) y ≤ 0) →
        (∀ y ∈ ball x₀ r, ∀ t ∈ Ioo t_s t₀,
          wtR y t - d * Laplacian.laplacian (fun z => wR z t) y ≤ 0) →
        (∀ y ∈ closedBall x₀ r, wR y t_s ≤ wL y t_s) →
        wR x₀ t₀ ≤
          C * ((∫ s in (t₀ - ρ)..t_s, ∫ y in closedBall x₀ r, wL y s) +
            (∫ s in t_s..t₀, ∫ y in closedBall x₀ r, wR y s)) := by
  sorry

/-- **Density drop (weak-Harnack type).** Let `n ≥ 1` and `A = (15/16)² / (n d)`. There is
`θ ∈ (0, 1]`, depending only on `n`, such that the following holds for all `d, R > 0`, `C, M ≥ 0`
and `τ₀ - τ_lo = A R²`. Let `f` be continuous on `closedBall x₀ R × [τ_lo, τ₀]`, `C²` in space
with continuous first and second spatial derivatives, piecewise `C¹` in time with a single possible
corner at time `0` (one-sided time derivatives `ftL` on `[τ_lo, min 0 τ₀]` and `ftR` on
`[max 0 τ_lo, τ₀]`), with `∂_τ f - d Δ f ≤ C` where `f > 0`, and `f ≤ M`. If `f ≤ 0` on a
measurable `E ⊆ ball x₀ (R/32)` filling at least half of that ball at time `τ_lo`, then
`f ≤ (1 - θ) M + C A R²` on `closedBall x₀ (R/4) × [τ₀ - A R²/8, τ₀]`. -/
theorem parabolic_density_drop {n : ℕ} (hn : 0 < n) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {d R C M τ_lo τ₀ A : ℝ}, 0 < d → 0 < R → 0 ≤ C → 0 ≤ M →
        A = (15 / 16 : ℝ) ^ 2 / ((n : ℝ) * d) → τ₀ - τ_lo = A * R ^ 2 →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (f ftL ftR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        ContinuousOn (Function.uncurry f) (closedBall x₀ R ×ˢ Icc τ_lo τ₀) →
        (∀ τ ∈ Icc τ_lo τ₀, ContDiff ℝ 2 (fun x => f x τ)) →
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fun y => f y p.2) p.1)
          (closedBall x₀ R ×ˢ Icc τ_lo τ₀) →
        ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fderiv ℝ (fun y => f y p.2)) p.1)
          (closedBall x₀ R ×ˢ Icc τ_lo τ₀) →
        ContinuousOn (Function.uncurry ftL) (closedBall x₀ R ×ˢ Icc τ_lo (min 0 τ₀)) →
        ContinuousOn (Function.uncurry ftR) (closedBall x₀ R ×ˢ Icc (max 0 τ_lo) τ₀) →
        (∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀),
          HasDerivAt (f x) (ftL x τ) τ) →
        (∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀,
          HasDerivAt (f x) (ftR x τ) τ) →
        (∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀),
          0 < f x τ → ftL x τ - d * Laplacian.laplacian (fun y => f y τ) x ≤ C) →
        (∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀,
          0 < f x τ → ftR x τ - d * Laplacian.laplacian (fun y => f y τ) x ≤ C) →
        (∀ y ∈ closedBall x₀ R, ∀ τ ∈ Icc τ_lo τ₀, f y τ ≤ M) →
        ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → E ⊆ ball x₀ (R / 32) →
          volume (ball x₀ (R / 32)) ≤ 2 * volume E → (∀ y ∈ E, f y τ_lo ≤ 0) →
          ∀ x ∈ closedBall x₀ (R / 4), ∀ τ ∈ Icc (τ₀ - A * R ^ 2 / 8) τ₀,
            f x τ ≤ (1 - θ) * M + C * (A * R ^ 2) := by
  sorry

/-- **Uniform-radius pair bound.** Let `n ≥ 1`, `d, R₀, η > 0`, `C, M₀ ≥ 0` and
`A = (15/16)² / (n d)`.
There is `r ∈ (0, R₀]` such that for every centre `x₀` and time `τ₀` and every pair `f₁, f₂` of
functions with the regularity and subsolution property of `parabolic_density_drop` on
`closedBall x₀ R₀ × [τ₀ - A R₀², τ₀]`, both bounded above by `M₀` with `min f₁ f₂ ≤ 0`, one of
`f₁, f₂` is at most `η` on `closedBall x₀ r × [τ₀ - A r², τ₀]`. -/
theorem parabolic_uniform_radius_pair_bound {n : ℕ} (hn : 0 < n)
    {d R₀ C M₀ η A : ℝ} (hd : 0 < d) (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hη : 0 < η)
    (hA : A = (15 / 16 : ℝ) ^ 2 / ((n : ℝ) * d)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ)
          (f₁ ft₁L ft₁R f₂ ft₂L ft₂R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        ContinuousOn (Function.uncurry f₁) (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        (∀ τ ∈ Icc (τ₀ - A * R₀ ^ 2) τ₀, ContDiff ℝ 2 (fun x => f₁ x τ)) →
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fun y => f₁ y p.2) p.1)
          (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fderiv ℝ (fun y => f₁ y p.2)) p.1)
          (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        ContinuousOn (Function.uncurry ft₁L) (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) (min 0 τ₀))
            →
        ContinuousOn (Function.uncurry ft₁R) (closedBall x₀ R₀ ×ˢ Icc (max 0 (τ₀ - A * R₀ ^ 2)) τ₀)
            →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
          HasDerivAt (f₁ x) (ft₁L x τ) τ) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
          HasDerivAt (f₁ x) (ft₁R x τ) τ) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
          0 < f₁ x τ → ft₁L x τ - d * Laplacian.laplacian (fun y => f₁ y τ) x ≤ C) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
          0 < f₁ x τ → ft₁R x τ - d * Laplacian.laplacian (fun y => f₁ y τ) x ≤ C) →
        ContinuousOn (Function.uncurry f₂) (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        (∀ τ ∈ Icc (τ₀ - A * R₀ ^ 2) τ₀, ContDiff ℝ 2 (fun x => f₂ x τ)) →
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fun y => f₂ y p.2) p.1)
          (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fderiv ℝ (fun y => f₂ y p.2)) p.1)
          (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) τ₀) →
        ContinuousOn (Function.uncurry ft₂L) (closedBall x₀ R₀ ×ˢ Icc (τ₀ - A * R₀ ^ 2) (min 0 τ₀))
            →
        ContinuousOn (Function.uncurry ft₂R) (closedBall x₀ R₀ ×ˢ Icc (max 0 (τ₀ - A * R₀ ^ 2)) τ₀)
            →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
          HasDerivAt (f₂ x) (ft₂L x τ) τ) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
          HasDerivAt (f₂ x) (ft₂R x τ) τ) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
          0 < f₂ x τ → ft₂L x τ - d * Laplacian.laplacian (fun y => f₂ y τ) x ≤ C) →
        (∀ x ∈ closedBall x₀ R₀, ∀ τ ∈ Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
          0 < f₂ x τ → ft₂R x τ - d * Laplacian.laplacian (fun y => f₂ y τ) x ≤ C) →
        (∀ y ∈ closedBall x₀ R₀, ∀ τ ∈ Icc (τ₀ - A * R₀ ^ 2) τ₀,
          f₁ y τ ≤ M₀ ∧ f₂ y τ ≤ M₀ ∧ min (f₁ y τ) (f₂ y τ) ≤ 0) →
        ((∀ x ∈ closedBall x₀ r, ∀ τ ∈ Icc (τ₀ - A * r ^ 2) τ₀, f₁ x τ ≤ η) ∨
          (∀ x ∈ closedBall x₀ r, ∀ τ ∈ Icc (τ₀ - A * r ^ 2) τ₀, f₂ x τ ≤ η)) := by
  sorry

end PDEBase.Parabolic.LocalSubsolutionEstimates
