/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.NormRpowIntegral

/-!
# Pairings of weakly convergent sequences in `Lᵖ`

* `AnalysisBase.Lp.tendsto_pairing_of_weak`: if `gₙ → v` weakly in `Lᵖ(μ; ℝ)` and `f ∈ Lᵠ` with
  `p, q` conjugate, then `∫ gₙ f → ∫ v f`.
* `AnalysisBase.Lp.tendsto_inner_pairing_of_weak`: the same for `Lᵖ(μ; EuclideanSpace ℝ (Fin d))`
  with the inner product.
* `AnalysisBase.Lp.norm_le_of_integral_le`: if `∫ ‖f‖ʳ ≤ B` then `‖f‖_{Lʳ} ≤ B^(1/r)`.

Weak convergence is stated as convergence of `ℓ (gₙ)` for every continuous linear functional `ℓ`.
The weak-limit statement for nonnegative functions is `AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto`.

Source: `Papers/GomesUcer2026/LimitTools.lean` (Diogo Gomes, Apache 2.0), moved into the library.
The norm bound is now derived from `AnalysisBase.Lp.eLpNorm_real_eq_integral_rpow`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnalysisBase.Lp

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- Scalar weak convergence in `Lᵖ` gives convergence of the pairing against `f ∈ Lᵠ`. -/
theorem tendsto_pairing_of_weak {g : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → ℝ} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, g n z * f z ∂μ) atTop (𝓝 (∫ z, v z * f z ∂μ)) := by
  set ℓ : StrongDual ℝ (Lp ℝ p μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (hf.toLp f) with hℓdef
  have hℓ : ∀ h : Lp ℝ p μ, ℓ h = ∫ z, h z * f z ∂μ := by
    intro h
    rw [hℓdef, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    simp [hz, mul_comm]
  simpa only [hℓ] using hweak ℓ

/-- Vector-valued version of `tendsto_pairing_of_weak`, with the Euclidean inner product. -/
theorem tendsto_inner_pairing_of_weak {d : ℕ} {g : ℕ → Lp (EuclideanSpace ℝ (Fin d)) p μ}
    {v : Lp (EuclideanSpace ℝ (Fin d)) p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ),
      Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, inner ℝ (g n z) (f z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (v z) (f z) ∂μ)) := by
  set ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ) :=
    (innerSL ℝ).lpPairing μ q p (hf.toLp f) with hℓdef
  have hℓ : ∀ h : Lp (EuclideanSpace ℝ (Fin d)) p μ, ℓ h = ∫ z, inner ℝ (h z) (f z) ∂μ := by
    intro h
    rw [hℓdef, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz]
    exact (real_inner_comm (f z) ((h : Ω → EuclideanSpace ℝ (Fin d)) z)).symm
  simpa only [hℓ] using hweak ℓ

/-- The `Lʳ` norm of `f ∈ L^{ofReal r}` is controlled by the integral of the `r`th power. -/
theorem norm_le_of_integral_le {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (f : Lp E (ENNReal.ofReal r) μ) {B : ℝ} (hB : (∫ z, ‖f z‖ ^ r ∂μ) ≤ B) :
    ‖f‖ ≤ B ^ (1 / r) := by
  rw [Lp.norm_def, eLpNorm_real_eq_integral_rpow hr (Lp.memLp f)]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hB (by positivity)

end

end AnalysisBase.Lp
