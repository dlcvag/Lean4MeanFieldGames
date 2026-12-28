/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Lyapunov's interpolation inequality

This module proves Lyapunov's `L^p` interpolation inequality (log-convexity of `1 / p ↦ log ‖f‖_p`)
on an arbitrary measure space for all nonzero exponents in `(0, ∞]`, including `∞`.

## Main results

* `AnalysisBase.Lp.eLpNorm_lyapunov`: for `p₀, p₁ ∈ (0, ∞]`, `θ ∈ [0, 1]`, and
  `p_θ⁻¹ = (1 - θ) p₀⁻¹ + θ p₁⁻¹` in `ℝ≥0∞`, any a.e. strongly measurable function `f` satisfies
  `eLpNorm f p_θ μ ≤ eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Lyapunov's inequality**, for nonzero exponents including `∞`. With
`1 / p_θ = (1 - θ) / p₀ + θ / p₁`, the `L^{p_θ}` norm is at most
`‖f‖_{p₀} ^ (1 - θ) * ‖f‖_{p₁} ^ θ`. -/
theorem eLpNorm_lyapunov {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] {p₀ p₁ p_θ : ℝ≥0∞} {f : α → F}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : p_θ⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p_θ μ ≤ eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ := by
  rcases hθ.eq_or_lt with hθ0 | hθ_pos
  · subst hθ0
    have hp_eq : p_θ = p₀ := inv_inj.mp (by simpa using hp_rel)
    simp [hp_eq]
  rcases hθ_le.eq_or_lt with rfl | hθ_lt
  · have hp_eq : p_θ = p₁ := inv_inj.mp (by simpa using hp_rel)
    simp [hp_eq]
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 - θ)
  let c₁ : ℝ≥0∞ := ENNReal.ofReal θ
  have hc₀_zero : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr h1θ_pos).ne'
  have hc₀_top : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc₁_zero : c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ_pos).ne'
  have hc₁_top : c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have : ENNReal.HolderTriple (p₀ / c₀) (p₁ / c₁) p_θ :=
    ⟨by rw [ENNReal.inv_div (Or.inl hc₀_top) (Or.inr hp₀),
        ENNReal.inv_div (Or.inl hc₁_top) (Or.inr hp₁),
        div_eq_mul_inv, div_eq_mul_inv, ← hp_rel]⟩
  have hg₀ : AEStronglyMeasurable (fun x => ‖f x‖ₑ ^ (1 - θ)) μ :=
    (hf.enorm.pow_const (1 - θ)).aestronglyMeasurable
  have hg₁ : AEStronglyMeasurable (fun x => ‖f x‖ₑ ^ θ) μ :=
    (hf.enorm.pow_const θ).aestronglyMeasurable
  have hdecomp : (fun x => ‖f x‖ₑ) =
      (fun x => ‖f x‖ₑ ^ (1 - θ)) * (fun x => ‖f x‖ₑ ^ θ) := by
    ext x
    simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ h1θ_pos.le hθ_pos.le,
      sub_add_cancel, ENNReal.rpow_one]
  calc eLpNorm f p_θ μ
      = eLpNorm (fun x => ‖f x‖ₑ) p_θ μ := (eLpNorm_enorm f hf).symm
    _ = eLpNorm ((fun x => ‖f x‖ₑ ^ (1 - θ)) * (fun x => ‖f x‖ₑ ^ θ)) p_θ μ := by
        rw [← hdecomp]
    _ ≤ eLpNorm (fun x => ‖f x‖ₑ ^ (1 - θ)) (p₀ / c₀) μ *
          eLpNorm (fun x => ‖f x‖ₑ ^ θ) (p₁ / c₁) μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := p₀ / c₀) (q := p₁ / c₁) hg₀ hg₁
    _ = eLpNorm f p₀ μ ^ (1 - θ) * eLpNorm f p₁ μ ^ θ := by
        rw [eLpNorm_enorm_rpow f hf h1θ_pos, eLpNorm_enorm_rpow f hf hθ_pos,
          ENNReal.div_mul_cancel hc₀_zero hc₀_top, ENNReal.div_mul_cancel hc₁_zero hc₁_top]

end AnalysisBase.Lp
