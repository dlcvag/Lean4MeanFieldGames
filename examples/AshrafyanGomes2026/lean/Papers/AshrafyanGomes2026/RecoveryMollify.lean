/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.KernelMollify
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RecoveryConvolution

/-!
# Theorem 5.5, part (b), continued: the mollified function and its gradient

For `ψ ∈ W^{1,1}(Ω)` with weak gradient `(g₁, g₂)`, `ψₙ = molU Ω ψ n` (the mollification of the
zero extension) has `∂_xψₙ = molU Ω g₁ n` at every point whose `1/(n+1)`-ball lies in `Ω`; and
`ψₙ → ψ̃`, `molU Ω gⱼ n → g̃ⱼ` in `L¹(ℝ²)`. Hence on the support of a test function `φ`,
every expression `c₀ (ψₙ - ψ) + c₁ (∂_xψₙ - g₁) + c₂ (∂_yψₙ - g₂)` with bounded coefficients
supported in `supp φ` has `L¹` norm at most `C · E(n)`, where `E(n) → 0` (`coeff_bound`). This is
the paper's "first two follow from local `W^{1,1}` convergence" (line 1456).
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Pointwise

variable {Ω : Set (ℝ × ℝ)}

/-- The `L¹(ℝ²)` distance of `molU Ω u n` from the zero extension of `u`. -/
def mollErr (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, |molU Ω u n x - Ω.indicator u x|

theorem tendsto_L1_conv {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x, |(f ⋆[lsmul ℝ ℝ, volume] mol n) x - f x|) atTop (𝓝 0) := by
  obtain ⟨-, hmem, -, hlim⟩ := AnalysisBase.Sobolev.BoxSobolev.mollifier_tendsto_lp_of_haar
    (μ := volume) le_rfl ENNReal.one_ne_top mol_props.1 mol_props.2.1 mol_props.2.2.1
    mol_props.2.2.2 (memLp_one_iff_integrable.mpr hf)
  have e : ∀ n, ∫ x, |(f ⋆[lsmul ℝ ℝ, volume] mol n) x - f x| =
      (eLpNorm (fun x => ((mol n) ⋆[lsmul ℝ ℝ, volume] f) x - f x) 1 volume).toReal := by
    intro n
    have hm : AEStronglyMeasurable (fun x => ((mol n) ⋆[lsmul ℝ ℝ, volume] f) x - f x) volume :=
      (hmem n).aestronglyMeasurable.sub hf.1
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [AnalysisBase.Lp.convolution_lsmul_comm]
    exact hm
  simp_rw [e]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rwa [ENNReal.toReal_zero] at this

theorem tendsto_mollErr (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) :
    Tendsto (mollErr Ω u) atTop (𝓝 0) :=
  tendsto_L1_conv (hu.integrable_indicator hΩ.measurableSet)

theorem integrable_molU (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (n : ℕ) :
    Integrable (molU Ω u n) :=
  (hu.integrable_indicator hΩ.measurableSet).integrable_convolution (lsmul ℝ ℝ)
    ((mol_props.1 n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mol n))

/-- The partial derivatives of `molU Ω u n` are `molU Ω gⱼ n` where the ball lies in `Ω`. -/
theorem partials_molU (hΩ : IsOpen Ω) {u g₁ g₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (hg : HasWeakGrad Ω u g₁ g₂) {n : ℕ} {z : ℝ × ℝ}
    (hz : closedBall z (1 / ((n : ℝ) + 1)) ⊆ Ω) :
    dx (molU Ω u n) z = molU Ω g₁ n z ∧ dy (molU Ω u n) z = molU Ω g₂ n z := by
  have loc := (hu.integrable_indicator hΩ.measurableSet).locallyIntegrable
  have hm := mol_props.1 n
  have hc := hasCompactSupport_mol n
  have hd : Differentiable ℝ (mol n) := hm.differentiable (by simp)
  have hT := isTestFn_mol_reflect hz
  obtain ⟨e1, e2⟩ := hg _ hT
  constructor
  · rw [molU, dx_conv loc hm hc, conv_indicator_apply hΩ.measurableSet, molU,
      conv_indicator_apply hΩ.measurableSet]
    have : ∀ t, dx (fun s => mol n (z - s)) t = -dx (mol n) (z - t) := dx_comp_sub hd z
    calc ∫ t in Ω, u t * dx (mol n) (z - t)
        = -∫ t in Ω, u t * dx (fun s => mol n (z - s)) t := by
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun t => by simp only [this]; ring)
      _ = ∫ t in Ω, g₁ t * mol n (z - t) := by rw [e1, neg_neg]
  · rw [molU, dy_conv loc hm hc, conv_indicator_apply hΩ.measurableSet, molU,
      conv_indicator_apply hΩ.measurableSet]
    have : ∀ t, dy (fun s => mol n (z - s)) t = -dy (mol n) (z - t) := dy_comp_sub hd z
    calc ∫ t in Ω, u t * dy (mol n) (z - t)
        = -∫ t in Ω, u t * dy (fun s => mol n (z - s)) t := by
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun t => by simp only [this]; ring)
      _ = ∫ t in Ω, g₂ t * mol n (z - t) := by rw [e2, neg_neg]

/-- The `n` for which the `1/(n+1)`-neighbourhood of a compact `K ⊆ Ω` stays in `Ω`. -/
theorem exists_good (hΩ : IsOpen Ω) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn x hx => ?_⟩
  refine (closedBall_subset_cthickening hx _).trans ((cthickening_mono ?_ _).trans hsub)
  refine le_trans ?_ hN.le
  gcongr

/-- **Local `W^{1,1}` convergence** (the paper's first two choices, lines 1456–1462): a linear
expression in `(ψₙ - ψ, ∂ₓψₙ - g₁, ∂ᵧψₙ - g₂)` with bounded coefficients supported in the
compact support of a test function has small `L¹` norm. -/
theorem coeff_bound (hΩ : IsOpen Ω) {u g₁ g₂ φ c₀ c₁ c₂ : ℝ × ℝ → ℝ} {C : ℝ}
    (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    (hg : HasWeakGrad Ω u g₁ g₂) (hφ : IsTestFn Ω φ)
    (hc₀ : ∀ p, |c₀ p| ≤ C) (hc₁ : ∀ p, |c₁ p| ≤ C) (hc₂ : ∀ p, |c₂ p| ≤ C)
    (hv₀ : ∀ p, p ∉ tsupport φ → c₀ p = 0) (hv₁ : ∀ p, p ∉ tsupport φ → c₁ p = 0)
    (hv₂ : ∀ p, p ∉ tsupport φ → c₂ p = 0) {n : ℕ}
    (hn : ∀ x ∈ tsupport φ, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω) :
    ∫ p in Ω, |c₀ p * (molU Ω u n p - u p) + c₁ p * (dx (molU Ω u n) p - g₁ p) +
        c₂ p * (dy (molU Ω u n) p - g₂ p)| ≤
      C * (mollErr Ω u n + mollErr Ω g₁ n + mollErr Ω g₂ n) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc₀ 0)
  set B : ℝ × ℝ → ℝ := fun p => C * (|molU Ω u n p - Ω.indicator u p| +
    |molU Ω g₁ n p - Ω.indicator g₁ p| + |molU Ω g₂ n p - Ω.indicator g₂ p|) with hB
  have iu := (integrable_molU hΩ hu n).sub (hu.integrable_indicator hΩ.measurableSet)
  have i1 := (integrable_molU hΩ h₁ n).sub (h₁.integrable_indicator hΩ.measurableSet)
  have i2 := (integrable_molU hΩ h₂ n).sub (h₂.integrable_indicator hΩ.measurableSet)
  have hBi : Integrable B := ((iu.abs.add i1.abs).add i2.abs).const_mul C
  have hBint : ∫ p, B p = C * (mollErr Ω u n + mollErr Ω g₁ n + mollErr Ω g₂ n) := by
    simp only [hB, mollErr]
    have a0 : Integrable (fun p => |molU Ω u n p - Ω.indicator u p|) := iu.abs
    have a1 : Integrable (fun p => |molU Ω g₁ n p - Ω.indicator g₁ p|) := i1.abs
    have a2 : Integrable (fun p => |molU Ω g₂ n p - Ω.indicator g₂ p|) := i2.abs
    have a01 : Integrable (fun p => |molU Ω u n p - Ω.indicator u p| +
        |molU Ω g₁ n p - Ω.indicator g₁ p|) := a0.add a1
    rw [integral_const_mul, integral_add a01 a2, integral_add a0 a1]
  have hnn : ∀ p, 0 ≤ B p := fun p => by positivity
  calc ∫ p in Ω, |c₀ p * (molU Ω u n p - u p) + c₁ p * (dx (molU Ω u n) p - g₁ p) +
          c₂ p * (dy (molU Ω u n) p - g₂ p)|
      ≤ ∫ p in Ω, B p := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) hBi.integrableOn
          ((ae_restrict_mem hΩ.measurableSet).mono fun p hp => ?_)
        dsimp only
        by_cases hpK : p ∈ tsupport φ
        · obtain ⟨e1, e2⟩ := partials_molU hΩ hu hg (hn p hpK)
          rw [e1, e2]
          simp only [hB, Set.indicator_of_mem hp]
          have a0 := mul_le_mul_of_nonneg_right (hc₀ p) (abs_nonneg (molU Ω u n p - u p))
          have a1 := mul_le_mul_of_nonneg_right (hc₁ p) (abs_nonneg (molU Ω g₁ n p - g₁ p))
          have a2 := mul_le_mul_of_nonneg_right (hc₂ p) (abs_nonneg (molU Ω g₂ n p - g₂ p))
          have t := abs_add_three (c₀ p * (molU Ω u n p - u p))
            (c₁ p * (molU Ω g₁ n p - g₁ p)) (c₂ p * (molU Ω g₂ n p - g₂ p))
          simp only [abs_mul] at t
          nlinarith [t, a0, a1, a2]
        · rw [hv₀ p hpK, hv₁ p hpK, hv₂ p hpK]
          simpa using hnn p
    _ ≤ ∫ p, B p := setIntegral_le_integral hBi (ae_of_all _ hnn)
    _ = _ := hBint

end Relaxed

end CrowdCollision
