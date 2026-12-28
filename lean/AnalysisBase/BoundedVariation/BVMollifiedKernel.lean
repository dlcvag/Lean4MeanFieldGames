/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityGoodPoints
import AnalysisBase.BoundedVariation.BVMollifiedDerivative

/-!
# The kernel estimate in the proof of Theorem 6.1

Evans–Gariepy, revised edition, proof of Theorem 6.1, Step 3 (p. 259): the chain of inequalities
from `|g_ε(s)| / s^{n+1}` to `C`, namely
`∫_{B(ρ)} ∫ η_ε(z - y) d‖Df‖(y) dz ≤ C min(ρⁿ, εⁿ) ε⁻ⁿ ‖Df‖(B(ρ + ε))`.

For a measure `μ`, a kernel `η` and a point `z`, `kernelMass η μ z = ∫ η(z - y) dμ(y)` in `[0, ∞]`.

## Main results

* `norm_fderiv_convolution_le`: `|D (f ⋆ η)(z) w| ≤ |w| kernelMass η μ z`.
* `lintegral_kernelMass_le`: `∫_{B(x,ρ)} kernelMass η μ ≤ B ℒⁿ(B(ρ) ∩ B(ε)) μ(B(x, ρ + ε))`
  for a kernel bounded by `B` and vanishing outside `B(0, ε)`.
* `lintegral_kernelMass_le_of_mass_le`: if `μ(B(x,t)) ≤ A ℒⁿ(B(x,t))` for `t ≤ ρ₀`, then
  `∫_{B(x,ρ)} kernelMass ≤ 4ⁿ A ℒⁿ(B(x,ρ))` for `ρ + ε ≤ ρ₀`. This is the last line of the printed
  display, and the place where `‖Df‖(B(r)) ≤ C rⁿ` is used.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

/-- `∫ η(z - y) dμ(y)` in `[0, ∞]`. -/
noncomputable def kernelMass (η : E d → ℝ) (μ : Measure (E d)) (z : E d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (η (z - y)) ∂μ

/-- `|D (f ⋆ η)(z) w| ≤ |w| ∫ η(z - y) dμ(y)`, as `|σ| = 1`. -/
theorem BVDecomp.enorm_fderiv_convolution_le (h : BVDecomp f μ σ g N) {η : E d → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη0 : ∀ t, 0 ≤ η t) (z w : E d) :
    ‖fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) z w‖ₑ ≤
      ‖w‖ₑ * kernelMass η μ z := by
  rw [h.fderiv_convolution_eq hη hηc z w]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  unfold kernelMass
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h.hσ] with y hy
  have h1 : ‖inner ℝ w (σ y)‖ₑ ≤ ‖w‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans (by rw [hy, mul_one]))
  rw [enorm_mul, Real.enorm_eq_ofReal (hη0 _), mul_comm]
  gcongr

/-- **The kernel estimate** (Evans–Gariepy, p. 259): for a continuous kernel `η` bounded by `B`
and vanishing outside the ball of radius `ε`,
`∫_{B(x,ρ)} ∫ η(z - y) dμ(y) dz ≤ B ℒⁿ(B(ρ) ∩ B(ε)) μ(B(x, ρ + ε))`, with the intersection
bounded by the smaller of the two volumes. -/
theorem lintegral_kernelMass_le (hμ : IsFiniteMeasureOnCompacts μ) {η : E d → ℝ}
    (hη : Continuous η) {ε : ℝ} (hηε : ∀ t : E d, ε ≤ ‖t‖ → η t = 0) {B : ℝ≥0∞}
    (hB : ∀ t, ENNReal.ofReal (η t) ≤ B) (x : E d) {ρ : ℝ} :
    ∫⁻ z in closedBall x ρ, kernelMass η μ z ≤
      B * (volume (closedBall (0 : E d) ρ) ⊓ volume (closedBall (0 : E d) ε)) *
        μ (closedBall x (ρ + ε)) := by
  unfold kernelMass
  have hmeas : Measurable (Function.uncurry fun (z y : E d) => ENNReal.ofReal (η (z - y))) :=
    (hη.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ y, ∫⁻ z in closedBall x ρ, ENNReal.ofReal (η (z - y)) ∂volume ∂μ
      ≤ ∫⁻ y, (closedBall x (ρ + ε)).indicator
          (fun _ => B * (volume (closedBall (0 : E d) ρ) ⊓ volume (closedBall (0 : E d) ε))) y
          ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ closedBall x (ρ + ε)
        · rw [indicator_of_mem hy]
          calc ∫⁻ z in closedBall x ρ, ENNReal.ofReal (η (z - y)) ∂volume
              ≤ ∫⁻ z in closedBall x ρ, (ball y ε).indicator (fun _ => B) z ∂volume := by
                refine lintegral_mono fun z => ?_
                by_cases hz : z ∈ ball y ε
                · rw [indicator_of_mem hz]; exact hB _
                · rw [indicator_of_notMem hz, hηε _ ?_]
                  · simp
                  · simpa [dist_eq_norm, not_lt] using hz
            _ = B * volume (ball y ε ∩ closedBall x ρ) := by
                rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply
                  measurableSet_ball]
            _ ≤ _ := by
                gcongr
                refine le_inf ?_ ?_
                · exact (measure_mono inter_subset_right).trans
                    (Measure.addHaar_closedBall_center volume x ρ).le
                · exact (measure_mono (inter_subset_left.trans ball_subset_closedBall)).trans
                    (Measure.addHaar_closedBall_center volume y ε).le
        · rw [indicator_of_notMem hy]
          refine le_of_eq ?_
          rw [setLIntegral_congr_fun measurableSet_closedBall (g := fun _ => 0)]
          · simp
          · intro z hz
            change ENNReal.ofReal (η (z - y)) = 0
            rw [hηε _ ?_]
            · simp
            · simp only [mem_closedBall, dist_eq_norm, not_le] at hy hz ⊢
              have := norm_sub_le_norm_sub_add_norm_sub y z x
              have h2 : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
                simpa using norm_sub_le_norm_sub_add_norm_sub y z x
              rw [norm_sub_rev z y]
              linarith
    _ = _ := by rw [lintegral_indicator_const measurableSet_closedBall]

/-! ### The standard kernel -/

/-- A bump function with outer radius `ε` (and inner radius `ε / 2`) when `ε > 0`. -/
noncomputable def radiusBump (d : ℕ) (ε : ℝ) : ContDiffBump (0 : E d) :=
  if h : 0 < ε then ⟨ε / 2, ε, half_pos h, half_lt_self h⟩ else
    ⟨1 / 2, 1, one_half_pos, by norm_num⟩

/-- The mollifier of radius `ε`: the normalized bump function (Evans–Gariepy, `η_ε`). -/
noncomputable def molKer (d : ℕ) (ε : ℝ) : E d → ℝ := (radiusBump d ε).normed volume

theorem radiusBump_rOut {ε : ℝ} (h : 0 < ε) : (radiusBump d ε).rOut = ε := by
  simp [radiusBump, h]

theorem radiusBump_rIn {ε : ℝ} (h : 0 < ε) : (radiusBump d ε).rIn = ε / 2 := by
  simp [radiusBump, h]

theorem contDiff_molKer (ε : ℝ) : ContDiff ℝ 1 (molKer d ε) :=
  (radiusBump d ε).contDiff_normed (μ := volume) (n := 1)

theorem contDiff_top_molKer (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (molKer d ε) :=
  (radiusBump d ε).contDiff_normed (μ := volume) (n := ⊤)

theorem continuous_molKer (ε : ℝ) : Continuous (molKer d ε) :=
  (radiusBump d ε).continuous_normed

theorem hasCompactSupport_molKer (ε : ℝ) : HasCompactSupport (molKer d ε) :=
  (radiusBump d ε).hasCompactSupport_normed

theorem molKer_nonneg (ε : ℝ) (t : E d) : 0 ≤ molKer d ε t :=
  (radiusBump d ε).nonneg_normed t

theorem integral_molKer (ε : ℝ) : ∫ t, molKer d ε t = 1 :=
  (radiusBump d ε).integral_normed

theorem molKer_neg (ε : ℝ) (t : E d) : molKer d ε (-t) = molKer d ε t :=
  ContDiffBump.normed_neg _ t

theorem tsupport_molKer {ε : ℝ} (h : 0 < ε) :
    tsupport (molKer d ε) = closedBall (0 : E d) ε := by
  unfold molKer
  rw [ContDiffBump.tsupport_normed_eq, radiusBump_rOut h]

theorem molKer_eq_zero {ε : ℝ} (h : 0 < ε) {t : E d} (ht : ε ≤ ‖t‖) : molKer d ε t = 0 := by
  have : t ∉ Function.support (molKer d ε) := by
    unfold molKer
    rw [ContDiffBump.support_normed_eq, radiusBump_rOut h]
    simpa using ht
  simpa using this

/-- The volume of the closed ball of radius `t` centred at `0`. -/
noncomputable abbrev ballVol (d : ℕ) (t : ℝ) : ℝ≥0∞ := volume (closedBall (0 : E d) t)

theorem ballVol_double {t : ℝ} (ht : 0 ≤ t) : ballVol d (2 * t) = 2 ^ d * ballVol d t := by
  unfold ballVol
  rw [volume_closedBall_eq 0 (by positivity), volume_closedBall_eq 0 ht, mul_pow,
    ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  simp

theorem ballVol_mono {s t : ℝ} (h : s ≤ t) : ballVol d s ≤ ballVol d t :=
  measure_mono (closedBall_subset_closedBall h)

theorem ballVol_pos {t : ℝ} (ht : 0 < t) : 0 < ballVol d t := measure_closedBall_pos _ _ ht

theorem ballVol_ne_top (t : ℝ) : ballVol d t ≠ ⊤ := measure_closedBall_lt_top.ne

/-- The kernel is bounded by `2ⁿ / ℒⁿ(B(ε))`. -/
theorem ofReal_molKer_le {ε : ℝ} (h : 0 < ε) (t : E d) :
    ENNReal.ofReal (molKer d ε t) ≤ 2 ^ d / ballVol d ε := by
  have h1 : (radiusBump d ε).rOut ≤ 2 * (radiusBump d ε).rIn := by
    rw [radiusBump_rOut h, radiusBump_rIn h]; linarith
  have h2 := (radiusBump d ε).normed_le_div_measure_closedBall_rOut volume 2 h1 t
  rw [radiusBump_rOut h, finrank_euclideanSpace_fin] at h2
  have h3 : 0 < (volume : Measure (E d)).real (closedBall (0 : E d) ε) :=
    ENNReal.toReal_pos (ballVol_pos h).ne' (ballVol_ne_top ε)
  calc ENNReal.ofReal (molKer d ε t) ≤ ENNReal.ofReal (2 ^ d / (volume : Measure (E d)).real
        (closedBall (0 : E d) ε)) := ENNReal.ofReal_le_ofReal h2
    _ = 2 ^ d / ballVol d ε := by
        rw [ENNReal.ofReal_div_of_pos h3, ENNReal.ofReal_pow (by norm_num)]
        simp [Measure.real, ballVol, ENNReal.ofReal_toReal (ballVol_ne_top ε)]

/-- **The kernel estimate at a point where `μ(B(x,t)) ≤ A ℒⁿ(B(x,t))`** (the last lines of the
display on p. 259): `∫_{B(x,ρ)} ∫ η_ε(z - y) dμ(y) dz ≤ 4ⁿ A ℒⁿ(B(ρ))` for `ρ + ε ≤ ρ₀`. -/
theorem lintegral_kernelMass_molKer_le (hμ : IsFiniteMeasureOnCompacts μ) {x : E d}
    {A : ℝ≥0∞} {ρ₀ : ℝ} (hA : ∀ t : ℝ, 0 < t → t ≤ ρ₀ → μ (closedBall x t) ≤ A * ballVol d t)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hρε : ρ + ε ≤ ρ₀) :
    ∫⁻ z in closedBall x ρ, kernelMass (molKer d ε) μ z ≤ 4 ^ d * A * ballVol d ρ := by
  have h1 := lintegral_kernelMass_le hμ (continuous_molKer ε)
    (fun t ht => molKer_eq_zero hε ht) (ofReal_molKer_le hε) x (ρ := ρ)
  have h2 : μ (closedBall x (ρ + ε)) ≤ A * ballVol d (ρ + ε) := by
    refine (hA _ (by linarith) hρε).trans_eq ?_
    rfl
  have key : (ballVol d ρ ⊓ ballVol d ε) * ballVol d (ρ + ε) ≤
      2 ^ d * (ballVol d ρ * ballVol d ε) := by
    rcases le_total ρ ε with hle | hle
    · rw [inf_eq_left.2 (ballVol_mono hle)]
      calc ballVol d ρ * ballVol d (ρ + ε) ≤ ballVol d ρ * ballVol d (2 * ε) := by
            exact mul_le_mul' le_rfl (ballVol_mono (by linarith))
        _ = _ := by rw [ballVol_double hε.le]; ring
    · rw [inf_eq_right.2 (ballVol_mono hle)]
      calc ballVol d ε * ballVol d (ρ + ε) ≤ ballVol d ε * ballVol d (2 * ρ) := by
            exact mul_le_mul' le_rfl (ballVol_mono (by linarith))
        _ = _ := by rw [ballVol_double hρ.le]; ring
  have hne := (ballVol_pos (d := d) hε).ne'
  have hnt := ballVol_ne_top (d := d) ε
  calc ∫⁻ z in closedBall x ρ, kernelMass (molKer d ε) μ z
      ≤ 2 ^ d / ballVol d ε * (ballVol d ρ ⊓ ballVol d ε) * μ (closedBall x (ρ + ε)) := h1
    _ ≤ 2 ^ d / ballVol d ε * (ballVol d ρ ⊓ ballVol d ε) * (A * ballVol d (ρ + ε)) := by
        gcongr
    _ = 2 ^ d / ballVol d ε * (A * ((ballVol d ρ ⊓ ballVol d ε) * ballVol d (ρ + ε))) := by ring
    _ ≤ 2 ^ d / ballVol d ε * (A * (2 ^ d * (ballVol d ρ * ballVol d ε))) := by gcongr
    _ = (2 ^ d / ballVol d ε * ballVol d ε) * (2 ^ d * A * ballVol d ρ) := by ring
    _ = 4 ^ d * A * ballVol d ρ := by
        rw [ENNReal.div_mul_cancel hne hnt, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num

end AnalysisBase.BoundedVariation
