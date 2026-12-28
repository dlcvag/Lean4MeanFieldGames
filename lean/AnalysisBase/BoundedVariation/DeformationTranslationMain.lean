/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTranslationKernel
import AnalysisBase.BoundedVariation.DeformationTranslationLine

/-! # Uniform `L¹` continuity of translation for fields of bounded deformation

Step 3 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`, in every dimension `d ≥ 1`.

* `bd_translation_estimate`: for `R ≥ 0` there is `θ : E d → ℝ`, nonnegative with `θ h → 0` as
  `h → 0`, such that every integrable `v` vanishing outside `closedBall 0 R` with finite total
  deformation satisfies `∫ ‖v(· + h) - v‖ ≤ θ h · |ε(v)|(ℝ^d)` for `‖h‖ ≤ 1`.
* `bd_translation_uniform`: the form consumed by `kolmogorov_riesz_tight`: for a family of such
  fields with `|ε(uᵢ)|(ℝ^d) ≤ M`, for every `ε > 0` there is `δ > 0` with
  `‖uᵢ(· + h)ₖ - uᵢₖ‖_{L¹} < ε` for `‖h‖ < δ`, all `i` and all components `k`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

/-- **The translation estimate for fields of bounded deformation.** For `d ≥ 1` and `R ≥ 0`
there is a function `θ ≥ 0`, tending to `0` at `0`, such that for every integrable `v` on `E d`
vanishing outside `closedBall 0 R` with `|ε(v)|(ℝ^d) < ∞` and every `h` with `‖h‖ ≤ 1`,
`∫ ‖v(x + h) - v(x)‖ dx ≤ θ h · |ε(v)|(ℝ^d)`. -/
theorem bd_translation_estimate {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ θ : E d → ℝ, (∀ h, 0 ≤ θ h) ∧ Tendsto θ (𝓝 0) (𝓝 0) ∧
      ∀ v : E d → E d, Integrable v → (∀ x, R < ‖x‖ → v x = 0) →
        deformationVariation (univ : Set (E d)) v < ⊤ → ∀ h : E d, ‖h‖ ≤ 1 →
          ∫ x, ‖v (x + h) - v x‖ ≤ θ h * (deformationVariation (univ : Set (E d)) v).toReal := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    refine ⟨fun h => ‖h‖, fun h => norm_nonneg h, ?_, fun v hv hv0 hV h hh =>
      translation_le_line hv hR hv0 hV hh⟩
    simpa using (continuous_norm (E := E 1)).tendsto 0
  · obtain ⟨K, hK⟩ := exists_isFundamental h2
    refine ⟨fun h => d * (d + 2) * translationModulus K R h,
      fun h => by have := translationModulus_nonneg K R h; positivity, ?_,
      fun v hv hv0 hV h hh => hK.translation_le_modulus hv hR hv0 hV hh⟩
    simpa using (hK.tendsto_translationModulus R).const_mul ((d : ℝ) * (d + 2))

/-- **The uniform translation estimate**, in the form consumed by `kolmogorov_riesz_tight`: for a
family `u` of integrable fields vanishing outside `closedBall 0 R`, with `|ε(uᵢ)|(ℝ^d) ≤ M`,
every `ε > 0` has a `δ > 0` such that `‖uᵢ(· + h)ₖ - uᵢₖ‖_{L¹} < ε` whenever `‖h‖ < δ`, for all `i`
and all components `k`. -/
theorem bd_translation_uniform {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) {M : ℝ} (hM : 0 ≤ M)
    {ι : Type*} {u : ι → E d → E d} (hu : ∀ i, Integrable (u i))
    (hu0 : ∀ i x, R < ‖x‖ → u i x = 0)
    (hV : ∀ i, deformationVariation (univ : Set (E d)) (u i) ≤ ENNReal.ofReal M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E d, ‖h‖ < δ → ∀ i (k : Fin d),
      eLpNorm (fun x => u i (x + h) k - u i x k) 1 volume < ENNReal.ofReal ε := by
  obtain ⟨θ, hθ0, hθ, hbound⟩ := bd_translation_estimate hd hR (d := d)
  have hev : ∀ᶠ h in 𝓝 (0 : E d), θ h < ε / (M + 1) :=
    hθ.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun h hh i k => ?_⟩
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hθh : θ h < ε / (M + 1) := hδ (by simpa using lt_of_lt_of_le hh (min_le_left _ _))
  have hVi : deformationVariation (univ : Set (E d)) (u i) < ⊤ :=
    (hV i).trans_lt ENNReal.ofReal_lt_top
  have hVr : (deformationVariation (univ : Set (E d)) (u i)).toReal ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV i)
    rwa [ENNReal.toReal_ofReal hM] at this
  have hint := hbound (u i) (hu i) (hu0 i) hVi h hh1
  have hwi : Integrable (fun x => u i (x + h) - u i x) :=
    ((measurePreserving_add_right volume h).integrable_comp_of_integrable (hu i)).sub (hu i)
  have hnorm : eLpNorm (fun x => u i (x + h) k - u i x k) 1 volume ≤
      eLpNorm (fun x => u i (x + h) - u i x) 1 volume :=
    eLpNorm_mono ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hwi).aestronglyMeasurable
      fun x => by simpa using PiLp.norm_apply_le (u i (x + h) - u i x) k
  have hval : eLpNorm (fun x => u i (x + h) - u i x) 1 volume =
      ENNReal.ofReal (∫ x, ‖u i (x + h) - u i x‖) := by
    rw [eLpNorm_one_eq_lintegral_enorm hwi.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_enorm hwi]
  refine hnorm.trans_lt ?_
  rw [hval]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
  have h3 : θ h * (deformationVariation (univ : Set (E d)) (u i)).toReal ≤ θ h * M :=
    mul_le_mul_of_nonneg_left hVr (hθ0 h)
  have h4 : θ h * (M + 1) < ε := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).1 hθh
    exact this
  calc ∫ x, ‖u i (x + h) - u i x‖ ≤ θ h * _ := hint
    _ ≤ θ h * M := h3
    _ ≤ θ h * (M + 1) := by nlinarith [hθ0 h]
    _ < ε := h4

end AnalysisBase.BoundedVariation
