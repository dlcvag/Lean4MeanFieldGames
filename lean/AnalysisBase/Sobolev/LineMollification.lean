/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Young

/-!
# Mollification on the line

Convolution with the shrinking bumps `shrinkingBump1D n`, of outer radius `1 / (n + 1)`, on `ℝ`
with Lebesgue measure: the `L^p` bound, the support estimate, `L^p` convergence for finite `p`,
and the derivative of a convolution with a weakly differentiable function. These were private
copies in `Sobolev/IntervalCharacterizations` and `Sobolev/IntervalExtension` (refactor v4,
section 4.4), and both now use this module.

* `AnalysisBase.Sobolev.tendsto_eLpNorm_normedConvolution_sub`: for `1 ≤ p < ∞` and
  `f ∈ L^p(ℝ)`, `shrinkingBump1D n` mollifications of `f` converge to `f` in `L^p`.
* `AnalysisBase.Sobolev.deriv_convolution_eq_convolution_weakDeriv`: `(ρ ⋆ U)' = ρ ⋆ G` when `G`
  is a weak derivative of `U` and `ρ` is a compactly supported `C¹` kernel.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Convolution Pointwise

noncomputable section

namespace AnalysisBase.Sobolev

/-- The smooth bump on `ℝ` with outer radius `1 / (n + 1)` and inner radius half of it, used to
mollify functions on the line. -/
def shrinkingBump1D (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := ((n : ℝ) + 1)⁻¹ / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The outer radii of `shrinkingBump1D n` tend to `0`. -/
theorem tendsto_shrinkingBump1D_rOut :
    Tendsto (fun n => (shrinkingBump1D n).rOut) atTop (𝓝 0) := by
  simpa [shrinkingBump1D, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A normalized bump on `ℝ` has `L¹` norm at most `1`. -/
theorem eLpNorm_normed_Bump_one (φ : ContDiffBump (0 : ℝ)) :
    eLpNorm (φ.normed volume) 1 volume ≤ 1 := by
  have h_int : Integrable (φ.normed volume) volume := φ.integrable_normed
  rw [eLpNorm_one_eq_lintegral_enorm h_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm h_int]
  have h_eq : (∫ x, ‖φ.normed volume x‖ ∂volume) = ∫ x, φ.normed volume x ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (φ.nonneg_normed x))
  rw [h_eq, φ.integral_normed, ENNReal.ofReal_one]

/-- Convolution with a normalized bump maps `L^p(ℝ)` to itself, for `1 ≤ p ≤ ∞`, without
increasing the norm. -/
theorem memLp_and_eLpNorm_normedConvolution_le (φ : ContDiffBump (0 : ℝ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f p volume) :
    MemLp ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume ∧
    eLpNorm ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume ≤
      eLpNorm f p volume := by
  have hφ_lp : MemLp (φ.normed volume) 1 volume := memLp_one_iff_integrable.mpr φ.integrable_normed
  obtain ⟨-, hmem, hy⟩ :=
    AnalysisBase.Lp.young_convolution (r := p) le_rfl hp (by simp) hφ_lp hf
  refine ⟨hmem, hy.trans ?_⟩
  calc eLpNorm (φ.normed volume) 1 volume * eLpNorm f p volume
      ≤ 1 * eLpNorm f p volume := by gcongr; exact eLpNorm_normed_Bump_one φ
    _ = eLpNorm f p volume := one_mul _

/-- Convolution with a normalized bump commutes with subtraction of locally integrable
functions. -/
theorem normedConvolution_sub_eq (φ : ContDiffBump (0 : ℝ)) {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f y - g y) := by
  ext x
  have hce_f := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hf
  have hce_g := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg
  have hf_int : Integrable (fun t => φ.normed volume t * f (x - t)) volume :=
    (hce_f x).congr (Eventually.of_forall fun t => by simp)
  have hg_int : Integrable (fun t => φ.normed volume t * g (x - t)) volume :=
    (hce_g x).congr (Eventually.of_forall fun t => by simp)
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub hf_int hg_int]; congr 1; ext t; ring

/-- Convolution with a bump of outer radius `r` enlarges the topological support of a compactly
supported function by at most `r`. -/
theorem tsupport_normed_convolution_subset_cthickening (φ : ContDiffBump (0 : ℝ))
    {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    tsupport ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ⊆
      Metric.cthickening φ.rOut (tsupport u) := by
  let _ := hu
  have hsupport :
      Function.support ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ⊆
        Function.support (φ.normed volume) + Function.support u :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hsum : Function.support (φ.normed volume) + Function.support u ⊆
      Metric.cthickening φ.rOut (tsupport u) := by
    intro x hx; rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have ha_ball : a ∈ Metric.closedBall (0 : ℝ) φ.rOut := by
      rw [φ.support_normed_eq] at ha; exact Metric.ball_subset_closedBall ha
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := b) (δ := φ.rOut)
      (tsupport u) (subset_tsupport u hb) ?_
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha_ball
  simpa [tsupport] using closure_minimal (hsupport.trans hsum) Metric.isClosed_cthickening

/-- For finite `p`, mollifying a continuous compactly supported function on `ℝ` by
`shrinkingBump1D n` converges to it in `L^p`. -/
theorem tendsto_eLpNorm_normedConvolution_sub_of_continuous {p : ℝ≥0∞}
    (hp_top : p ≠ ⊤) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g) :
    Tendsto
      (fun n => eLpNorm (fun x =>
        ((shrinkingBump1D n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x)
        p volume)
      atTop (𝓝 0) := by
  let S : Set ℝ := Metric.cthickening 1 (tsupport g)
  let T : Set ℝ := Metric.cthickening (1 + 1) (tsupport g)
  have hS_comp : IsCompact S := hg_comp.isCompact.cthickening
  have hT_comp : IsCompact T := hg_comp.isCompact.cthickening
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hS_finite : volume S < ∞ := hS_comp.measure_lt_top
  have hS_sub_T : S ⊆ T := Metric.cthickening_mono (show (1 : ℝ) ≤ 1 + 1 by norm_num) (tsupport g)
  have hg_support_sub : Function.support g ⊆ S := fun x hx =>
    Metric.mem_cthickening_of_dist_le (x := x) (y := x) (δ := 1)
      (tsupport g) (subset_tsupport g hx) (by simp)
  have huc : UniformContinuousOn g T :=
    hT_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hε_top : ε = ∞
  · filter_upwards with n; simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  let M : ℝ≥0∞ := volume S ^ (1 / p.toReal)
  have hM_top : M ≠ ∞ := by simp [M, hS_finite.ne]
  let C : ℝ := M.toReal + 1
  have hC_pos : 0 < C := by have : 0 ≤ M.toReal := ENNReal.toReal_nonneg; dsimp [C]; linarith
  let ε0 : ℝ := εr / C
  have hε0_pos : 0 < ε0 := div_pos hεr_pos hC_pos
  rcases Metric.uniformContinuousOn_iff.mp huc ε0 hε0_pos with ⟨δ0, hδ0_pos, hδ0⟩
  filter_upwards [(tendsto_order.1 tendsto_shrinkingBump1D_rOut).2 _
    (lt_min hδ0_pos zero_lt_one)] with n hn
  have hrOut_le_one : (shrinkingBump1D n).rOut ≤ 1 := hn.le.trans (min_le_right _ _)
  have hts_sub :
      tsupport (((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
        S :=
    (tsupport_normed_convolution_subset_cthickening (shrinkingBump1D n) hg_comp).trans
      (Metric.cthickening_mono hrOut_le_one (tsupport g))
  have hconv_support_sub :
      Function.support
          (((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ S :=
    fun x hx => hts_sub (subset_tsupport _ hx)
  have hdist : ∀ x : ℝ,
      dist (((shrinkingBump1D n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (g x) ≤ ε0 := by
    intro x
    by_cases hx : x ∈ S
    · refine (shrinkingBump1D n).dist_normed_convolution_le hg_cont.aestronglyMeasurable
        fun y hy => ?_
      have hyT : y ∈ T := by
        have hyS : y ∈ Metric.cthickening 1 S :=
          Metric.mem_cthickening_of_dist_le (x := y) (y := x) (δ := 1) S hx
            (hy.le.trans hrOut_le_one)
        simpa [S, T, cthickening_cthickening zero_le_one zero_le_one (tsupport g)] using hyS
      exact (hδ0 y hyT x (hS_sub_T hx) (hy.trans_le (hn.le.trans (min_le_left _ _)))).le
    · have hconvx :
          (((shrinkingBump1D n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hts_sub h)
      have hgx : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h =>
          hx (Metric.self_subset_cthickening (tsupport g) h)
      simp [hconvx, hgx, hε0_pos.le]
  have hconv_cont : Continuous
      (((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    (shrinkingBump1D n).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (shrinkingBump1D n).continuous_normed
      hg_cont.locallyIntegrable
  have hbound :
      eLpNorm (fun x =>
        ((shrinkingBump1D n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x)
        p volume ≤ ENNReal.ofReal ε0 * M :=
    eLpNorm_sub_le_of_dist_bdd volume hp_top hS_meas.nullMeasurableSet hε0_pos.le
      (hconv_cont.sub hg_cont).aestronglyMeasurable hdist
      (fun x hx => hconv_support_sub hx) hg_support_sub
  have hfinal : ENNReal.ofReal ε0 * M < ε := by
    have hM_eq : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_top).symm
    have hlt_real : ε0 * M.toReal < εr := by
      dsimp [ε0, C]
      have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      have hfrac : M.toReal / (M.toReal + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      calc εr / (M.toReal + 1) * M.toReal = εr * (M.toReal / (M.toReal + 1)) := by
            field_simp [show M.toReal + 1 ≠ 0 by linarith]
        _ < εr * 1 := mul_lt_mul_of_pos_left hfrac hεr_pos
        _ = εr := mul_one _
    rw [hM_eq, ← ENNReal.ofReal_mul hε0_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hεr_pos).2 hlt_real |>.trans_eq
      (ENNReal.ofReal_toReal hε_top)
  exact hbound.trans hfinal.le

/-- For `1 ≤ p < ∞`, mollifying `f ∈ L^p(ℝ)` by `shrinkingBump1D n` converges to `f` in
`L^p`. -/
theorem tendsto_eLpNorm_normedConvolution_sub {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℝ → ℝ} (hf : MemLp f p volume) :
    Tendsto
      (fun n => eLpNorm (fun x =>
        ((shrinkingBump1D n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        p volume)
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hε_top : ε = ∞
  · filter_upwards with n; simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  have hε3_pos : 0 < εr / 3 := by positivity
  obtain ⟨g, hg_comp, hg_smooth, hfg⟩ := hf.exist_eLpNorm_sub_le hp_top hp hε3_pos
  have hg_memLp : MemLp g p volume := hg_smooth.continuous.memLp_of_hasCompactSupport hg_comp
  have hmid := tendsto_eLpNorm_normedConvolution_sub_of_continuous hp_top
    hg_smooth.continuous hg_comp
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmid (ENNReal.ofReal (εr / 3))
    (ENNReal.ofReal_pos.mpr hε3_pos)] with n hn
  let B := (shrinkingBump1D n).normed volume
  have hdecomp :
      (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) =
      ((fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
       (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x)) +
      (fun x => g x - f x) := by ext x; dsimp [Pi.add_apply]; ring
  have h1 :
      eLpNorm (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) p volume ≤
      ENNReal.ofReal (εr / 3) := by
    rw [normedConvolution_sub_eq (shrinkingBump1D n) (hf.locallyIntegrable hp)
      (hg_memLp.locallyIntegrable hp)]
    exact (memLp_and_eLpNorm_normedConvolution_le (shrinkingBump1D n) hp
      (hf.sub hg_memLp)).2.trans hfg
  have h3 : eLpNorm (fun x => g x - f x) p volume ≤ ENNReal.ofReal (εr / 3) := by
    rw [show (fun x => g x - f x) = (g - f) from rfl, eLpNorm_sub_comm]; exact hfg
  calc
    eLpNorm (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) p volume
        ≤ eLpNorm
            ((fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
             (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x)) p volume +
          eLpNorm (fun x => g x - f x) p volume := by rw [hdecomp]; exact eLpNorm_add_le hp
    _ ≤ (eLpNorm (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) p volume +
          eLpNorm (fun x => (B ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) p volume) +
          eLpNorm (fun x => g x - f x) p volume := by gcongr; exact eLpNorm_add_le hp
    _ ≤ (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := by gcongr
    _ = ε := by
          rw [← ENNReal.ofReal_add hε3_pos.le hε3_pos.le,
            ← ENNReal.ofReal_add (by positivity) hε3_pos.le]
          have hsum : εr / 3 + εr / 3 + εr / 3 = εr := by ring
          rw [hsum, ENNReal.ofReal_toReal hε_top]

/-- If `G` is a weak derivative of a locally integrable `U` on `ℝ`, tested against compactly
supported `C¹` functions, then for a compactly supported `C¹` kernel `ρ` the classical derivative
of `ρ ⋆ U` is `ρ ⋆ G`. -/
theorem deriv_convolution_eq_convolution_weakDeriv {U G ρ : ℝ → ℝ}
    (hU : LocallyIntegrable U volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ t, U t * deriv φ t = -∫ t, G t * φ t)
    (hρ : ContDiff ℝ 1 ρ) (hρ_supp : HasCompactSupport ρ) (x : ℝ) :
    deriv (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x := by
  have hd_conv : deriv (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) x =
      (deriv ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) x :=
    (hρ_supp.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hU x).deriv
  rw [hd_conv]
  let T : Homeomorph ℝ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft x)
  let ψ : ℝ → ℝ := ρ ∘ T
  have hψ_c1 : ContDiff ℝ 1 ψ := hρ.comp (contDiff_const.add contDiff_id.neg)
  have hψ_supp : HasCompactSupport ψ := hρ_supp.comp_homeomorph T
  have hψ_deriv : ∀ t, deriv ψ t = -deriv ρ (x - t) := fun t => by
    have hsub : HasDerivAt (fun s => x + -s) (0 + -1) t :=
      (hasDerivAt_const t x).add (hasDerivAt_id t).neg
    have h_eq : deriv ψ t = deriv ρ (x + -t) * (0 + -1) :=
      (((hρ.differentiable one_ne_zero (x + -t)).hasDerivAt).comp t hsub).deriv
    rw [h_eq, ← sub_eq_add_neg]; ring
  have h_ibp := hweak ψ hψ_c1 hψ_supp
  have h_lhs : (∫ t, U t * deriv ψ t) = -∫ t, U t * deriv ρ (x - t) := by
    calc (∫ t, U t * deriv ψ t) = ∫ t, -(U t * deriv ρ (x - t)) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only; rw [hψ_deriv t]; ring
      _ = -∫ t, U t * deriv ρ (x - t) := integral_neg _
  have h_key : (∫ t, U t * deriv ρ (x - t)) = ∫ t, G t * ρ (x - t) := by
    have h_rhs : (∫ t, G t * ψ t) = ∫ t, G t * ρ (x - t) :=
      integral_congr_ae (Eventually.of_forall fun t => by simp [ψ, T, sub_eq_add_neg])
    linarith
  calc
    (deriv ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) x
        = ∫ t, U t * deriv ρ (x - t) := by
          simpa [smul_eq_mul, mul_comm] using
            MeasureTheory.convolution_lsmul_swap (f := deriv ρ) (g := U) (x := x) (μ := volume)
    _ = ∫ t, G t * ρ (x - t) := h_key
    _ = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := ρ) (g := G) (x := x) (μ := volume)).symm

end AnalysisBase.Sobolev
