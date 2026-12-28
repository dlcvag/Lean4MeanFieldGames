/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.Tails
import AnalysisBase.Lp.Tails
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Lp.Translation

/-!
# The Kolmogorov–Riesz compactness theorem

This module proves the **Kolmogorov–Riesz–Fréchet compactness theorem** in `Lᵖ(ℝᵈ)` for
`1 ≤ p < ∞`: a family in `Lᵖ(ℝᵈ)` is totally bounded if and only if it is bounded, has uniform
`Lᵖ` tails outside balls, and is uniformly continuous under translation.

## Main results

* `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`: the Kolmogorov–Riesz compactness
  characterization in `Lᵖ(ℝᵈ)` for `1 ≤ p < ∞`.
-/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace AnalysisBase.Lp

/-! ### Forward direction -/

/-- A totally bounded family in `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`) has uniform `Lᵖ` tails outside balls. -/
private lemma hasUniformLpTails_of_totallyBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    (h_tb : TotallyBounded (Set.range fun i => (hf i).toLp (f i))) :
    HasUniformLpTails p f := by
  have hp_one : 1 ≤ p := Fact.out
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp h_tb (ε / 2) hε2
  have : Finite ↥T := hT_fin.to_subtype
  obtain ⟨R, hR_pos, hR_tail⟩ :=
    hasUniformLpTails_of_finite hp_top (fun g : ↥T => Lp.memLp g.1) (ε / 2) hε2
  refine ⟨R, hR_pos, fun i => ?_⟩
  let μ' : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
  have hi_mem : (hf i).toLp (f i) ∈ ⋃ g ∈ T, Metric.ball g (ε / 2) :=
    hT_cov ⟨i, rfl⟩
  obtain ⟨g, hgT, h_dist⟩ := Set.mem_iUnion₂.mp hi_mem
  rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def] at h_dist
  have h_sub_ae : ⇑((hf i).toLp (f i) - g) =ᵐ[volume] fun x => f i x - g x := by
    filter_upwards [Lp.coeFn_sub ((hf i).toLp (f i)) g, (hf i).coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have h_diff_vol : eLpNorm (fun x => f i x - g x) p volume ≤ ENNReal.ofReal (ε / 2) := by
    rw [← eLpNorm_congr_ae h_sub_ae,
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ((hf i).toLp (f i) - g))]
    exact ENNReal.ofReal_le_ofReal h_dist.le
  have h_diff_μ' : eLpNorm (fun x => f i x - g x) p μ' ≤ ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h_diff_vol
  have h_eq : f i = (fun x => f i x - g x) + ⇑g := by
    ext x; simp
  calc eLpNorm (f i) p μ'
      = eLpNorm ((fun x => f i x - g x) + ⇑g) p μ' := by rw [← h_eq]
    _ ≤ eLpNorm (fun x => f i x - g x) p μ' + eLpNorm (⇑g) p μ' :=
        eLpNorm_add_le hp_one
    _ ≤ ENNReal.ofReal (ε / 2) + eLpNorm (⇑g) p μ' := by gcongr
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (hR_tail ⟨g, hgT⟩)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

/-- A totally bounded family in `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`) is uniformly continuous under translation. -/
private lemma uniformTranslation_of_totallyBounded {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    (h_tb : TotallyBounded (Set.range fun i => (hf i).toLp (f i))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp h_tb (ε / 3) hε3
  have h_nhds : (⋂ g ∈ T, {h : EuclideanSpace ℝ (Fin d) | dist (shiftLp h g) g < ε / 3}) ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
    refine (Filter.biInter_mem hT_fin).mpr fun g _ => ?_
    have h_cont := (continuous_shiftLp hp_top g).tendsto 0
    rw [shiftLp_zero] at h_cont
    exact h_cont (Metric.ball_mem_nhds g hε3)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  refine ⟨δ, hδ_pos, fun h hh i => ?_⟩
  have hh_mem : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_inter := hδ_sub hh_mem
  set u := (hf i).toLp (f i)
  obtain ⟨g, hgT, h_ug⟩ := Set.mem_iUnion₂.mp (hT_cov ⟨i, rfl⟩)
  rw [Metric.mem_ball] at h_ug
  have h_hg : dist (shiftLp h g) g < ε / 3 := by
    simpa using Set.mem_iInter₂.mp hh_inter g hgT
  have h_dist_lt : dist (shiftLp h u) u < ε := by
    calc dist (shiftLp h u) u
        ≤ dist (shiftLp h u) (shiftLp h g) + dist (shiftLp h g) g + dist g u :=
          dist_triangle4 _ _ _ _
      _ = dist u g + dist (shiftLp h g) g + dist u g := by
          rw [dist_shiftLp, dist_comm g u]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h_ug h_hg) h_ug
      _ = ε := by ring
  have h_ae : ⇑(shiftLp h u - u) =ᵐ[volume] fun x => f i (x + h) - f i x :=
    coeFn_shiftLp_toLp_sub (hf i) h
  rw [← eLpNorm_congr_ae h_ae,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (shiftLp h u - u)),
    ← Lp.norm_def, ← dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr h_dist_lt

/-! ### Backward direction: convolution bounds and uniform mollification -/

/-- Pointwise bound on the scalar-multiplication convolution by Hölder's inequality with
conjugate exponents `(1 - p⁻¹)⁻¹` and `p`, valid for all `1 ≤ p ≤ ∞` (including `p = 1`). -/
private lemma enorm_convolution_lsmul_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hg : AEStronglyMeasurable g volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(φ ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] g) x‖ₑ ≤
      eLpNorm φ (1 - p⁻¹)⁻¹ volume * eLpNorm g p volume := by
  have hp_one : 1 ≤ p := Fact.out
  have : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ :=
    ENNReal.HolderConjugate.inv_one_sub_inv' hp_one
  have : ENNReal.HolderConjugate (1 - p⁻¹)⁻¹ p := inferInstance
  have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    simp [enorm_eq_nnnorm]
  calc ‖(φ ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] g) x‖ₑ
      ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
          eLpNorm φ (1 - p⁻¹)⁻¹ volume * eLpNorm g p volume :=
        MeasureTheory.enorm_convolution_le (lsmul ℝ ℝ) hφ hg x
    _ ≤ 1 * eLpNorm φ (1 - p⁻¹)⁻¹ volume * eLpNorm g p volume := by
        gcongr
    _ = eLpNorm φ (1 - p⁻¹)⁻¹ volume * eLpNorm g p volume := by rw [one_mul]

/-- Real-valued pointwise bound on `|(φ ⋆ g) x|` for `1 ≤ p ≤ ∞`. -/
private lemma abs_convolution_lsmul_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hg : AEStronglyMeasurable g volume)
    (hφ_fin : eLpNorm φ (1 - p⁻¹)⁻¹ volume ≠ ⊤) (hg_fin : eLpNorm g p volume ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(φ ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] g) x| ≤
      (eLpNorm φ (1 - p⁻¹)⁻¹ volume).toReal * (eLpNorm g p volume).toReal := by
  have h1 := enorm_convolution_lsmul_le (p := p) hφ hg x
  rw [Real.enorm_eq_ofReal_abs] at h1
  have h_rhs : eLpNorm φ (1 - p⁻¹)⁻¹ volume * eLpNorm g p volume =
      ENNReal.ofReal ((eLpNorm φ (1 - p⁻¹)⁻¹ volume).toReal * (eLpNorm g p volume).toReal) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hφ_fin, ENNReal.ofReal_toReal hg_fin]
  rw [h_rhs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp h1

/-- Uniform equicontinuity of the mollified family `η.normed volume ⋆ f i` on `ℝᵈ`, deduced from
uniform `Lᵖ` translation continuity of `f` (`1 ≤ p < ∞`, including `p = 1`). -/
private lemma convolution_uniformContinuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i (x y : EuclideanSpace ℝ (Fin d)), ‖x - y‖ < δ →
      |(η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
       (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) y| <
        ε := by
  have hp_one : 1 ≤ p := Fact.out
  intro ε hε
  set φN : EuclideanSpace ℝ (Fin d) → ℝ := η.normed volume
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hφN_memLp : MemLp φN (1 - p⁻¹)⁻¹ volume :=
    hφN_cont.memLp_of_hasCompactSupport hφN_cs
  have hφN_fin : eLpNorm φN (1 - p⁻¹)⁻¹ volume ≠ ⊤ := hφN_memLp.eLpNorm_lt_top.ne
  set Cη : ℝ := (eLpNorm φN (1 - p⁻¹)⁻¹ volume).toReal
  have hCη_nn : 0 ≤ Cη := ENNReal.toReal_nonneg
  set ε₀ : ℝ := ε / (Cη + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := h_trans ε₀ hε₀_pos
  refine ⟨δ, hδ_pos, fun i x y hxy => ?_⟩
  set h : EuclideanSpace ℝ (Fin d) := x - y
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun z => f i (z + h) - f i z
  have hg_shift_memLp : MemLp (fun z => f i (z + h)) p volume :=
    (hf i).comp_measurePreserving (measurePreserving_add_right volume h)
  have hg_memLp : MemLp g p volume := hg_shift_memLp.sub (hf i)
  have hint1 : Integrable (fun t => φN t * f i ((y - t) + h)) volume :=
    hφN_cs.convolutionExists_left (lsmul ℝ ℝ) hφN_cont (hg_shift_memLp.locallyIntegrable hp_one) y
  have hint2 : Integrable (fun t => φN t * f i (y - t)) volume :=
    hφN_cs.convolutionExists_left (lsmul ℝ ℝ) hφN_cont ((hf i).locallyIntegrable hp_one) y
  have h_diff_eq :
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) y =
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] g) y := by
    simp only [convolution_lsmul, smul_eq_mul]
    have h_x_eq : (fun t => φN t * f i (x - t)) = (fun t => φN t * f i ((y - t) + h)) := by
      ext t; congr 2; simp [h]
    rw [h_x_eq, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [g]
    ring
  rw [h_diff_eq]
  have h_bd := abs_convolution_lsmul_le hφN_cont.aestronglyMeasurable hg_memLp.aestronglyMeasurable
    hφN_fin hg_memLp.eLpNorm_lt_top.ne y
  have hg_le : (eLpNorm g p volume).toReal ≤ ε₀ := by
    have h_lt := hδ h hxy i
    have h_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lt.le
    rwa [ENNReal.toReal_ofReal hε₀_pos.le] at h_le
  calc |(φN ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] g) y|
      ≤ Cη * (eLpNorm g p volume).toReal := h_bd
    _ ≤ Cη * ε₀ := mul_le_mul_of_nonneg_left hg_le hCη_nn
    _ < ε := by
        rw [show Cη * ε₀ = ε * (Cη / (Cη + 1)) by simp [ε₀]; ring]
        have h_lt_one : Cη / (Cη + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith

/-- Uniform `Lᵖ` approximation by normalized bump convolution for a uniformly translation-continuous
family (`1 ≤ p < ∞`). -/
private lemma uniform_eLpNorm_normedConvolution_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))), η.rOut < δ → ∀ i,
      eLpNorm
        (fun x =>
          ((η.normed volume) ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
            f i x)
        p volume ≤ ENNReal.ofReal ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp_one : 1 ≤ p := Fact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_one
  have hp_ne_zero : p ≠ 0 := hp_pos.ne'
  have hp_toReal_one : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp_one
  have hp_toReal_pos : 0 < p.toReal := zero_lt_one.trans_le hp_toReal_one
  obtain ⟨δ, hδ_pos, hδ⟩ := h_trans ε hε
  refine ⟨δ, hδ_pos, fun η hη_lt i => ?_⟩
  have hfi : MemLp (f i) p volume := hf i
  set f' : E → ℝ := hfi.aestronglyMeasurable.mk (f i)
  have hf'_meas : Measurable f' := hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_ae : f' =ᵐ[volume] f i := hfi.aestronglyMeasurable.ae_eq_mk.symm
  have hf'_memLp : MemLp f' p volume := hfi.ae_eq hf'_ae.symm
  set φN : E → ℝ := η.normed volume
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_meas : Measurable φN := hφN_cont.measurable
  have hφN_nn : ∀ y, 0 ≤ φN y := η.nonneg_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hsupp_sub : Function.support φN ⊆ Metric.ball (0 : E) δ := by
    rw [η.support_normed_eq]
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact hy.trans hη_lt
  have hptwise : ∀ x : E,
      ‖((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ ∂(volume : Measure E) := by
    intro x
    have hint1 : Integrable (fun y => φN y * f' (x - y)) volume :=
      hφN_cs.convolutionExists_left (lsmul ℝ ℝ) hφN_cont (hf'_memLp.locallyIntegrable hp_one) x
    have hint2 : Integrable (fun y => φN y * f' x) volume :=
      η.integrable_normed.mul_const _
    have hsub : ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x =
        ∫ y, φN y * (f' (x - y) - f' x) ∂(volume : Measure E) := by
      have hRHS : ∫ y, φN y * (f' (x - y) - f' x) ∂(volume : Measure E) =
          (∫ y, φN y * f' (x - y) ∂volume) - ∫ y, φN y * f' x ∂volume := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      have hconst_int : ∫ y, φN y * f' x ∂(volume : Measure E) = f' x := by
        rw [integral_mul_const, show φN = η.normed volume from rfl, η.integral_normed, one_mul]
      rw [hRHS, convolution_lsmul, hconst_int]
      rfl
    rw [hsub]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_of_nonneg (hφN_nn y)]
  set g : E → E → ℝ≥0∞ := fun x y => ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Measurable.mul ((ENNReal.measurable_ofReal.comp hφN_meas).comp measurable_snd) ?_
    exact ((hf'_meas.comp (measurable_fst.sub measurable_snd)).sub
      (hf'_meas.comp measurable_fst)).enorm
  have hMink := lintegral_Lp_lintegral_le (μ := (volume : Measure E)) (ν := (volume : Measure E))
    hp_toReal_one hg_meas
  have h_inner_eq : ∀ y : E,
      (∫⁻ x, (g x y) ^ p.toReal ∂(volume : Measure E)) ^ (1 / p.toReal) =
        ENNReal.ofReal (φN y) * eLpNorm (fun x => f' (x - y) - f' x) p volume := by
    intro y
    have hΔ_meas : Measurable (fun x : E => f' (x - y) - f' x) :=
      (hf'_meas.comp (measurable_id.sub_const y)).sub hf'_meas
    have h_int : ∫⁻ x, (g x y) ^ p.toReal ∂(volume : Measure E) =
        ENNReal.ofReal (φN y) ^ p.toReal * ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂volume := by
      calc ∫⁻ x, (g x y) ^ p.toReal ∂(volume : Measure E)
          = ∫⁻ x, ENNReal.ofReal (φN y) ^ p.toReal *
              ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂volume := by
            refine lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hp_toReal_pos.le
        _ = ENNReal.ofReal (φN y) ^ p.toReal *
              ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p.toReal ∂volume :=
            lintegral_const_mul _ (hΔ_meas.enorm.pow_const _)
    rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_toReal_pos.le),
      ← ENNReal.rpow_mul, mul_one_div, div_self hp_toReal_pos.ne', ENNReal.rpow_one,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top hΔ_meas.aestronglyMeasurable]
  have h_pointwise_bd : ∀ y : E,
      ENNReal.ofReal (φN y) * eLpNorm (fun x => f' (x - y) - f' x) p volume ≤
        ENNReal.ofReal (φN y) * ENNReal.ofReal ε := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E) δ
    · have hy_norm : ‖-y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have h_shift_ae : (fun x => f' (x - y)) =ᵐ[volume] (fun x => f i (x - y)) :=
        (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hf'_ae
      have h_diff_ae : (fun x => f' (x - y) - f' x) =ᵐ[volume]
          (fun x => f i (x + (-y)) - f i x) := by
        filter_upwards [h_shift_ae, hf'_ae] with x hx1 hx2
        rw [hx1, hx2, ← sub_eq_add_neg]
      rw [eLpNorm_congr_ae h_diff_ae]
      have h_le := (hδ (-y) hy_norm i).le
      gcongr
    · have hφN_zero : φN y = 0 := by
        by_contra hne
        exact hy (hsupp_sub hne)
      simp [hφN_zero]
  have h_outer_bd :
      ∫⁻ y, (∫⁻ x, (g x y) ^ p.toReal ∂(volume : Measure E)) ^ (1 / p.toReal) ∂volume ≤
        ENNReal.ofReal ε := by
    have hint_eq_one : ∫⁻ y, ENNReal.ofReal (φN y) ∂(volume : Measure E) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
        (Eventually.of_forall hφN_nn), η.integral_normed, ENNReal.ofReal_one]
    calc ∫⁻ y, (∫⁻ x, (g x y) ^ p.toReal ∂(volume : Measure E)) ^ (1 / p.toReal) ∂volume
        = ∫⁻ y, ENNReal.ofReal (φN y) *
            eLpNorm (fun x => f' (x - y) - f' x) p volume ∂volume := lintegral_congr h_inner_eq
      _ ≤ ∫⁻ y, ENNReal.ofReal (φN y) * ENNReal.ofReal ε ∂volume :=
          lintegral_mono h_pointwise_bd
      _ = (∫⁻ y, ENNReal.ofReal (φN y) ∂volume) * ENNReal.ofReal ε :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hφN_meas)
      _ = ENNReal.ofReal ε := by rw [hint_eq_one, one_mul]
  have hmain_eLp :
      eLpNorm (fun x => ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x) p volume ≤
        ENNReal.ofReal ε := by
    have h_meas_conv_sub :
        AEStronglyMeasurable
          (fun x => ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x) volume :=
      (hφN_cs.continuous_convolution_left _ hφN_cont
        (hf'_memLp.locallyIntegrable hp_one)).aestronglyMeasurable.sub hf'_meas.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top h_meas_conv_sub]
    have hstep :
        (∫⁻ x, ‖((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x‖ₑ ^ p.toReal ∂volume) ^
            (1 / p.toReal) ≤
          (∫⁻ x, (∫⁻ y, g x y ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
        (one_div_nonneg.mpr hp_toReal_pos.le)
      exact ENNReal.rpow_le_rpow (hptwise x) hp_toReal_pos.le
    exact hstep.trans (hMink.trans h_outer_bd)
  have hconv_eq :
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') =
        (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) :=
    convolution_congr (lsmul ℝ ℝ) (ae_eq_refl φN) hf'_ae
  have htransfer :
      eLpNorm (fun x => ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x) - f i x) p volume =
        eLpNorm (fun x => ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x) p volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hf'_ae] with x hx
    rw [← hconv_eq, hx]
  rwa [htransfer]

/-- Finite sup-norm `ε`-net of the mollified family `η.normed volume ⋆ f i` on `closedBall 0 R`. -/
lemma sup_norm_net_on_ball {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set ι, T.Finite ∧ ∀ i, ∃ j ∈ T,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        |(η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
         (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f j) x| ≤
          ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  set φN : E → ℝ := η.normed volume
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hφN_memLp : MemLp φN (1 - p⁻¹)⁻¹ volume :=
    hφN_cont.memLp_of_hasCompactSupport hφN_cs
  have hφN_fin : eLpNorm φN (1 - p⁻¹)⁻¹ volume ≠ ⊤ := hφN_memLp.eLpNorm_lt_top.ne
  set Mη : ℝ := (eLpNorm φN (1 - p⁻¹)⁻¹ volume).toReal * M
  set g : ι → E → ℝ := fun i x => (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x
  have h_sup_bd : ∀ i x, |g i x| ≤ Mη := by
    intro i x
    have h_bd := abs_convolution_lsmul_le hφN_cont.aestronglyMeasurable
      (hf i).aestronglyMeasurable hφN_fin (hf i).eLpNorm_lt_top.ne x
    have hfi_le : (eLpNorm (f i) p volume).toReal ≤ M := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM i)
      rwa [ENNReal.toReal_ofReal hM_pos.le] at h1
    exact h_bd.trans (mul_le_mul_of_nonneg_left hfi_le ENNReal.toReal_nonneg)
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := convolution_uniformContinuous η hf h_trans (ε / 4) hε4
  have hB_tb : TotallyBounded (Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).totallyBounded
  obtain ⟨X, hX_finite, hX_cover⟩ := Metric.totallyBounded_iff.mp hB_tb δ hδ_pos
  obtain ⟨Xfin, hXfin_eq⟩ := hX_finite.exists_finset_coe
  set τ : ℝ := ε / 4
  have hτ_pos : 0 < τ := hε4
  set bin : ℝ → ℤ := fun y => ⌊y / τ⌋
  have h_bin_close : ∀ y₁ y₂ : ℝ, bin y₁ = bin y₂ → |y₁ - y₂| ≤ τ := by
    intro y₁ y₂ heq
    have h1 := Int.floor_le (y₁ / τ)
    have h2 := Int.lt_floor_add_one (y₁ / τ)
    have h3 := Int.floor_le (y₂ / τ)
    have h4 := Int.lt_floor_add_one (y₂ / τ)
    have hcast : ((⌊y₁ / τ⌋ : ℤ) : ℝ) = ((⌊y₂ / τ⌋ : ℤ) : ℝ) := by exact_mod_cast heq
    have hsub : |y₁ / τ - y₂ / τ| < 1 := by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    rw [show y₁ / τ - y₂ / τ = (y₁ - y₂) / τ by ring, abs_div, abs_of_pos hτ_pos,
      div_lt_iff₀ hτ_pos] at hsub
    linarith
  set discr : ι → Xfin → ℤ := fun i v => bin (g i v.1)
  set discrSet : Set (Xfin → ℤ) := Set.range discr
  have hPiFinite : (Set.pi Set.univ (fun (_ : Xfin) => Set.Icc ⌊-Mη / τ⌋ ⌊Mη / τ⌋)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hdiscrSet_finite : discrSet.Finite := by
    refine hPiFinite.subset ?_
    rintro _ ⟨i, rfl⟩ v -
    have hbd := abs_le.mp (h_sup_bd i v.1)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hbd.1 hτ_pos.le),
      Int.floor_mono (div_le_div_of_nonneg_right hbd.2 hτ_pos.le)⟩
  choose repr h_repr_eq using fun φ (hφ : φ ∈ discrSet) => hφ
  set T : Set ι := (fun p : ↥discrSet => repr p.1 p.2) '' Set.univ
  have hT_finite : T.Finite := by
    have : Finite ↥discrSet := hdiscrSet_finite.to_subtype
    exact (Set.toFinite Set.univ).image _
  refine ⟨T, hT_finite, fun i => ?_⟩
  have hi_in : discr i ∈ discrSet := ⟨i, rfl⟩
  set j := repr (discr i) hi_in
  refine ⟨j, ⟨⟨discr i, hi_in⟩, Set.mem_univ _, rfl⟩, fun x hx => ?_⟩
  obtain ⟨v, hv_X, hv_close⟩ := Set.mem_iUnion₂.mp (hX_cover hx)
  have hv_X_fin : v ∈ Xfin := by
    have : v ∈ (Xfin : Set E) := hXfin_eq.symm ▸ hv_X
    exact this
  have h_dist : ‖x - v‖ < δ := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hv_close
  have h_eq_iv_jv : |g i v - g j v| ≤ ε / 4 := by
    change |g i v - g j v| ≤ τ
    apply h_bin_close
    have h1 := congr_fun (h_repr_eq (discr i) hi_in) ⟨v, hv_X_fin⟩
    exact h1.symm
  have h_eq_i : |g i x - g i v| < ε / 4 := hδ_bd i x v h_dist
  have h_eq_j : |g j v - g j x| < ε / 4 := by
    rw [abs_sub_comm]
    exact hδ_bd j x v h_dist
  calc |g i x - g j x|
      = |(g i x - g i v) + (g i v - g j v) + (g j v - g j x)| := by ring_nf
    _ ≤ |g i x - g i v| + |g i v - g j v| + |g j v - g j x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε := by linarith

/-- Finite `Lᵖ(closedBall 0 R)` net of the mollified family `η.normed volume ⋆ f i`. -/
private lemma Lp_ball_net_of_mollified {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set ι, T.Finite ∧ ∀ i, ∃ j ∈ T,
      eLpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun x =>
          (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
          (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f j) x))
        p volume ≤ ENNReal.ofReal ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp_one : 1 ≤ p := Fact.out
  have hp_toReal_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp_one
  have hp_toReal_pos : 0 < p.toReal := zero_lt_one.trans_le hp_toReal_one
  set B : Set E := Metric.closedBall (0 : E) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : (volume : Measure E) B ≠ ⊤ := (isCompact_closedBall (0 : E) R).measure_lt_top.ne
  set V : ℝ := ((volume : Measure E) B).toReal
  set Vp : ℝ := V ^ p.toReal⁻¹
  have hVp_nn : 0 ≤ Vp := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set ε' : ℝ := ε / (Vp + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨T, hT_finite, hT_bd⟩ :=
    sup_norm_net_on_ball η hf hM_pos hM h_trans R hε'_pos
  refine ⟨T, hT_finite, fun i => ?_⟩
  obtain ⟨j, hj_T, hj_sup⟩ := hT_bd i
  refine ⟨j, hj_T, ?_⟩
  set diff : E → ℝ := fun x =>
    (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x -
    (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f j) x
  have hdiff_meas : AEStronglyMeasurable diff ((volume : Measure E).restrict B) :=
    ((η.hasCompactSupport_normed.continuous_convolution_left _ η.continuous_normed
      ((hf i).locallyIntegrable hp_one)).sub
      (η.hasCompactSupport_normed.continuous_convolution_left _ η.continuous_normed
      ((hf j).locallyIntegrable hp_one))).aestronglyMeasurable
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet]
  have h_ae : ∀ᵐ x ∂((volume : Measure E).restrict B), ‖diff x‖ ≤ ε' := by
    rw [ae_restrict_iff' hB_meas]
    exact Eventually.of_forall fun x hxB => by simpa [Real.norm_eq_abs] using hj_sup x hxB
  have h_bd := eLpNorm_le_of_ae_bound (μ := (volume : Measure E).restrict B) (p := p)
    hdiff_meas h_ae
  rw [Measure.restrict_apply_univ] at h_bd
  have h_vol_pow : ((volume : Measure E) B) ^ p.toReal⁻¹ = ENNReal.ofReal Vp := by
    rw [← ENNReal.ofReal_toReal hB_fin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hp_toReal_pos.le)]
  refine h_bd.trans ?_
  rw [h_vol_pow, ← ENNReal.ofReal_mul hVp_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show Vp * ε' = ε * (Vp / (Vp + 1)) by simp [ε']; ring]
  have h_le_one : Vp / (Vp + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  nlinarith

/-! ### Main theorem -/

/-- **Kolmogorov–Riesz.** For `1 ≤ p < ∞`, a family in `Lᵖ(ℝᵈ)` is totally bounded if and only if it
is bounded, has uniform tails outside balls, and is uniformly continuous under translation. -/
theorem totallyBounded_iff_kolmogorov_riesz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume) :
    TotallyBounded (Set.range fun i => (hf i).toLp (f i)) ↔
      Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)) ∧
      HasUniformLpTails p f ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
        eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε := by
  refine ⟨fun h_tb => ⟨h_tb.isBounded, hasUniformLpTails_of_totallyBounded hp_top hf h_tb,
    uniformTranslation_of_totallyBounded hp_top hf h_tb⟩, ?_⟩
  rintro ⟨h_bdd, h_tails, h_trans⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hp_one : 1 ≤ p := Fact.out
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp h_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M := by
    intro i
    have h_norm : ‖(hf i).toLp (f i)‖ ≤ M :=
      (hM₀ ((hf i).toLp (f i)) ⟨i, rfl⟩).trans (le_max_left _ _)
    rw [Lp.norm_toLp] at h_norm
    rw [← ENNReal.ofReal_toReal (hf i).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal h_norm
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set ε' : ℝ := ε / 6
  have hε'_pos : 0 < ε' := by positivity
  set ε'_enn : ℝ≥0∞ := ENNReal.ofReal ε'
  obtain ⟨δ_M, hδ_M_pos, h_moll_bd⟩ :=
    uniform_eLpNorm_normedConvolution_sub_le hp_top hf h_trans hε'_pos
  let η : ContDiffBump (0 : E) := ⟨δ_M / 4, δ_M / 2, by positivity, by linarith⟩
  have hη_lt : η.rOut < δ_M := by change δ_M / 2 < δ_M; linarith
  obtain ⟨R, _, h_tail_bd⟩ := h_tails ε' hε'_pos
  obtain ⟨T, hT_finite, hT_bd⟩ :=
    Lp_ball_net_of_mollified hp_top η hf hM_pos hM h_trans R hε'_pos
  set toLpFn : ι → Lp ℝ p (volume : Measure E) := fun i => (hf i).toLp (f i)
  refine ⟨toLpFn '' T, hT_finite.image _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj_T, hj_bd⟩ := hT_bd i
  refine Set.mem_iUnion₂.mpr ⟨toLpFn j, ⟨j, hj_T, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
  have h_sub_ae : ⇑(toLpFn i - toLpFn j) =ᵐ[volume] fun x => f i x - f j x := by
    filter_upwards [Lp.coeFn_sub (toLpFn i) (toLpFn j), (hf i).coeFn_toLp,
      (hf j).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  rw [eLpNorm_congr_ae h_sub_ae]
  set conv : ι → E → ℝ := fun k =>
    (η.normed volume) ⋆[lsmul ℝ ℝ, (volume : Measure E)] f k
  set B : Set E := Metric.closedBall (0 : E) R
  set Bc : Set E := Bᶜ
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hBc_meas : MeasurableSet Bc := hB_meas.compl
  have h_decomp : (fun x => f i x - f j x) =
      B.indicator (fun x => f i x - f j x) + Bc.indicator (fun x => f i x - f j x) := by
    ext x
    by_cases hxB : x ∈ B
    · have hxBc : x ∉ Bc := fun h => h hxB
      simp [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxBc]
    · exact (zero_add _).symm.trans (by simp [Set.indicator_of_notMem hxB,
        Set.indicator_of_mem (show x ∈ Bc from hxB)])
  have h_triangle1 :
      eLpNorm (fun x => f i x - f j x) p volume ≤
        eLpNorm (B.indicator (fun x => f i x - f j x)) p volume +
        eLpNorm (Bc.indicator (fun x => f i x - f j x)) p volume := by
    conv_lhs => rw [h_decomp]
    exact eLpNorm_add_le hp_one
  have h_tail_i : eLpNorm (Bc.indicator (f i)) p volume ≤ ε'_enn := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBc_meas.nullMeasurableSet]
    exact (h_tail_bd i).le
  have h_tail_j : eLpNorm (Bc.indicator (f j)) p volume ≤ ε'_enn := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBc_meas.nullMeasurableSet]
    exact (h_tail_bd j).le
  have h_tail_diff :
      eLpNorm (Bc.indicator (fun x => f i x - f j x)) p volume ≤ ε'_enn + ε'_enn := by
    have h_eq : Bc.indicator (fun x => f i x - f j x) =
        Bc.indicator (f i) - Bc.indicator (f j) := by
      ext x; by_cases hx : x ∈ Bc <;> simp [hx]
    rw [h_eq]
    exact (eLpNorm_sub_le hp_one).trans (add_le_add h_tail_i h_tail_j)
  have h_B_eq : B.indicator (fun x => f i x - f j x) =
      (B.indicator (fun x => f i x - conv i x) +
       B.indicator (fun x => conv i x - conv j x)) +
      B.indicator (fun x => conv j x - f j x) := by
    ext x
    by_cases hx : x ∈ B
    · simp only [Pi.add_apply, Set.indicator_of_mem hx]
      ring
    · simp [hx]
  have h_piece_imc : eLpNorm (B.indicator (fun x => f i x - conv i x)) p volume ≤ ε'_enn := by
    refine (eLpNorm_indicator_le _ hB_meas.nullMeasurableSet).trans ?_
    have h_neg : (fun x => f i x - conv i x) = -(fun x => conv i x - f i x) := by
      ext x; exact (neg_sub _ _).symm
    rw [h_neg, eLpNorm_neg]
    exact h_moll_bd η hη_lt i
  have h_piece_cmj : eLpNorm (B.indicator (fun x => conv j x - f j x)) p volume ≤ ε'_enn :=
    (eLpNorm_indicator_le _ hB_meas.nullMeasurableSet).trans (h_moll_bd η hη_lt j)
  have h_B_bd :
      eLpNorm (B.indicator (fun x => f i x - f j x)) p volume ≤
        ε'_enn + ε'_enn + ε'_enn := by
    rw [h_B_eq]
    refine (eLpNorm_add_le hp_one).trans ?_
    refine (add_le_add (eLpNorm_add_le hp_one) le_rfl).trans ?_
    exact add_le_add (add_le_add h_piece_imc hj_bd) h_piece_cmj
  have h_total :
      eLpNorm (fun x => f i x - f j x) p volume ≤ ENNReal.ofReal (5 * ε') := by
    have h_5_eq : (ε'_enn + ε'_enn + ε'_enn) + (ε'_enn + ε'_enn) = ENNReal.ofReal (5 * ε') := by
      dsimp only [ε'_enn]
      rw [← ENNReal.ofReal_add hε'_pos.le hε'_pos.le,
        ← ENNReal.ofReal_add (by positivity) hε'_pos.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [← h_5_eq]
    exact h_triangle1.trans (add_le_add h_B_bd h_tail_diff)
  have h_real_le : (eLpNorm (fun x => f i x - f j x) p volume).toReal ≤ 5 * ε' := by
    have h_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_total
    rwa [ENNReal.toReal_ofReal (by positivity)] at h_le
  have h_5_lt : 5 * ε' < ε := by simp [ε']; linarith
  linarith

end AnalysisBase.Lp
