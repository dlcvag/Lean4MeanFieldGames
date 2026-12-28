/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.KolmogorovRiesz

/-!
# The sufficient Kolmogorov–Riesz criterion in `L∞`

A bounded family with uniformly small tails and uniformly small translations is totally bounded
in `L∞(ℝᵈ)`. Uniform translation continuity gives approximation by a single mollifier at each
tolerance. The mollified family then admits a finite sup-norm net on a closed ball.

This is a project extension of the finite-exponent criterion in Brezis, Corollary 4.27.
Only the sufficient direction is claimed: compact sets in `L∞` need not have vanishing tails
or uniform translation continuity.
-/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace AnalysisBase.Lp

/-- Uniform translation continuity in `L∞` gives uniform approximation by convolution with any
normalized bump of sufficiently small support. -/
private lemma uniform_eLpNorm_normedConvolution_sub_le_top {d : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) ⊤ volume)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) ⊤ volume < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))), η.rOut < δ → ∀ i,
      eLpNorm (fun x =>
        (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure (EuclideanSpace ℝ (Fin d)))] f i) x -
          f i x) ⊤ volume ≤ ENNReal.ofReal ε := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, hδ_pos, hδ⟩ := h_trans ε hε
  refine ⟨δ, hδ_pos, fun η hη i => ?_⟩
  let φ : E → ℝ := η.normed volume
  let g : E → ℝ := (hf i).aestronglyMeasurable.mk (f i)
  have hg : Measurable g := (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] f i := (hf i).aestronglyMeasurable.ae_eq_mk.symm
  have hg_mem : MemLp g ⊤ volume := (hf i).ae_eq hg_ae.symm
  have hφ : Continuous φ := η.continuous_normed
  have hφ_nn : ∀ y, 0 ≤ φ y := η.nonneg_normed
  -- The exceptional set of x may depend on the translation y. Swap the two a.e. quantifiers
  -- for the jointly measurable, bump-weighted inequality before taking the average in y.
  have hprod : MeasurableSet {z : E × E |
      φ z.2 * |g (z.1 - z.2) - g z.1| ≤ φ z.2 * ε} :=
    measurableSet_le ((hφ.measurable.comp measurable_snd).mul
      (((hg.comp (measurable_fst.sub measurable_snd)).sub (hg.comp measurable_fst)).abs))
      ((hφ.measurable.comp measurable_snd).mul_const ε)
  have hxy : ∀ᵐ x ∂(volume : Measure E), ∀ᵐ y ∂(volume : Measure E),
      φ y * |g (x - y) - g x| ≤ φ y * ε := by
    apply (Measure.ae_ae_comm hprod).mpr
    refine Eventually.of_forall fun y => ?_
    by_cases hy : φ y = 0
    · simp [hy]
    have hy_support : y ∈ Function.support (η.normed volume) := hy
    rw [η.support_normed_eq, Metric.mem_ball, dist_zero_right] at hy_support
    have hshift := hδ (-y) (by simpa only [norm_neg] using hy_support.trans hη) i
    have hshift_ae : (fun x => g (x - y)) =ᵐ[volume] (fun x => f i (x - y)) :=
      (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hg_ae
    filter_upwards [hshift_ae, hg_ae,
      ae_le_eLpNormEssSup (μ := volume) (f := fun x : E => f i (x + -y) - f i x)]
      with x hxy hx hbound
    apply mul_le_mul_of_nonneg_left _ (hφ_nn y)
    rw [hxy, hx, sub_eq_add_neg x y]
    have h := hbound.trans (eLpNormEssSup_le_eLpNorm_top.trans hshift.le)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε.le] at h
  have hconv : (φ ⋆[lsmul ℝ ℝ, (volume : Measure E)] g) =
      (φ ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) :=
    convolution_congr (lsmul ℝ ℝ) (ae_eq_refl φ) hg_ae
  have hg_loc := hg_mem.locallyIntegrable (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)
  have hdiff : AEStronglyMeasurable
      (fun x => (φ ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x - f i x) volume :=
    (η.hasCompactSupport_normed.continuous_convolution_left _ hφ
      ((hf i).locallyIntegrable le_top)).aestronglyMeasurable.sub (hf i).aestronglyMeasurable
  rw [eLpNorm_exponent_top hdiff]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hxy, hg_ae] with x hx hxg
  change ‖(φ ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x - f i x‖ ≤ ε
  rw [← hconv, ← hxg]
  have h1 : Integrable (fun y => φ y * g (x - y)) volume :=
    η.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) hφ hg_loc x
  have h2 : Integrable (fun y => φ y * g x) volume := η.integrable_normed.mul_const _
  have hmass (c : ℝ) : (∫ y, φ y * c ∂(volume : Measure E)) = c := by
    rw [integral_mul_const, show φ = η.normed volume from rfl, η.integral_normed, one_mul]
  have hsub : (φ ⋆[lsmul ℝ ℝ, (volume : Measure E)] g) x - g x =
      ∫ y, φ y * (g (x - y) - g x) ∂volume := by
    simp_rw [mul_sub]
    rw [integral_sub h1 h2, hmass, convolution_lsmul]
    rfl
  rw [hsub, ← hmass ε]
  apply norm_integral_le_of_norm_le (η.integrable_normed.mul_const ε)
  filter_upwards [hx] with y hy
  change φ y * |g (x - y) - g x| ≤ φ y * ε at hy
  change ‖φ y * (g (x - y) - g x)‖ ≤ φ y * ε
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn y)] using hy

/-- A finite `L∞` net follows from uniform mollification, a sup-norm net on a ball, and small
`L∞` tails outside that ball. The centers are members of the original family. -/
private lemma Lp_top_net_of_mollified {d : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) ⊤ volume)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ i, eLpNorm (f i) ⊤ volume ≤ ENNReal.ofReal M)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) ⊤ volume < ENNReal.ofReal ε)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h_tail : ∀ i, eLpNorm (f i) ⊤
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) < ENNReal.ofReal ε) :
    ∃ T : Set ι, T.Finite ∧ ∀ i, ∃ j ∈ T,
      eLpNorm (fun x => f i x - f j x) ⊤ volume ≤ ENNReal.ofReal (3 * ε) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, hδ, h_moll⟩ := uniform_eLpNorm_normedConvolution_sub_le_top hf h_trans hε
  let η : ContDiffBump (0 : E) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hη : η.rOut < δ := by change δ / 2 < δ; linarith
  obtain ⟨T, hT_fin, hT⟩ := sup_norm_net_on_ball η hf hM_pos hM h_trans R hε
  refine ⟨T, hT_fin, fun i => ?_⟩
  obtain ⟨j, hjT, hj⟩ := hT i
  refine ⟨j, hjT, ?_⟩
  let B : Set E := Metric.closedBall 0 R
  have hB : MeasurableSet B := measurableSet_closedBall
  let conv : ι → E → ℝ := fun k => η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f k
  have hconv (k : ι) : Continuous (conv k) :=
    η.hasCompactSupport_normed.continuous_convolution_left _ η.continuous_normed
      ((hf k).locallyIntegrable le_top)
  have h_mid : eLpNorm (fun x => conv i x - conv j x) ⊤ (volume.restrict B) ≤
      ENNReal.ofReal ε := by
    have hmeas : AEStronglyMeasurable (fun x => conv i x - conv j x) (volume.restrict B) :=
      ((hconv i).sub (hconv j)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hmeas]
    apply eLpNormEssSup_le_of_ae_bound
    rw [ae_restrict_iff' hB]
    exact Eventually.of_forall fun x hx => by simpa only [Real.norm_eq_abs] using hj x hx
  have h_left : eLpNorm (fun x => f i x - conv i x) ⊤ (volume.restrict B) ≤
      ENNReal.ofReal ε := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    change eLpNorm (f i - conv i) ⊤ volume ≤ ENNReal.ofReal ε
    rw [eLpNorm_sub_comm]
    exact h_moll η hη i
  have h_right : eLpNorm (fun x => conv j x - f j x) ⊤ (volume.restrict B) ≤
      ENNReal.ofReal ε :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h_moll η hη j)
  have h_inside : eLpNorm (fun x => f i x - f j x) ⊤ (volume.restrict B) ≤
      ENNReal.ofReal (3 * ε) := by
    have h_eq : (fun x => f i x - f j x) =
        ((fun x => f i x - conv i x) + (fun x => conv i x - conv j x)) +
          (fun x => conv j x - f j x) := by
      ext x
      simp only [Pi.add_apply]
      ring
    calc eLpNorm (fun x => f i x - f j x) ⊤ (volume.restrict B)
        = eLpNorm (((fun x => f i x - conv i x) + (fun x => conv i x - conv j x)) +
            (fun x => conv j x - f j x)) ⊤ (volume.restrict B) := by rw [← h_eq]
      _ ≤ (eLpNorm (fun x => f i x - conv i x) ⊤ (volume.restrict B) +
            eLpNorm (fun x => conv i x - conv j x) ⊤ (volume.restrict B)) +
            eLpNorm (fun x => conv j x - f j x) ⊤ (volume.restrict B) :=
        (eLpNorm_add_le le_top).trans (add_le_add (eLpNorm_add_le le_top) le_rfl)
      _ ≤ (ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε :=
        add_le_add (add_le_add h_left h_mid) h_right
      _ = ENNReal.ofReal (3 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le,
          ← ENNReal.ofReal_add (by positivity) hε.le]
        congr 1
        ring
  have h_outside : eLpNorm (fun x => f i x - f j x) ⊤ (volume.restrict Bᶜ) ≤
      ENNReal.ofReal (3 * ε) := by
    calc eLpNorm (fun x => f i x - f j x) ⊤ (volume.restrict Bᶜ)
        ≤ eLpNorm (f i) ⊤ (volume.restrict Bᶜ) +
            eLpNorm (f j) ⊤ (volume.restrict Bᶜ) := eLpNorm_sub_le le_top
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add (h_tail i).le (h_tail j).le
      _ ≤ ENNReal.ofReal (3 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hε.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have h_split := eLpNorm_top_piecewise (μ := (volume : Measure E)) (fun x => f i x - f j x)
    (fun x => f i x - f j x) hB.nullMeasurableSet
  rw [Set.piecewise_same] at h_split
  rw [h_split]
  exact max_le h_inside h_outside

/-- The sufficient Kolmogorov–Riesz criterion at `p = ∞`: boundedness, uniform tails, and
uniform translation continuity imply total boundedness in `L∞(ℝᵈ)`. -/
theorem totallyBounded_of_kolmogorov_riesz_top {d : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) ⊤ volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_tails : HasUniformLpTails ⊤ f)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) ⊤ volume < ENNReal.ofReal ε) :
    TotallyBounded (Set.range fun i => (hf i).toLp (f i)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp h_bdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM : ∀ i, eLpNorm (f i) ⊤ volume ≤ ENNReal.ofReal M := by
    intro i
    have h_norm : ‖(hf i).toLp (f i)‖ ≤ M :=
      (hM₀ ((hf i).toLp (f i)) ⟨i, rfl⟩).trans (le_max_left _ _)
    rw [Lp.norm_toLp] at h_norm
    rw [← ENNReal.ofReal_toReal (hf i).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal h_norm
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨R, _, hR⟩ := h_tails (ε / 4) hε'
  obtain ⟨T, hT_fin, hT⟩ := Lp_top_net_of_mollified hf hM_pos hM h_trans R hε' hR
  let toLpFn : ι → Lp ℝ ⊤ (volume : Measure E) := fun i => (hf i).toLp (f i)
  refine ⟨toLpFn '' T, hT_fin.image _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hjT, hj⟩ := hT i
  refine Set.mem_iUnion₂.mpr ⟨toLpFn j, ⟨j, hjT, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
  have h_sub_ae : ⇑(toLpFn i - toLpFn j) =ᵐ[volume] fun x => f i x - f j x := by
    filter_upwards [Lp.coeFn_sub (toLpFn i) (toLpFn j), (hf i).coeFn_toLp,
      (hf j).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  rw [eLpNorm_congr_ae h_sub_ae]
  have h_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
  rw [ENNReal.toReal_ofReal (by positivity)] at h_real
  linarith

end AnalysisBase.Lp
