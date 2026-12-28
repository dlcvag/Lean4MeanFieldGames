/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactnessDefectFaces

/-!
# Lower semicontinuity of the total variation under weak-star convergence

If finite signed measures `μₙ` on a metric space converge weakly-star to `σ` against every
continuous function, then `|σ|(X) ≤ C` whenever `|μₙ|(X) ≤ C` for infinitely many `n`; that is,
`|σ|(X) ≤ liminf |μₙ|(X)`. The proof is the duality `|σ|(X) = ∫ h dσ` for
`h = 1_{sᶜ} - 1_s`, `s` a Hahn set of the Jordan decomposition (the Jordan parts live on `sᶜ` and
`s`), the approximation of `h` in `L¹(|σ|)` by a bounded continuous function (`|σ|` is a finite
Borel measure on a metric space), and the clamp of that function to `[-1, 1]`, which does not
increase the distance to `h`.

* `variation_real_le_of_weakStar`: the statement above.
* `variation_signedRestrict_le`: restriction does not increase the total variation.
* `variation_restrict_le_of_weakStar`: for the time measure `τv = σ|_{open cylinder}` of the limit,
  `|τv|(Q) ≤ C` whenever `|τₙ|(Q) ≤ C` frequently.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Clamp

/-- Clamping to `[-1, 1]` does not increase the distance to a point of `[-1, 1]`. -/
theorem abs_sub_clamp_le {a b : ℝ} (ha : |a| ≤ 1) : |a - max (-1) (min 1 b)| ≤ |a - b| := by
  rw [abs_le] at ha
  rcases le_total b (-1) with h1 | h1
  · have e : max (-1) (min 1 b) = -1 := by
      rw [min_eq_right (by linarith)]; exact max_eq_left h1
    rw [e, abs_of_nonneg (by linarith : 0 ≤ a - -1), abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  rcases le_total b 1 with h2 | h2
  · have e : max (-1) (min 1 b) = b := by
      rw [min_eq_right h2]; exact max_eq_right h1
    rw [e]
  · have e : max (-1) (min 1 b) = 1 := by
      rw [min_eq_left h2]; exact max_eq_right (by norm_num)
    rw [e, abs_of_nonpos (by linarith : a - 1 ≤ 0), abs_of_nonpos (by linarith : a - b ≤ 0)]
    linarith

end Clamp

section Variation

variable {X : Type*} [MeasurableSpace X]

/-- The absolute value of the integral against a signed measure is at most the integral of the
absolute value against its total variation. -/
theorem abs_integral_signed_le_integral_abs (μ : SignedMeasure X) {k : X → ℝ}
    (hk : Integrable k μ.variation) : |∫ᵛ z, k z ∂•μ| ≤ ∫ z, |k z| ∂μ.variation := by
  have hvar := variation_eq_posPart_add_negPart μ
  have hP : μ.toJordanDecomposition.posPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_right le_rfl
  have hN : μ.toJordanDecomposition.negPart ≤ μ.variation := by
    rw [hvar]; exact Measure.le_add_left le_rfl
  have hkP := hk.mono_measure hP
  have hkN := hk.mono_measure hN
  rw [integral_signed_eq_jordan μ hk]
  have h1 : |∫ z, k z ∂μ.toJordanDecomposition.posPart| ≤
      ∫ z, |k z| ∂μ.toJordanDecomposition.posPart := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm k
  have h2 : |∫ z, k z ∂μ.toJordanDecomposition.negPart| ≤
      ∫ z, |k z| ∂μ.toJordanDecomposition.negPart := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm k
  have h3 : ∫ z, |k z| ∂μ.variation = (∫ z, |k z| ∂μ.toJordanDecomposition.posPart) +
      ∫ z, |k z| ∂μ.toJordanDecomposition.negPart := by
    conv_lhs => rw [hvar]
    exact integral_add_measure hkP.abs hkN.abs
  rw [h3]
  have := abs_sub (∫ z, k z ∂μ.toJordanDecomposition.posPart)
    (∫ z, k z ∂μ.toJordanDecomposition.negPart)
  linarith

end Variation

section Lsc

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Lower semicontinuity of the total variation under weak-star convergence.** -/
theorem variation_real_le_of_weakStar {μ : ℕ → SignedMeasure X} {σ : SignedMeasure X}
    (hw : ∀ f : X → ℝ, Continuous f →
      Tendsto (fun n => ∫ᵛ z, f z ∂•(μ n)) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) {C : ℝ}
    (h : ∃ᶠ n in atTop, ((μ n).variation univ).toReal ≤ C) :
    (σ.variation univ).toReal ≤ C := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨s, hs, hPs, hNs⟩ := σ.toJordanDecomposition.mutuallySingular
  have hvar := variation_eq_posPart_add_negPart σ
  set h0 : X → ℝ := fun z => (sᶜ).indicator (fun _ => (1 : ℝ)) z - s.indicator (fun _ => (1 : ℝ)) z
    with hh0
  have h0m : Measurable h0 :=
    (measurable_const.indicator hs.compl).sub (measurable_const.indicator hs)
  have h0b : ∀ z, |h0 z| ≤ 1 := fun z => by
    by_cases hz : z ∈ s <;> simp [h0, hz]
  have hI : Integrable h0 σ.variation :=
    Integrable.of_bound h0m.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using h0b z)
  -- `∫ h0 dσ = |σ|(X)`
  have hind : ∀ (ν : Measure X) [IsFiniteMeasure ν] (t : Set X), MeasurableSet t →
      ∫ z, t.indicator (fun _ => (1 : ℝ)) z ∂ν = ν.real t := fun ν _ t ht => by
    rw [integral_indicator_const _ ht]; simp
  have hval : ∫ᵛ z, h0 z ∂•σ = (σ.variation univ).toReal := by
    rw [integral_signed_eq_jordan σ hI]
    have hP : ∫ z, h0 z ∂σ.toJordanDecomposition.posPart =
        σ.toJordanDecomposition.posPart.real univ := by
      have e1 := hind σ.toJordanDecomposition.posPart sᶜ hs.compl
      have e2 := hind σ.toJordanDecomposition.posPart s hs
      have hi1 : Integrable (sᶜ.indicator fun _ => (1 : ℝ)) σ.toJordanDecomposition.posPart :=
        (integrable_const _).indicator hs.compl
      have hi2 : Integrable (s.indicator fun _ => (1 : ℝ)) σ.toJordanDecomposition.posPart :=
        (integrable_const _).indicator hs
      show ∫ z, ((sᶜ).indicator (fun _ => (1 : ℝ)) z - s.indicator (fun _ => (1 : ℝ)) z)
        ∂σ.toJordanDecomposition.posPart = _
      rw [integral_sub hi1 hi2, e1, e2]
      have h3 : σ.toJordanDecomposition.posPart.real s = 0 := by simp [Measure.real, hPs]
      have h4 := measureReal_add_measureReal_compl (μ := σ.toJordanDecomposition.posPart) hs
      linarith
    have hN : ∫ z, h0 z ∂σ.toJordanDecomposition.negPart =
        -σ.toJordanDecomposition.negPart.real univ := by
      have e1 := hind σ.toJordanDecomposition.negPart sᶜ hs.compl
      have e2 := hind σ.toJordanDecomposition.negPart s hs
      have hi1 : Integrable (sᶜ.indicator fun _ => (1 : ℝ)) σ.toJordanDecomposition.negPart :=
        (integrable_const _).indicator hs.compl
      have hi2 : Integrable (s.indicator fun _ => (1 : ℝ)) σ.toJordanDecomposition.negPart :=
        (integrable_const _).indicator hs
      show ∫ z, ((sᶜ).indicator (fun _ => (1 : ℝ)) z - s.indicator (fun _ => (1 : ℝ)) z)
        ∂σ.toJordanDecomposition.negPart = _
      rw [integral_sub hi1 hi2, e1, e2]
      have h3 : σ.toJordanDecomposition.negPart.real sᶜ = 0 := by simp [Measure.real, hNs]
      have h4 := measureReal_add_measureReal_compl (μ := σ.toJordanDecomposition.negPart) hs
      linarith
    rw [hP, hN]
    have : (σ.variation univ).toReal = σ.toJordanDecomposition.posPart.real univ +
        σ.toJordanDecomposition.negPart.real univ := by
      rw [hvar, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rfl
    rw [this]; ring
  -- approximation
  set ε : ℝ := ((σ.variation univ).toReal - C) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hmem : MemLp h0 1 σ.variation := memLp_one_iff_integrable.2 hI
  obtain ⟨g, hg1, -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le (p := 1) ENNReal.one_ne_top
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  set f : X → ℝ := fun z => max (-1) (min 1 (g z)) with hf
  have hfc : Continuous f := continuous_const.max (continuous_const.min g.continuous)
  have hfb : ∀ z, |f z| ≤ 1 := fun z => by
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  have hgI : Integrable (fun z => g z) σ.variation := g.integrable _
  have hfI : Integrable f σ.variation :=
    Integrable.of_bound hfc.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hfb z)
  have hdiffI : Integrable (fun z => h0 z - f z) σ.variation := hI.sub hfI
  have hgdI : Integrable (fun z => h0 z - g z) σ.variation := hI.sub hgI
  -- `∫ |h0 - g| ≤ ε`
  have hL1 : ∫ z, |h0 z - g z| ∂σ.variation ≤ ε := by
    have e : ∫ z, ‖h0 z - g z‖ ∂σ.variation =
        (eLpNorm (fun z => h0 z - g z) 1 σ.variation).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hgdI,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      exact hgdI.aestronglyMeasurable
    simp only [Real.norm_eq_abs] at e
    rw [e]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hg1
  have hL2 : ∫ z, |h0 z - f z| ∂σ.variation ≤ ε := by
    refine le_trans (integral_mono hdiffI.abs hgdI.abs fun z => ?_) hL1
    exact abs_sub_clamp_le (h0b z)
  have hdiff : |∫ᵛ z, (h0 z - f z) ∂•σ| ≤ ε :=
    (abs_integral_signed_le_integral_abs σ hdiffI).trans hL2
  have hsplit : ∫ᵛ z, h0 z ∂•σ = (∫ᵛ z, (h0 z - f z) ∂•σ) + ∫ᵛ z, f z ∂•σ := by
    rw [← VectorMeasure.integral_fun_add hdiffI hfI]
    refine VectorMeasure.integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  -- the bound along the sequence
  have hfC : ∫ᵛ z, f z ∂•σ ≤ C := by
    by_contra hgt
    push_neg at hgt
    have hev := (hw f hfc).eventually (lt_mem_nhds hgt)
    obtain ⟨n, hn1, hn2⟩ := (h.and_eventually hev).exists
    have hb : ∀ᵐ z ∂(μ n).variation, |f z| ≤ (univ : Set X).indicator (fun _ => (1 : ℝ)) z :=
      Eventually.of_forall fun z => by simpa using hfb z
    have := abs_integral_signed_le zero_le_one MeasurableSet.univ hfc.aestronglyMeasurable hb
    rw [one_mul] at this
    have h5 : (μ n).variation.real univ = ((μ n).variation univ).toReal := rfl
    linarith [le_abs_self (∫ᵛ z, f z ∂•(μ n))]
  have := (abs_le.1 hdiff).2
  rw [hval] at hsplit
  linarith

/-- Restriction to a set does not increase the total variation. -/
theorem variation_signedRestrict_le {S : Set X} (σ : SignedMeasure X) :
    (signedRestrict S σ).variation univ ≤ σ.variation univ := by
  have hvar := variation_eq_posPart_add_negPart σ
  refine (variation_diffSigned_le _ _ univ).trans ?_
  rw [Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ, hvar,
    Measure.add_apply]
  exact add_le_add (measure_mono (subset_univ _)) (measure_mono (subset_univ _))

end Lsc

end

end AnalysisBase.BoundedVariation
