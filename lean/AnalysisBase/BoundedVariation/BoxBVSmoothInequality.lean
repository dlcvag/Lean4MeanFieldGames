/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Inequalities determined by nonnegative smooth tests

On a finite-dimensional real normed space `X` with an additive Haar measure `μ`:

* `boxBV_exists_smooth_cutoff`: for a compact set `K` inside an open set `W` there is a smooth
  function with values in `[0,1]`, equal to `1` on `K`, with compact support inside `W`
  (a mollified indicator of a thickening of `K`);
* `boxBV_ae_nonpos_of_smooth_tests_measure`: if a measure `ρ` is carried by an open set `U`,
  `h ∈ L¹(ρ)` and `∫ ψ h dρ ≤ 0` for every smooth `ψ ≥ 0` with compact support in `U`, then
  `h ≤ 0` `ρ`-almost everywhere;
* `boxBV_ae_nonpos_of_smooth_tests`: its case `ρ = μ|_U`: if `h` is integrable on an open set
  `U` and `∫_U ψ h ≤ 0` for every smooth `ψ ≥ 0` with compact support in `U`, then `h ≤ 0` almost
  everywhere on `U` (the one-sided fundamental lemma of the calculus of variations; the equality
  version is `boxBV_ae_zero_of_smooth_tests`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

section Cutoff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **A smooth cutoff.** For a compact set `K` inside an open set `W` there is a smooth function
with values in `[0,1]`, equal to `1` on `K`, with compact support inside `W`. -/
theorem boxBV_exists_smooth_cutoff {W K : Set X} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ ψ : X → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W ∧
      (∀ x ∈ K, ψ x = 1) ∧ ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := by
  let μ : Measure X := Measure.addHaar
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  set K' : Set X := cthickening (δ / 2) K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  set χ : X → ℝ := K'.indicator (fun _ => (1 : ℝ)) with hχ
  have hχint : Integrable χ μ := by
    rw [hχ, integrable_indicator_iff hK'c.isClosed.measurableSet]
    exact integrableOn_const hK'c.measure_lt_top.ne
  have hχloc : LocallyIntegrable χ μ := hχint.locallyIntegrable
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro hK'c fun x hx => indicator_of_notMem hx _
  let φ : ContDiffBump (0 : X) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  have hφout : φ.rOut = δ / 4 := rfl
  refine ⟨(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] χ : X → ℝ),
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hχloc,
    φ.hasCompactSupport_normed.convolution _ hχc, ?_, fun x hx => ?_, fun x => ?_⟩
  · have hsub : Function.support (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] χ) ⊆
        cthickening δ K := by
      refine (support_convolution_subset _).trans ?_
      rintro _ ⟨y, hy, z, hz, rfl⟩
      rw [φ.support_normed_eq] at hy
      have hzK' : z ∈ K' := by
        by_contra hzn
        exact hz (indicator_of_notMem hzn _)
      have h1 : ‖y‖ < δ / 4 := by simpa [hφout] using hy
      have hx : y + z ∈ cthickening (δ / 4) K' :=
        mem_cthickening_of_dist_le (y + z) z _ K' hzK' (by
          rw [dist_eq_norm, add_sub_cancel_right]; exact h1.le)
      have := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ δ / 4)
        (by positivity : (0 : ℝ) ≤ δ / 2) K hx
      exact cthickening_mono (by linarith) K this
    exact (closure_minimal hsub isClosed_cthickening).trans hδW
  · have hz : ∀ x' ∈ ball x φ.rOut, χ x' = χ x := by
      intro x' hx'
      have hxK' : x ∈ K' := self_subset_cthickening _ hx
      have h1 : x' ∈ K' := mem_cthickening_of_dist_le x' x _ K hx (by
        have := mem_ball.1 hx'
        rw [hφout] at this
        linarith)
      rw [hχ, indicator_of_mem h1, indicator_of_mem hxK']
    rw [φ.normed_convolution_eq_right hz, hχ, indicator_of_mem (self_subset_cthickening _ hx)]
  · have hnn : ∀ y, 0 ≤ φ.normed μ y := fun y => φ.nonneg_normed y
    have hint : ∀ x : X, (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] χ) x =
        ∫ y, φ.normed μ y * χ (x - y) ∂μ := fun x => by
      simp [convolution_def]
    rw [hint]
    have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y => by
      by_cases hy : y ∈ K'
      · simp [hχ, hy]
      · simp [hχ, hy]
    have hi : Integrable (fun y => φ.normed μ y * χ (x - y)) μ := by
      refine (φ.integrable_normed (μ := μ)).mul_bdd (c := 1) ?_ ?_
      · exact (hχloc.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left μ x))
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2
    refine ⟨integral_nonneg fun y => mul_nonneg (hnn y) (hχ01 _).1, ?_⟩
    calc ∫ y, φ.normed μ y * χ (x - y) ∂μ ≤ ∫ y, φ.normed μ y ∂μ :=
          integral_mono hi φ.integrable_normed fun y => by
            simpa using mul_le_mul_of_nonneg_left (hχ01 (x - y)).2 (hnn y)
      _ = 1 := φ.integral_normed

end Cutoff

section Inequality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- A restricted measure gives no mass to the complement. -/
private theorem restrict_compl_self_eq_zero {μ : Measure X} {U : Set X} (hU : IsOpen U) :
    μ.restrict U Uᶜ = 0 := by
  rw [Measure.restrict_apply hU.measurableSet.compl]
  simp

/-- The measurable case of `boxBV_ae_nonpos_of_smooth_tests_measure`. -/
theorem boxBV_ae_nonpos_of_smooth_tests_measure_measurable {ρ : Measure X}
    {U : Set X} (hU : IsOpen U) (hρU : ρ Uᶜ = 0) {h : X → ℝ} (hhm : Measurable h)
    (hh : Integrable h ρ)
    (hle : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x, ψ x * h x ∂ρ ≤ 0) : h ≤ᵐ[ρ] 0 := by
  classical
  set E : Set X := {x | 0 < h x} ∩ U with hE
  have hEm : MeasurableSet E := (measurableSet_lt measurable_const hhm).inter hU.measurableSet
  set ν : Measure X := ρ.withDensity (fun x => ENNReal.ofReal |h x|) with hν
  have hνfin : ν univ < ⊤ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hh.norm.lintegral_lt_top
    simpa [Real.norm_eq_abs, ofReal_norm_eq_enorm] using this
  haveI : IsFiniteMeasure ν := ⟨hνfin⟩
  haveI : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  -- the mass of `|h|`
  have hmass : ∀ S : Set X, MeasurableSet S → ν S = ENNReal.ofReal (∫ x in S, |h x| ∂ρ) := by
    intro S hS
    rw [hν, withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal hh.abs.integrableOn
      (Eventually.of_forall fun x => abs_nonneg _)]
  have key : ∀ ε : ℝ, 0 < ε → ∫ x in E, h x ∂ρ ≤ 2 * ε := by
    intro ε hε
    have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨K, hKE, hKc, hKlt⟩ := hEm.exists_isCompact_lt_add (measure_ne_top ν E) hε'
    obtain ⟨V, hKV, hVo, hVlt⟩ := Set.exists_isOpen_lt_add K (measure_ne_top ν K) hε'
    set W : Set X := V ∩ U with hW
    have hWo : IsOpen W := hVo.inter hU
    have hKW : K ⊆ W := fun x hx => ⟨hKV hx, (hKE hx).2⟩
    obtain ⟨ψ, hψs, hψc, hψW, hψ1, hψI⟩ := boxBV_exists_smooth_cutoff hWo hKc hKW
    have hψU : tsupport ψ ⊆ U := hψW.trans inter_subset_right
    have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψI x).1
    have h1 := hle ψ hψs hψc hψU hψ0
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    have hWKm : MeasurableSet (W \ K) := hWo.measurableSet.diff hKm
    -- integrability
    have hψi : Integrable (fun x => ψ x * h x) ρ := by
      refine hh.bdd_mul (c := 1) ?_ ?_
      · exact hψs.continuous.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]; exact (hψI x).2
    have hind1 : Integrable (K.indicator h) ρ := hh.indicator hKm
    have hind2 : Integrable ((W \ K).indicator (fun x => |h x|)) ρ := hh.abs.indicator hWKm
    have hpt : ∀ x, K.indicator h x - (W \ K).indicator (fun x => |h x|) x ≤ ψ x * h x := by
      intro x
      by_cases hxK : x ∈ K
      · have : x ∉ W \ K := fun hx => hx.2 hxK
        simp [indicator_of_mem hxK, indicator_of_notMem this, hψ1 x hxK]
      · by_cases hxW : x ∈ W
        · have hx : x ∈ W \ K := ⟨hxW, hxK⟩
          simp only [indicator_of_notMem hxK, indicator_of_mem hx, zero_sub]
          have := hψI x
          have hab : |h x| ≤ |h x| := le_rfl
          have h2 : -|h x| ≤ h x := neg_abs_le _
          have h3 : ψ x * (-|h x|) ≤ ψ x * h x := mul_le_mul_of_nonneg_left h2 this.1
          nlinarith [abs_nonneg (h x), this.1, this.2]
        · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hxW (hψW hx))
          have hx2 : x ∉ W \ K := fun hx => hxW hx.1
          simp [indicator_of_notMem hxK, indicator_of_notMem hx2, this]
    have h2 : ∫ x, (K.indicator h x - (W \ K).indicator (fun x => |h x|) x) ∂ρ ≤
        ∫ x, ψ x * h x ∂ρ := integral_mono (hind1.sub hind2) hψi hpt
    rw [integral_sub hind1 hind2, integral_indicator hKm, integral_indicator hWKm] at h2
    -- the masses
    have hWK : ν (W \ K) < ENNReal.ofReal ε := by
      rw [measure_diff hKW hKm.nullMeasurableSet (measure_ne_top ν K)]
      have hWV : ν W ≤ ν V := measure_mono inter_subset_left
      refine ENNReal.sub_lt_of_lt_add (measure_mono hKW) ?_
      calc ν W ≤ ν V := hWV
        _ < ν K + ENNReal.ofReal ε := hVlt
        _ = ENNReal.ofReal ε + ν K := add_comm _ _
    have hEK : ν (E \ K) < ENNReal.ofReal ε := by
      rw [measure_diff hKE hKm.nullMeasurableSet (measure_ne_top ν K)]
      refine ENNReal.sub_lt_of_lt_add (measure_mono hKE) ?_
      calc ν E < ν K + ENNReal.ofReal ε := hKlt
        _ = ENNReal.ofReal ε + ν K := add_comm _ _
    have hm1 : ∫ x in W \ K, |h x| ∂ρ < ε := by
      have := hWK
      rw [hmass _ hWKm] at this
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 this
    have hm2 : ∫ x in E \ K, |h x| ∂ρ < ε := by
      have := hEK
      rw [hmass _ (hEm.diff hKm)] at this
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 this
    have hK1 : ∫ x in K, h x ∂ρ ≤ ε := by
      have : (∫ x in K, h x ∂ρ) - ∫ x in W \ K, |h x| ∂ρ ≤ 0 := by
        linarith
      linarith
    have hsplit : ∫ x in E, h x ∂ρ = (∫ x in K, h x ∂ρ) + ∫ x in E \ K, h x ∂ρ := by
      have := setIntegral_sdiff hKm hh.integrableOn hKE
      linarith
    have hEK2 : ∫ x in E \ K, h x ∂ρ ≤ ∫ x in E \ K, |h x| ∂ρ :=
      setIntegral_mono (hh.integrableOn.mono_set sdiff_subset)
        (hh.abs.integrableOn.mono_set sdiff_subset) fun x => le_abs_self _
    linarith
  have hEle : ∫ x in E, h x ∂ρ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (by positivity)
    linarith
  have hE0 : 0 ≤ ∫ x in E, h x ∂ρ :=
    setIntegral_nonneg hEm fun x hx => hx.1.le
  have hz : ∫ x in E, h x ∂ρ = 0 := le_antisymm hEle hE0
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae (μ := ρ) (s := E)
    ((ae_restrict_iff' hEm).2 (Eventually.of_forall fun x hx => hx.1.le)) hh.integrableOn).1 hz
  rw [Filter.EventuallyEq, ae_restrict_iff' hEm] at hzero
  filter_upwards [hzero, (ae_iff.2 hρU : ∀ᵐ x ∂ρ, x ∈ U)] with x hx hxU
  by_contra hpos
  have hpos' : 0 < h x := not_le.1 hpos
  have := hx ⟨hpos', hxU⟩
  simp at this
  linarith

/-- **One-sided fundamental lemma for a measure carried by an open set.** If `ρ` is carried by an
open set `U` (`ρ Uᶜ = 0`), `h ∈ L¹(ρ)` and `∫ ψ h dρ ≤ 0` for every smooth `ψ ≥ 0` with compact
support in `U`, then `h ≤ 0` `ρ`-almost everywhere. No finiteness of `ρ` is needed: the proof uses
inner and outer regularity of the finite measure `ρ.withDensity |h|`. -/
theorem boxBV_ae_nonpos_of_smooth_tests_measure {ρ : Measure X}
    {U : Set X} (hU : IsOpen U) (hρU : ρ Uᶜ = 0) {h : X → ℝ} (hh : Integrable h ρ)
    (hle : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x, ψ x * h x ∂ρ ≤ 0) : h ≤ᵐ[ρ] 0 := by
  set h' : X → ℝ := hh.aestronglyMeasurable.mk h with hh'
  have hm : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[ρ] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hh2 : Integrable h' ρ := hh.congr hae
  have := boxBV_ae_nonpos_of_smooth_tests_measure_measurable hU hρU hm hh2
    fun ψ hψ hc hs hψ0 => by
      have h1 := hle ψ hψ hc hs hψ0
      have h2 : ∫ x, ψ x * h x ∂ρ = ∫ x, ψ x * h' x ∂ρ :=
        integral_congr_ae (hae.mono fun x hx => by simp [hx])
      linarith
  filter_upwards [hae, this] with x hx hx2
  rw [hx]; exact hx2

/-- The measurable case of `boxBV_ae_nonpos_of_smooth_tests`. -/
theorem boxBV_ae_nonpos_of_smooth_tests_measurable {μ : Measure X} [μ.IsAddHaarMeasure]
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hhm : Measurable h)
    (hh : Integrable h (μ.restrict U))
    (hle : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x in U, ψ x * h x ∂μ ≤ 0) : h ≤ᵐ[μ.restrict U] 0 :=
  boxBV_ae_nonpos_of_smooth_tests_measure_measurable hU (restrict_compl_self_eq_zero hU) hhm hh hle

/-- **One-sided fundamental lemma.** If `h` is integrable on an open set `U` and
`∫_U ψ h ≤ 0` for every smooth `ψ ≥ 0` with compact support in `U`, then `h ≤ 0` almost
everywhere on `U`. -/
theorem boxBV_ae_nonpos_of_smooth_tests {μ : Measure X} [μ.IsAddHaarMeasure] {U : Set X}
    (hU : IsOpen U) {h : X → ℝ} (hh : Integrable h (μ.restrict U))
    (hle : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x in U, ψ x * h x ∂μ ≤ 0) : h ≤ᵐ[μ.restrict U] 0 :=
  boxBV_ae_nonpos_of_smooth_tests_measure hU (restrict_compl_self_eq_zero hU) hh hle

end Inequality

end

end AnalysisBase.BoundedVariation
