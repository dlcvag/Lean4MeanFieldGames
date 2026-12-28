/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryIntegralProcess
import AnalysisBase.Stochastic.ItoFormulaExactIncrements
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.RefiningPartition

/-! # The Itô formula for processes with elementary coefficients

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2, for the Itô process
`X_s = X₀ + ∫_0^s u dr + ∫_0^s v dB` whose drift `u` and integrand `v` are both elementary
processes, `∑ c e 1_[a, b)`. The `dB`-integral is the indefinite integral
`elementaryIntegralProcess`, and the `dr`-integral is computed explicitly.

Along partitions of `[0, t]` that contain the end points of the generators of `v`, the process `v`
is constant on each cell and the increments of `X` are exact:
`X_{τ_{j+1}} - X_{τ_j} = ∫_{τ_j}^{τ_{j+1}} u dr + v(τ_j) (B_{τ_{j+1}} - B_{τ_j})`. The formula
then follows from `ae_eq_ito_formula_of_increments`.

## Main results

* `AnalysisBase.Stochastic.elementaryItoProcess`: the process `X₀ + ∫_0^s u dr + ∫_0^s v dB`.
* `AnalysisBase.Stochastic.integral_sum_process_timeVolume`: its drift integral is
  `∑ c e (min b s - min a s)`.
* `AnalysisBase.Stochastic.elementaryItoProcess_zero`,
  `AnalysisBase.Stochastic.measurable_elementaryItoProcess`,
  `AnalysisBase.Stochastic.adapted_elementaryItoProcess`,
  `AnalysisBase.Stochastic.continuous_elementaryItoProcess`: it starts at `X₀`, is jointly
  measurable and adapted, and its paths are continuous where those of `B` are.
* `AnalysisBase.Stochastic.elementaryItoProcess_sub`,
  `AnalysisBase.Stochastic.elementaryIntegralProcess_sub_of_notMem`: its increments.
* `AnalysisBase.Stochastic.ae_eq_ito_formula_of_elementary`: the Itô formula for it. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- The **Itô process with elementary coefficients** `X₀ + ∫_0^s u ds + ∫_0^s v dB`, where `u` and
`v` are the elementary processes of `φ` and `ψ` and the `dB`-integral is the indefinite integral
`elementaryIntegralProcess`. -/
noncomputable def elementaryItoProcess (B : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ)
    (φ ψ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + ∫ r, (φ.sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s) +
    elementaryIntegralProcess B ψ s ω

/-! ### The drift integral -/

/-- The path of an elementary process is integrable for a finite measure. -/
private lemma integrable_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] : Integrable (fun r ↦ φ.sum fun γ c ↦ c * γ.process r ω) μ := by
  unfold Finsupp.sum
  refine integrable_finsetSum _ fun γ _ ↦ ?_
  change Integrable (fun r ↦ φ γ * ((Set.Ico γ.a γ.b).indicator 1 r * γ.e ω)) μ
  exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const (γ.e ω)).const_mul _

/-- `∫_0^s 1_[a, b) dr = min b s - min a s`. -/
private lemma integral_indicator_Ico_timeVolume {a b : ℝ≥0} (hab : a ≤ b) (s : ℝ≥0) :
    ∫ r, (Set.Ico a b).indicator (1 : ℝ≥0 → ℝ) r ∂(timeVolume 0 s) =
      min (b : ℝ) s - min (a : ℝ) s := by
  have hae : (Set.Ico a b).indicator (1 : ℝ≥0 → ℝ) =ᵐ[timeVolume 0 s]
      (Set.Ico (min a s) (min b s)).indicator 1 := by
    have h1 : ∀ᵐ r ∂(timeVolume 0 s), r ∈ Set.Icc 0 s := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ r ∂(timeVolume 0 s), r ≠ s := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (timeVolume_singleton 0 s s)] with r hr
      simpa using hr
    filter_upwards [h1, h2] with r hr1 hr2
    have hrs : r < s := lt_of_le_of_ne hr1.2 hr2
    have hiff : r ∈ Set.Ico a b ↔ r ∈ Set.Ico (min a s) (min b s) := by
      simp only [Set.mem_Ico, min_le_iff, lt_min_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2, hrs⟩
      · rintro ⟨h1 | h1, h2, -⟩
        · exact ⟨h1, h2⟩
        · exact absurd h1 (not_le.2 hrs)
    by_cases h : r ∈ Set.Ico a b
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
  rw [integral_congr_ae hae, integral_indicator_one measurableSet_Ico, measureReal_def,
    timeVolume_Ico zero_le (min_le_right _ _), ENNReal.toReal_ofReal
      (sub_nonneg.2 (NNReal.coe_le_coe.2 (min_le_min_right _ hab))), NNReal.coe_min,
    NNReal.coe_min]

/-- The drift integral of `elementaryItoProcess` is explicit:
`∫_0^s ∑ c e 1_[a, b) dr = ∑ c e (min b s - min a s)`. -/
theorem integral_sum_process_timeVolume (φ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) :
    ∫ r, (φ.sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s) =
      φ.sum fun γ c ↦ c * (γ.e ω * ((min γ.b s : ℝ) - (min γ.a s : ℝ))) := by
  unfold Finsupp.sum
  have hint : ∀ γ ∈ φ.support, Integrable (fun r ↦ φ γ * γ.process r ω) (timeVolume 0 s) := by
    intro γ _
    change Integrable (fun r ↦ φ γ * ((Set.Ico γ.a γ.b).indicator 1 r * γ.e ω)) _
    exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const (γ.e ω)).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [ElementaryGen.process]
  rw [integral_const_mul, integral_mul_const, integral_indicator_Ico_timeVolume γ.a_le_b]
  ring

/-! ### Regularity -/

/-- The Itô process with elementary coefficients starts at `X₀`. -/
theorem elementaryItoProcess_zero (B : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ)
    (φ ψ : ElementaryGen ℱ S T →₀ ℝ) : elementaryItoProcess B X₀ φ ψ 0 = X₀ := by
  funext ω
  simp [elementaryItoProcess, integral_sum_process_timeVolume, elementaryIntegralProcess,
    ElementaryGen.integralProcess]

/-- The Itô process with elementary coefficients, written out. -/
private lemma elementaryItoProcess_eq (B : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ)
    (φ ψ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) :
    elementaryItoProcess B X₀ φ ψ s ω = X₀ ω +
      (∑ γ ∈ φ.support, φ γ * (γ.e ω * (min (γ.b : ℝ) s - min (γ.a : ℝ) s))) +
      ∑ γ ∈ ψ.support, ψ γ * (γ.e ω * (B (min γ.b s) ω - B (min γ.a s) ω)) := by
  simp only [elementaryItoProcess, integral_sum_process_timeVolume]
  simp only [elementaryIntegralProcess, ElementaryGen.integralProcess, Finsupp.sum]

/-- The Itô process with elementary coefficients is jointly measurable. -/
theorem measurable_elementaryItoProcess {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hBm : Measurable (Function.uncurry B)) (φ ψ : ElementaryGen ℱ S T →₀ ℝ) :
    Measurable (Function.uncurry (elementaryItoProcess B X₀ φ ψ)) := by
  have he : ∀ γ : ElementaryGen ℱ S T, Measurable γ.e := fun γ ↦
    γ.measurable_e.mono (ℱ.le _) le_rfl
  have hBmin : ∀ x : ℝ≥0, Measurable fun p : ℝ≥0 × Ω ↦ B (min x p.1) p.2 := fun x ↦
    hBm.comp ((measurable_const.min measurable_fst).prodMk measurable_snd)
  have hmin : ∀ x : ℝ≥0, Measurable fun p : ℝ≥0 × Ω ↦ min (x : ℝ) (p.1 : ℝ) := fun x ↦
    measurable_const.min (NNReal.continuous_coe.measurable.comp measurable_fst)
  have hfun : Function.uncurry (elementaryItoProcess B X₀ φ ψ) = fun p ↦ X₀ p.2 +
      (∑ γ ∈ φ.support, φ γ * (γ.e p.2 * (min (γ.b : ℝ) p.1 - min (γ.a : ℝ) p.1))) +
      ∑ γ ∈ ψ.support, ψ γ * (γ.e p.2 * (B (min γ.b p.1) p.2 - B (min γ.a p.1) p.2)) := by
    funext p
    exact elementaryItoProcess_eq B X₀ φ ψ p.1 p.2
  rw [hfun]
  refine ((hX₀.comp measurable_snd).add (Finset.measurable_sum _ fun γ _ ↦ ?_)).add
    (Finset.measurable_sum _ fun γ _ ↦ ?_)
  · exact measurable_const.mul (((he γ).comp measurable_snd).mul ((hmin _).sub (hmin _)))
  · exact measurable_const.mul (((he γ).comp measurable_snd).mul ((hBmin _).sub (hBmin _)))

/-- The Itô process with elementary coefficients is adapted. -/
theorem adapted_elementaryItoProcess {X₀ : Ω → ℝ} (hX₀ : Measurable[ℱ 0] X₀)
    (hBa : Adapted ℱ B) (φ ψ : ElementaryGen ℱ S T →₀ ℝ) :
    Adapted ℱ (elementaryItoProcess B X₀ φ ψ) := by
  intro s
  have hfun : elementaryItoProcess B X₀ φ ψ s = fun ω ↦ X₀ ω +
      (∑ γ ∈ φ.support, φ γ * (γ.e ω * (min (γ.b : ℝ) s - min (γ.a : ℝ) s))) +
      ∑ γ ∈ ψ.support, ψ γ * (γ.e ω * (B (min γ.b s) ω - B (min γ.a s) ω)) := by
    funext ω
    exact elementaryItoProcess_eq B X₀ φ ψ s ω
  rw [hfun]
  refine ((hX₀.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl).add
    (Finset.measurable_sum _ fun γ _ ↦ ?_)).add (Finset.measurable_sum _ fun γ _ ↦ ?_)
  · by_cases h : γ.a ≤ s
    · exact measurable_const.mul ((γ.measurable_e.mono (ℱ.mono h) le_rfl).mul measurable_const)
    · have ha : min (γ.a : ℝ) s = s := min_eq_right (by exact_mod_cast (not_le.1 h).le)
      have hb : min (γ.b : ℝ) s = s :=
        min_eq_right (by exact_mod_cast (not_le.1 h).le.trans γ.a_le_b)
      simp only [ha, hb, sub_self, mul_zero]
      exact measurable_const
  · by_cases h : γ.a ≤ s
    · refine measurable_const.mul ((γ.measurable_e.mono (ℱ.mono h) le_rfl).mul ?_)
      exact ((hBa _).mono (ℱ.mono (min_le_right _ _)) le_rfl).sub
        ((hBa _).mono (ℱ.mono (min_le_right _ _)) le_rfl)
    · have ha : min γ.a s = s := min_eq_right (not_le.1 h).le
      have hb : min γ.b s = s := min_eq_right ((not_le.1 h).le.trans γ.a_le_b)
      simp only [ha, hb, sub_self, mul_zero]
      exact measurable_const

/-- The paths of the Itô process with elementary coefficients are continuous where those of `B`
are. -/
theorem continuous_elementaryItoProcess (X₀ : Ω → ℝ) (φ ψ : ElementaryGen ℱ S T →₀ ℝ) {ω : Ω}
    (hω : Continuous fun t ↦ B t ω) : Continuous fun s ↦ elementaryItoProcess B X₀ φ ψ s ω := by
  simp only [elementaryItoProcess, integral_sum_process_timeVolume]
  refine (continuous_const.add ?_).add (continuous_elementaryIntegralProcess ψ hω)
  unfold Finsupp.sum
  refine continuous_finsetSum _ fun γ _ ↦ ?_
  exact continuous_const.mul (continuous_const.mul
    ((continuous_const.min NNReal.continuous_coe).sub (continuous_const.min NNReal.continuous_coe)))

/-! ### Increments -/

/-- Lebesgue measure on `[a, c]` is the sum of Lebesgue measure on `[a, b]` and on `[b, c]`. -/
private lemma timeVolume_add_timeVolume' {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    timeVolume a b + timeVolume b c = timeVolume a c := by
  have h0 : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  simp only [timeVolume]
  rw [← Measure.restrict_union_add_inter _ measurableSet_Icc, Set.Icc_union_Icc_eq_Icc hab hbc,
    Set.Icc_inter_Icc_eq_singleton hab hbc, Measure.restrict_eq_zero.2 h0, add_zero]

/-- The increment of the Itô process with elementary coefficients over `[τ, τ']` is the drift
integral over `[τ, τ']` plus the increment of the `dB`-integral. -/
theorem elementaryItoProcess_sub {τ τ' : ℝ≥0} (h : τ ≤ τ') (B : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ)
    (φ ψ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) :
    elementaryItoProcess B X₀ φ ψ τ' ω - elementaryItoProcess B X₀ φ ψ τ ω =
      ∫ r, (φ.sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume τ τ') +
        (elementaryIntegralProcess B ψ τ' ω - elementaryIntegralProcess B ψ τ ω) := by
  simp only [elementaryItoProcess]
  rw [← timeVolume_add_timeVolume' (zero_le : (0 : ℝ≥0) ≤ τ) h,
    integral_add_measure (integrable_sum_process φ ω _) (integrable_sum_process φ ω _)]
  ring

/-- The increment of the indefinite integral of a generator over `[τ, τ']`, when no end point of
the generator lies in `(τ, τ')`, is `e 1_[a, b)(τ) (B_τ' - B_τ)`. -/
private lemma integralProcess_sub_of_notMem (γ : ElementaryGen ℱ S T) (B : ℝ≥0 → Ω → ℝ)
    {τ τ' : ℝ≥0} (h : τ ≤ τ') (ha : γ.a ∉ Set.Ioo τ τ') (hb : γ.b ∉ Set.Ioo τ τ') (ω : Ω) :
    γ.integralProcess B τ' ω - γ.integralProcess B τ ω = γ.process τ ω * (B τ' ω - B τ ω) := by
  simp only [ElementaryGen.integralProcess, ElementaryGen.process]
  rcases h.eq_or_lt with rfl | hlt
  · simp
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ha hb
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · have hτ : τ ∉ Set.Ico γ.a γ.b := fun hm ↦ absurd hm.2 (not_lt.2 hb)
      rw [min_eq_left hb, min_eq_left (hb.trans hlt.le), min_eq_left ha,
        min_eq_left (ha.trans hlt.le), Set.indicator_of_notMem hτ]
      ring
    · have hτ : τ ∈ Set.Ico γ.a γ.b := ⟨ha, hlt.trans_le hb⟩
      rw [min_eq_right hb, min_eq_left (ha.trans hlt.le), min_eq_right (hlt.le.trans hb),
        min_eq_left ha, Set.indicator_of_mem hτ, Pi.one_apply]
      ring
  · have hτ : τ ∉ Set.Ico γ.a γ.b := fun hm ↦ absurd (hm.1.trans_lt hlt) (not_lt.2 ha)
    rw [min_eq_right (ha.trans γ.a_le_b), min_eq_right ha,
      min_eq_right ((hlt.le.trans ha).trans γ.a_le_b), min_eq_right (hlt.le.trans ha),
      Set.indicator_of_notMem hτ]
    ring

/-- If no end point of a generator of `ψ` lies in `(τ, τ')`, the increment over `[τ, τ']` of the
indefinite integral of `ψ` is `ψ(τ) (B_τ' - B_τ)`. -/
theorem elementaryIntegralProcess_sub_of_notMem (B : ℝ≥0 → Ω → ℝ)
    (ψ : ElementaryGen ℱ S T →₀ ℝ) {τ τ' : ℝ≥0} (h : τ ≤ τ')
    (hψ : ∀ γ ∈ ψ.support, γ.a ∉ Set.Ioo τ τ' ∧ γ.b ∉ Set.Ioo τ τ') (ω : Ω) :
    elementaryIntegralProcess B ψ τ' ω - elementaryIntegralProcess B ψ τ ω =
      (ψ.sum fun γ c ↦ c * γ.process τ ω) * (B τ' ω - B τ ω) := by
  simp only [elementaryIntegralProcess, Finsupp.sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [← mul_sub, integralProcess_sub_of_notMem γ B h (hψ γ hγ).1 (hψ γ hγ).2, mul_assoc]

/-! ### The elementary process along refining partitions -/

/-- The indicator of `[a, b)` is constant on `[τ, τ')` when neither `a` nor `b` lies in
`(τ, τ')`. -/
private lemma indicator_Ico_eq_of_notMem {a b τ τ' s : ℝ≥0} (hs : s ∈ Set.Ico τ τ')
    (ha : a ∉ Set.Ioo τ τ') (hb : b ∉ Set.Ioo τ τ') :
    (Set.Ico a b).indicator (1 : ℝ≥0 → ℝ) s = (Set.Ico a b).indicator 1 τ := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ha hb
  have hiff : s ∈ Set.Ico a b ↔ τ ∈ Set.Ico a b := by
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ha.resolve_right fun h ↦ lt_irrefl _ ((h.trans h1).trans_lt hs.2),
        hs.1.trans_lt h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hs.1, hb.elim (fun h ↦ absurd (h2.trans_le h) (lt_irrefl _))
        (fun h ↦ hs.2.trans_le h)⟩
  by_cases h : τ ∈ Set.Ico a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]

/-- An elementary process is jointly measurable. -/
private lemma measurable_uncurry_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Measurable (Function.uncurry fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω) := by
  have h : (Function.uncurry fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω) =
      fun p : ℝ≥0 × Ω ↦ ∑ γ ∈ φ.support, φ γ * ((Set.Ico γ.a γ.b).indicator 1 p.1 * γ.e p.2) :=
    rfl
  rw [h]
  refine Finset.measurable_sum _ fun γ _ ↦ measurable_const.mul ?_
  exact ((measurable_one.indicator measurableSet_Ico).comp measurable_fst).mul
    ((γ.measurable_e.mono (ℱ.le _) le_rfl).comp measurable_snd)

/-- An elementary process is adapted. -/
private lemma adapted_sum_process (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Adapted ℱ fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω := by
  intro s
  change Measurable[ℱ s] fun ω ↦ ∑ γ ∈ φ.support, φ γ * ((Set.Ico γ.a γ.b).indicator 1 s * γ.e ω)
  refine Finset.measurable_sum _ fun γ _ ↦ measurable_const.mul ?_
  by_cases h : s ∈ Set.Ico γ.a γ.b
  · exact measurable_const.mul (γ.measurable_e.mono (ℱ.mono h.1) le_rfl)
  · simp only [Set.indicator_of_notMem h, zero_mul]
    exact measurable_const

/-- An elementary process is bounded by `∑ |c| C`, with `C` a bound of `e`. -/
private lemma abs_sum_process_le (ψ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) :
    |ψ.sum fun γ c ↦ c * γ.process s ω| ≤ ∑ γ ∈ ψ.support, |ψ γ| * γ.bounded_e.choose := by
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s * γ.e ω| ≤ _
  rw [abs_mul]
  have h1 : |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| ≤ 1 := by
    by_cases h : s ∈ Set.Ico γ.a γ.b
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  calc |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| * |γ.e ω| ≤ 1 * γ.bounded_e.choose :=
        mul_le_mul h1 (γ.bounded_e.choose_spec ω) (abs_nonneg _) zero_le_one
    _ = γ.bounded_e.choose := one_mul _

/-! ### The Itô formula -/

/-- **The Itô formula for elementary coefficients** (Øksendal, proof of Theorem 4.1.2): let `B` be
a real Brownian motion for `ℱ`, jointly measurable and with almost every path continuous, and let
`X_s = X₀ + ∫_0^s u dr + ∫_0^s v dB` with `X₀` an `ℱ 0`-measurable random variable and `u`, `v` the
elementary processes of `φ` and `ψ` on `[0, t]`. If `g` is `C²` on `[0, ∞) × ℝ` and vanishes for
`|x| ≥ R`, then almost surely
`g(t, X_t) = g(0, X₀) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²)(s, X_s) ds + ∫_0^t ∂ₓg(s, X_s) v_s dB_s`. -/
theorem ae_eq_ito_formula_of_elementary (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {t : ℝ≥0} {X₀ : Ω → ℝ} (hX₀ : Measurable[ℱ 0] X₀) (φ ψ : ElementaryGen ℱ 0 t →₀ ℝ)
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) :
    (fun ω ↦ g t (elementaryItoProcess B X₀ φ ψ t ω)) =ᵐ[P] fun ω ↦ g 0 (X₀ ω) +
      ∫ s, (derivWithin (fun r ↦ g r (elementaryItoProcess B X₀ φ ψ s ω)) (Set.Ici 0) s +
        deriv (g s) (elementaryItoProcess B X₀ φ ψ s ω) * (φ.sum fun γ c ↦ c * γ.process s ω) +
        deriv (deriv (g s)) (elementaryItoProcess B X₀ φ ψ s ω) *
          (ψ.sum fun γ c ↦ c * γ.process s ω) ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t
        (fun s ω ↦ deriv (g s) (elementaryItoProcess B X₀ φ ψ s ω) *
          (ψ.sum fun γ c ↦ c * γ.process s ω)) ω := by
  classical
  obtain ⟨K, τ, hτ, hτ0, hτK, hmesh, hF⟩ :=
    exists_partitions_refining t (ψ.support.image (·.a) ∪ ψ.support.image (·.b))
  -- no end point of a generator of `ψ` lies inside a cell of the partitions
  have hcell : ∀ N, ∀ j < K N, ∀ γ ∈ ψ.support,
      γ.a ∉ Set.Ioo (τ N j) (τ N (j + 1)) ∧ γ.b ∉ Set.Ioo (τ N j) (τ N (j + 1)) := by
    have key : ∀ N j x, x ∈ ψ.support.image (·.a) ∪ ψ.support.image (·.b) → x ≤ t →
        x ∉ Set.Ioo (τ N j) (τ N (j + 1)) := by
      intro N j x hx hxt hmem
      obtain ⟨i, -, hi⟩ := hF N x hx hxt
      subst hi
      have h1 : j < i := by
        by_contra h
        exact absurd hmem.1 (not_lt.2 (hτ N (not_lt.1 h)))
      have h2 : i < j + 1 := by
        by_contra h
        exact absurd hmem.2 (not_lt.2 (hτ N (not_lt.1 h)))
      omega
    intro N j _ γ hγ
    exact ⟨key N j _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hγ))
        (γ.a_le_b.trans γ.b_le),
      key N j _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ)) γ.b_le⟩
  have hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)),
      (fun s ω ↦ ψ.sum fun γ c ↦ c * γ.process s ω) s =
        (fun s ω ↦ ψ.sum fun γ c ↦ c * γ.process s ω) (τ N j) := by
    intro N j hj s hs
    funext ω
    simp only [Finsupp.sum, ElementaryGen.process]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [indicator_Ico_eq_of_notMem hs (hcell N j hj γ hγ).1 (hcell N j hj γ hγ).2]
  have hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, elementaryItoProcess B X₀ φ ψ (τ N (j + 1)) ω -
      elementaryItoProcess B X₀ φ ψ (τ N j) ω =
      ∫ s, (φ.sum fun γ c ↦ c * γ.process s ω) ∂(timeVolume (τ N j) (τ N (j + 1))) +
        (ψ.sum fun γ c ↦ c * γ.process (τ N j) ω) * (B (τ N (j + 1)) ω - B (τ N j) ω) := by
    refine Eventually.of_forall fun ω N j hj ↦ ?_
    rw [elementaryItoProcess_sub (hτ N (Nat.le_add_right j 1)),
      elementaryIntegralProcess_sub_of_notMem B ψ (hτ N (Nat.le_add_right j 1)) (hcell N j hj)]
  have hmain := ae_eq_ito_formula_of_increments hB hBc hτ hτ0 hτK hmesh
    (X := elementaryItoProcess B X₀ φ ψ) (u := fun s ω ↦ φ.sum fun γ c ↦ c * γ.process s ω)
    (v := fun s ω ↦ ψ.sum fun γ c ↦ c * γ.process s ω)
    (measurable_elementaryItoProcess (hX₀.mono (ℱ.le 0) le_rfl) hBm φ ψ)
    (adapted_elementaryItoProcess hX₀ hB.adapted φ ψ)
    (hBc.mono fun ω hω ↦ continuous_elementaryItoProcess X₀ φ ψ hω)
    (measurable_uncurry_sum_process φ)
    (Eventually.of_forall fun ω ↦ (integrable_sum_process φ ω _).2)
    (measurable_uncurry_sum_process ψ) (adapted_sum_process ψ)
    (abs_sum_process_le ψ) hvτ hΔ hg hgR
  filter_upwards [hmain] with ω hω
  rw [hω, elementaryItoProcess_zero]

end AnalysisBase.Stochastic
