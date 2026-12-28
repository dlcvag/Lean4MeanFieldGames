/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Real simple functions inside `Lᵖ(μ)` on a finite measure space

Supporting lemmas for `AnalysisBase.Lp.riesz_thorin_interpolation`: unit indicators and the
decomposition of a real simple function over its nonzero range, the linear embedding
`sfToLpLinear` of real simple functions into `Lʳ(μ)` with its density for finite `r`, and the
continuous inclusion `Lʳ² → Lʳ¹` on a finite measure space.

All declarations live in the namespace `AnalysisBase.Lp.RieszThorin`. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp.RieszThorin

/-- Unit indicator of a measurable set as a real simple function. -/
def sfInd {α : Type*} [MeasurableSpace α] (A : Set α) (hA : MeasurableSet A) :
    SimpleFunc α ℝ :=
  (SimpleFunc.const α (1 : ℝ)).piecewise A hA 0

/-- Pointwise value of `sfInd`: the indicator function of the set. -/
lemma sfInd_apply {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A)
    (x : α) : sfInd A hA x = A.indicator (fun _ => (1 : ℝ)) x := by
  simp [sfInd, SimpleFunc.coe_piecewise]
  rfl

/-- A finite sum of simple functions is evaluated pointwise. -/
lemma simpleFunc_sum_apply {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → SimpleFunc α ℝ) (x : α) :
    (∑ i ∈ I, f i) x = ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => rfl
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, SimpleFunc.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Canonical decomposition of a real simple function over its nonzero range. -/
lemma simpleFunc_eq_sum_nonzero_range {α : Type*} [MeasurableSpace α] (s : SimpleFunc α ℝ) :
    s = ∑ u ∈ s.range.erase 0, u • sfInd (s ⁻¹' {u}) (s.measurableSet_preimage {u}) := by
  ext x
  rw [simpleFunc_sum_apply]
  simp only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul, sfInd_apply]
  by_cases hsx : s x = 0
  · rw [hsx, Finset.sum_eq_zero]
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hx_not : x ∉ s ⁻¹' {u} := by
      simp [hsx, hu0.symm]
    simp [Set.indicator_of_notMem hx_not]
  · have hmem : s x ∈ s.range.erase 0 :=
      Finset.mem_erase.mpr ⟨hsx, s.mem_range_self x⟩
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro u _ hu_ne
      have hx_not : x ∉ s ⁻¹' {u} := by simp [hu_ne.symm]
      simp [Set.indicator_of_notMem hx_not]
    · intro hnot
      exact False.elim (hnot hmem)

/-- Evaluation of the sum over the nonzero range of `s` of `c u • sfInd (s ⁻¹' {u})` at a point: it
is `c (s x)` when `s x ≠ 0` and `0` otherwise. -/
lemma sum_nonzero_range_apply {α : Type*} [MeasurableSpace α] (s : SimpleFunc α ℝ)
    (c : ℝ → ℝ) (x : α) :
    (∑ u ∈ s.range.erase 0, c u • sfInd (s ⁻¹' {u}) (s.measurableSet_preimage {u})) x =
      if s x = 0 then 0 else c (s x) := by
  rw [simpleFunc_sum_apply]
  simp only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul, sfInd_apply]
  split_ifs with hsx
  · refine Finset.sum_eq_zero fun u hu => ?_
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hx_not : x ∉ s ⁻¹' {u} := by simp [hsx, hu0.symm]
    simp [Set.indicator_of_notMem hx_not]
  · have hmem : s x ∈ s.range.erase 0 :=
      Finset.mem_erase.mpr ⟨hsx, s.mem_range_self x⟩
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro u _ hu_ne
      have hx_not : x ∉ s ⁻¹' {u} := by simp [hu_ne.symm]
      simp [Set.indicator_of_notMem hx_not]
    · intro hnot
      exact False.elim (hnot hmem)

/-- Linear embedding of real simple functions into `Lp ℝ r μ` on a finite measure space. -/
def sfToLpLinear {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (r : ℝ≥0∞) : SimpleFunc α ℝ →ₗ[ℝ] Lp ℝ r μ where
  toFun s := (s.memLp_of_isFiniteMeasure r μ).toLp s
  map_add' s₁ s₂ := by
    apply Lp.ext
    filter_upwards [(s₁.memLp_of_isFiniteMeasure r μ).coeFn_toLp,
      (s₂.memLp_of_isFiniteMeasure r μ).coeFn_toLp,
      ((s₁ + s₂).memLp_of_isFiniteMeasure r μ).coeFn_toLp,
      Lp.coeFn_add ((s₁.memLp_of_isFiniteMeasure r μ).toLp s₁)
        ((s₂.memLp_of_isFiniteMeasure r μ).toLp s₂)] with x h₁ h₂ h₁₂ hadd
    rw [h₁₂, hadd, SimpleFunc.coe_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
  map_smul' c s := by
    apply Lp.ext
    filter_upwards [(s.memLp_of_isFiniteMeasure r μ).coeFn_toLp,
      ((c • s).memLp_of_isFiniteMeasure r μ).coeFn_toLp,
      Lp.coeFn_smul c ((s.memLp_of_isFiniteMeasure r μ).toLp s)] with x hs hcs hsmul
    rw [RingHom.id_apply, hcs, hsmul, SimpleFunc.coe_smul, Pi.smul_apply, Pi.smul_apply, hs]

/-- For a real simple function `s` on a finite measure space and `0 ≤ r`, the function `|s| ^ r` is
integrable. -/
lemma integrable_abs_simpleFunc_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (s : SimpleFunc α ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => |s x| ^ r) μ := by
  obtain ⟨Cs, hCs⟩ := s.exists_forall_norm_le
  refine Integrable.of_bound ((s.measurable.abs.pow_const r).aestronglyMeasurable)
    (max 1 Cs ^ r) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    ((Real.norm_eq_abs _ ▸ hCs x).trans (le_max_right 1 Cs)) hr

/-- A real simple function in the unit ball of `Lʳ(μ)` has `∫ |s| ^ r ≤ 1`. -/
lemma integral_abs_simpleFunc_rpow_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) (s : SimpleFunc α ℝ)
    (hs : ‖sfToLpLinear μ r s‖ ≤ 1) :
    ∫ x, |s x| ^ r.toReal ∂μ ≤ 1 := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hnorm : eLpNorm (s : α → ℝ) r μ ≤ 1 := by
    have h1 : (eLpNorm (s : α → ℝ) r μ).toReal ≤ 1 := by
      simpa [sfToLpLinear, Lp.norm_toLp] using hs
    simpa using (ENNReal.le_ofReal_iff_toReal_le
      (s.memLp_of_isFiniteMeasure r μ).eLpNorm_lt_top.ne zero_le_one).mpr h1
  have hlint : ∫⁻ x, ‖s x‖ₑ ^ r.toReal ∂μ ≤ 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr_top s.aestronglyMeasurable] at hnorm
    have hpow := ENNReal.rpow_le_rpow hnorm hr_pos.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  have hint_pow : Integrable (fun x => |s x| ^ r.toReal) μ :=
    integrable_abs_simpleFunc_rpow s hr_pos.le
  have heq_lint : ENNReal.ofReal (∫ x, |s x| ^ r.toReal ∂μ) = ∫⁻ x, ‖s x‖ₑ ^ r.toReal ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_pow
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
  have hle_ofReal : ENNReal.ofReal (∫ x, |s x| ^ r.toReal ∂μ) ≤ ENNReal.ofReal 1 := by
    simpa [heq_lint] using hlint
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_ofReal

/-- The `Lʳ` class of a simple function is almost everywhere equal to the simple function. -/
lemma sfToLpLinear_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (r : ℝ≥0∞) (s : SimpleFunc α ℝ) :
    (sfToLpLinear μ r s : α → ℝ) =ᵐ[μ] s :=
  (s.memLp_of_isFiniteMeasure r μ).coeFn_toLp

/-- Real simple functions are dense in `Lʳ(μ)` for finite `r`. -/
lemma denseRange_sfToLpLinear {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ∞) :
    DenseRange (sfToLpLinear μ r) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro f
  have hdense := Lp.simpleFunc.dense (E := ℝ) (p := r) (μ := μ) hr_top f
  refine closure_mono ?_ hdense
  rintro g hg
  let gs : Lp.simpleFunc ℝ r μ := ⟨g, hg⟩
  refine ⟨Lp.simpleFunc.toSimpleFunc gs, ?_⟩
  apply Lp.ext
  exact (sfToLpLinear_coeFn r _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun gs)

/-- Continuous linear inclusion `Lp ℝ r₂ μ →L[ℝ] Lp ℝ r₁ μ` for `1 ≤ r₁ ≤ r₂` on a finite measure
space. -/
def lpInclusion {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (r₁ r₂ : ℝ≥0∞) [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr : r₁ ≤ r₂) :
    Lp ℝ r₂ μ →L[ℝ] Lp ℝ r₁ μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent hr).toLp f
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).mono_exponent hr).coeFn_toLp,
          ((Lp.memLp f).mono_exponent hr).coeFn_toLp,
          ((Lp.memLp g).mono_exponent hr).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hr).toLp f)
            (((Lp.memLp g).mono_exponent hr).toLp g)] with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd1, hadd2, Pi.add_apply, Pi.add_apply, hf, hg]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).mono_exponent hr).coeFn_toLp,
          ((Lp.memLp f).mono_exponent hr).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hr).toLp f)] with x hcf hf hsm1 hsm2
        simp [hcf, hf, hsm1, hsm2] }
    ((μ Set.univ ^ (1 / r₁.toReal - 1 / r₂.toReal)).toReal)
    (fun f => by
      have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le Fact.out
      have hexp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hr (Lp.aestronglyMeasurable f)
      have hpow_ne_top : μ Set.univ ^ (1 / r₁.toReal - 1 / r₂.toReal) ≠ ∞ := by
        apply (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top μ Set.univ)).ne
        rcases eq_or_ne r₂ ∞ with rfl | hr₂_top
        · simp
        · have hr₁_top : r₁ ≠ ∞ := (hr.trans_lt (lt_top_iff_ne_top.mpr hr₂_top)).ne
          have h1 : 0 < r₁.toReal := ENNReal.toReal_pos hr₁_pos.ne' hr₁_top
          exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (ENNReal.toReal_mono hr₂_top hr))
      have hmul_ne_top :
          eLpNorm f r₂ μ * μ Set.univ ^ (1 / r₁.toReal - 1 / r₂.toReal) ≠ ∞ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hpow_ne_top
      change ‖((Lp.memLp f).mono_exponent hr).toLp f‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have htr := ENNReal.toReal_mono hmul_ne_top hexp
      rw [ENNReal.toReal_mul, mul_comm] at htr
      exact htr)

/-- The inclusion `Lʳ² → Lʳ¹` does not change the function almost everywhere. -/
lemma lpInclusion_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (r₁ r₂ : ℝ≥0∞) [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr : r₁ ≤ r₂)
    (f : Lp ℝ r₂ μ) :
    (lpInclusion μ r₁ r₂ hr f : α → ℝ) =ᵐ[μ] f :=
  ((Lp.memLp f).mono_exponent hr).coeFn_toLp

end AnalysisBase.Lp.RieszThorin
