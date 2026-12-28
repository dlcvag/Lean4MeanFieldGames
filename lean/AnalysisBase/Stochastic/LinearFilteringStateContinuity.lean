/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.LinearFilteringGaussian

/-! # The state of the linear filtering problem is continuous in `L²(P)`

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.2. In the one-dimensional
linear filtering problem, the state `X` solves (6.2.3) `dX_t = F(t) X_t dt + C(t) dU_t`. For
`s ≤ u`, almost surely `X_u - X_s = ∫_s^u F X dr + ∫_s^u C dU`. By the Cauchy–Schwarz inequality
the drift part has `L²(P)` norm at most `‖F‖_{L²[s, u]} ‖X‖_{L²([0, T] × Ω)}`, and by the Itô
isometry the noise part has `L²(P)` norm `‖C‖_{L²[s, u]}`. Both are at most a constant times
`(u - s)^{1/2}` on `[0, T]`, since `F` and `C` are bounded there and `X` is square integrable on
`[0, T] × Ω` (`IsLinearFilteringProblem.memLp_uncurry_state`). So `t ↦ X_t` is continuous from
`ℝ≥0` to `L²(P)`.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_eLpNorm_sub_state_le`:
  `‖X_u - X_s‖_{L²(P)} ≤ K (u - s)^{1/2}` for `s ≤ u ≤ T`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.continuous_toLp_state`: `t ↦ X_t` is
  continuous in `L²(P)`. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Points are null for Lebesgue measure on `ℝ≥0`. (The same as the private lemma
`comap_volume_singleton_partition` of `AnalysisBase.Stochastic.ItoFormulaPartition`.) -/
private lemma comap_volume_singleton_sc (x : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) volume {x} = 0 := by
  rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
  exact Real.volume_singleton

/-- Lebesgue measure on `[a, c]` is the sum of Lebesgue measure on `[a, b]` and on `[b, c]`. (The
same as the private lemma `timeVolume_add_timeVolume` of
`AnalysisBase.Stochastic.ItoFormulaPartition`.) -/
private lemma timeVolume_add_timeVolume_sc {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    timeVolume a b + timeVolume b c = timeVolume a c := by
  simp only [timeVolume]
  rw [← Measure.restrict_union_add_inter _ measurableSet_Icc, Set.Icc_union_Icc_eq_Icc hab hbc,
    Set.Icc_inter_Icc_eq_singleton hab hbc,
    Measure.restrict_eq_zero.2 (comap_volume_singleton_sc b), add_zero]

/-- The square of the extended norm of a real number. -/
private lemma enorm_sq_eq_ofReal_sq_sc (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- **The Cauchy–Schwarz inequality for a time integral against an `L²` weight**: for a measurable
`H` and a jointly measurable `Y`, `‖∫ H(s) Y_s ds‖_{L²(P)} ≤ ‖H‖_{L²(μ)} ‖Y‖_{L²(μ ⊗ P)}`. (The
same as the private lemma `eLpNorm_integral_mul_le` of
`AnalysisBase.Stochastic.LinearFilteringObservationBounds`.) -/
private lemma eLpNorm_integral_mul_le_sc {α Ω : Type*} {mα : MeasurableSpace α}
    {mΩ : MeasurableSpace Ω} {μ : Measure α} [SFinite μ] {P : Measure Ω} [SFinite P]
    {H : α → ℝ} (hH : Measurable H) {Y : α → Ω → ℝ} (hY : Measurable (Function.uncurry Y)) :
    eLpNorm (fun ω ↦ ∫ s, H s * Y s ω ∂μ) 2 P ≤
      eLpNorm H 2 μ * eLpNorm (Function.uncurry Y) 2 (μ.prod P) := by
  have hfm : Measurable fun z : α × Ω ↦ H z.1 * Y z.1 z.2 := (hH.comp measurable_fst).mul hY
  have hAm : Measurable fun ω ↦ ∫ s, H s * Y s ω ∂μ :=
    (StronglyMeasurable.integral_prod_left (μ := μ)
      (f := fun s ω ↦ H s * Y s ω) hfm.stronglyMeasurable).measurable
  have hYω : ∀ ω, Measurable fun s ↦ Y s ω := fun ω ↦
    hY.comp (measurable_id.prodMk measurable_const)
  have hY2 : Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (Y s ω ^ 2)) :=
    (hY.pow_const 2).ennreal_ofReal
  -- the Cauchy–Schwarz inequality for each `ω`
  have hpt : ∀ ω, ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) ≤
      eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ := by
    intro ω
    have h1 : ‖∫ s, H s * Y s ω ∂μ‖ₑ ≤ eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ :=
      calc ‖∫ s, H s * Y s ω ∂μ‖ₑ ≤ ∫⁻ s, ‖H s * Y s ω‖ₑ ∂μ :=
            enorm_integral_le_lintegral_enorm _
        _ = eLpNorm (H • fun s ↦ Y s ω) 1 μ :=
            (eLpNorm_one_eq_lintegral_enorm (hH.mul (hYω ω)).aestronglyMeasurable).symm
        _ ≤ eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ :=
            eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hH.aestronglyMeasurable
              (hYω ω).aestronglyMeasurable
    calc ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) = ‖∫ s, H s * Y s ω ∂μ‖ₑ ^ 2 :=
          (enorm_sq_eq_ofReal_sq_sc _).symm
      _ ≤ (eLpNorm H 2 μ * eLpNorm (fun s ↦ Y s ω) 2 μ) ^ 2 := pow_le_pow_left' h1 2
      _ = eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ := by
          rw [mul_pow, eLpNorm_two_sq_eq_lintegral (hYω ω).aestronglyMeasurable]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq_eq_lintegral hAm.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral hY.aestronglyMeasurable]
  calc ∫⁻ ω, ENNReal.ofReal ((∫ s, H s * Y s ω ∂μ) ^ 2) ∂P
      ≤ ∫⁻ ω, eLpNorm H 2 μ ^ 2 * ∫⁻ s, ENNReal.ofReal (Y s ω ^ 2) ∂μ ∂P := lintegral_mono hpt
    _ = eLpNorm H 2 μ ^ 2 * ∫⁻ z, ENNReal.ofReal (Function.uncurry Y z ^ 2) ∂(μ.prod P) := by
        rw [lintegral_const_mul _ hY2.lintegral_prod_left,
          lintegral_prod_symm _ ((hY.pow_const 2).ennreal_ofReal.aemeasurable)]
        rfl

/-- **The Itô isometry for a deterministic integrand, in `eLpNorm` form**: for a real Brownian
motion `B` for `ℱ` and a measurable `g ∈ L²[S, T]`, `‖∫_S^T g dB‖_{L²(P)} = ‖g‖_{L²[S, T]}`.
(Adapted from the private lemma `eLpNorm_itoIntegral_deterministic` of
`AnalysisBase.Stochastic.LinearFilteringObservationBounds`, which has `S = 0`.) -/
private lemma eLpNorm_itoIntegral_deterministic_sc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume S T)) :
    eLpNorm (itoIntegral B ℱ P S T (fun t _ ↦ g t)) 2 P = eLpNorm g 2 (timeVolume S T) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) := hgm.comp measurable_fst
  have ha : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := fun _ ↦ measurable_const
  have hL : MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) 2 ((timeVolume S T).prod P) :=
    hg.comp_measurePreserving measurePreserving_fst
  have hI := Lp.memLp (itoIntegral B ℱ P S T (fun t _ ↦ g t))
  have hsq : eLpNorm (itoIntegral B ℱ P S T (fun t _ ↦ g t)) 2 P ^ 2 =
      eLpNorm g 2 (timeVolume S T) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hI.aestronglyMeasurable,
      eLpNorm_two_sq_eq_lintegral hgm.aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hI.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_sq_itoIntegral hB hm ha hL]
    simp
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq.le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq.ge)

/-- A measurable `g` with `|g| ≤ M` on `[a, b]` has `‖g‖_{L²[a, b]} ≤ (b - a)^{1/2} M`. -/
private lemma eLpNorm_timeVolume_le_sc {g : ℝ≥0 → ℝ} (hg : Measurable g) {a b : ℝ≥0} {M : ℝ}
    (hgM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    eLpNorm g 2 (timeVolume a b) ≤
      ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M := by
  have hae : ∀ᵐ t ∂(timeVolume a b), ‖g t‖ ≤ M := by
    filter_upwards [(ae_restrict_mem measurableSet_Icc : ∀ᵐ t ∂(timeVolume a b), t ∈ Icc a b)]
      with t ht
    rw [Real.norm_eq_abs]
    exact hgM t ht
  have h := eLpNorm_le_of_ae_bound (p := 2) hg.aestronglyMeasurable hae
  rwa [timeVolume_univ, ENNReal.toReal_ofNat] at h

/-- **The increments of the state in `L²(P)`**: in the one-dimensional linear filtering problem,
for every `T` there is a finite constant `K` with `‖X_u - X_s‖_{L²(P)} ≤ K (u - s)^{1/2}` for
`s ≤ u ≤ T`. -/
theorem IsLinearFilteringProblem.exists_eLpNorm_sub_state_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ s u : ℝ≥0, s ≤ u → u ≤ T →
      eLpNorm (X u - X s) 2 P ≤ K * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by
  obtain ⟨M, hM⟩ := h.bounded T
  have hU := h.isFilteredPreBrownianReal_U
  have hsys := h.system
  have hXm : Measurable (Function.uncurry X) := hsys.measurable
  have hAfin : eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) ≠ ∞ :=
    (h.memLp_uncurry_state T).eLpNorm_ne_top
  refine ⟨ENNReal.ofReal M * eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) +
    ENNReal.ofReal M, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin,
      ENNReal.ofReal_ne_top⟩, fun s u hsu huT ↦ ?_⟩
  -- the deterministic integrand `C` is in `V(S, t)` for `t ≤ T`
  have hCm := h.measurable_C
  have hCL : ∀ S t : ℝ≥0, t ≤ T → MemLp C 2 (timeVolume S t) := by
    intro S t ht
    refine MemLp.of_bound hCm.aestronglyMeasurable M ?_
    filter_upwards [(ae_restrict_mem measurableSet_Icc : ∀ᵐ r ∂(timeVolume S t), r ∈ Icc S t)]
      with r hr
    rw [Real.norm_eq_abs]
    exact (hM r (hr.2.trans ht)).2.1
  have hfm : Measurable (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ C t) := hCm.comp measurable_fst
  have hfa : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ C t) := fun _ ↦ measurable_const
  have hf2 : ∀ t : ℝ≥0, t ≤ T →
      MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ C t) 2 ((timeVolume 0 t).prod P) :=
    fun t ht ↦ (hCL 0 t ht).comp_measurePreserving measurePreserving_fst
  -- additivity of the Itô integral over `[0, s] ∪ [s, u]`
  have hadd : itoIntegral U ℱ P 0 u (fun t _ ↦ C t) =
      itoIntegral U ℱ P 0 s (fun t _ ↦ C t) + itoIntegral U ℱ P s u (fun t _ ↦ C t) := by
    rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hs0 | hs0
    · rcases hsu.lt_or_eq with hlt | rfl
      · exact itoIntegral_add_itoIntegral hU hs0 hlt hfm hfa (hf2 u huT)
      · rw [itoIntegral_self, add_zero]
    · rw [← hs0, itoIntegral_self, zero_add]
  have hadd' : (itoIntegral U ℱ P 0 u (fun t _ ↦ C t) : Ω → ℝ) =ᵐ[P]
      ⇑(itoIntegral U ℱ P 0 s (fun t _ ↦ C t)) + ⇑(itoIntegral U ℱ P s u (fun t _ ↦ C t)) := by
    rw [hadd]
    exact Lp.coeFn_add _ _
  have hXω : ∀ ω, Measurable fun r ↦ F r * X r ω := fun ω ↦
    h.measurable_F.mul (hXm.comp (measurable_id.prodMk measurable_const))
  -- almost surely, `X_u - X_s = ∫_s^u F X dr + ∫_s^u C dU`
  have hdecomp : X u - X s =ᵐ[P] (fun ω ↦ ∫ r, F r * X r ω ∂(timeVolume s u)) +
      ⇑(itoIntegral U ℱ P s u (fun t _ ↦ C t)) := by
    filter_upwards [hsys.ae_eq u, hsys.ae_eq s,
      itoIntegralW_ae_eq_itoIntegral hU zero_le hfm hfa (hf2 u huT),
      itoIntegralW_ae_eq_itoIntegral hU zero_le hfm hfa (hf2 s (hsu.trans huT)),
      hsys.ae_lintegral_drift_lt_top, hadd'] with ω h1 h2 h3 h4 h5 h6
    have hint : Integrable (fun r ↦ F r * X r ω) (timeVolume 0 s + timeVolume s u) := by
      rw [timeVolume_add_timeVolume_sc zero_le hsu]
      exact ⟨(hXω ω).aestronglyMeasurable, h5 u⟩
    have hsplit : ∫ r, F r * X r ω ∂(timeVolume 0 u) =
        ∫ r, F r * X r ω ∂(timeVolume 0 s) + ∫ r, F r * X r ω ∂(timeVolume s u) := by
      rw [← timeVolume_add_timeVolume_sc zero_le hsu]
      exact integral_add_measure (integrable_add_measure.1 hint).1
        (integrable_add_measure.1 hint).2
    simp only [Pi.sub_apply, Pi.add_apply] at h6 ⊢
    rw [h1, h2, h3, h4, h6, hsplit]
    ring
  have hFb : eLpNorm F 2 (timeVolume s u) ≤
      ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M :=
    eLpNorm_timeVolume_le_sc h.measurable_F fun t ht ↦ (hM t (ht.2.trans huT)).1
  have hCb : eLpNorm C 2 (timeVolume s u) ≤
      ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M :=
    eLpNorm_timeVolume_le_sc hCm fun t ht ↦ (hM t (ht.2.trans huT)).2.1
  have hXb : eLpNorm (Function.uncurry X) 2 ((timeVolume s u).prod P) ≤
      eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) :=
    eLpNorm_mono_measure _ (timeVolume_prod_le zero_le huT)
  calc eLpNorm (X u - X s) 2 P
      = eLpNorm ((fun ω ↦ ∫ r, F r * X r ω ∂(timeVolume s u)) +
          ⇑(itoIntegral U ℱ P s u (fun t _ ↦ C t))) 2 P := eLpNorm_congr_ae hdecomp
    _ ≤ eLpNorm (fun ω ↦ ∫ r, F r * X r ω ∂(timeVolume s u)) 2 P +
          eLpNorm (itoIntegral U ℱ P s u (fun t _ ↦ C t)) 2 P := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm F 2 (timeVolume s u) *
          eLpNorm (Function.uncurry X) 2 ((timeVolume s u).prod P) +
          eLpNorm C 2 (timeVolume s u) := by
        gcongr
        · exact eLpNorm_integral_mul_le_sc h.measurable_F hXm
        · exact (eLpNorm_itoIntegral_deterministic_sc hU hCm (hCL s u huT)).le
    _ ≤ ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M *
          eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) +
          ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M := by
        gcongr
    _ = (ENNReal.ofReal M * eLpNorm (Function.uncurry X) 2 ((timeVolume 0 T).prod P) +
          ENNReal.ofReal M) * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by ring

/-- **The state is continuous in `L²(P)`**: in the one-dimensional linear filtering problem,
`t ↦ X_t` is continuous from `ℝ≥0` to `L²(P)`. -/
theorem IsLinearFilteringProblem.continuous_toLp_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    Continuous fun t ↦ (h.memLp_state t).toLp (X t) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨K, hK, hle⟩ := h.exists_eLpNorm_sub_state_le (s₀ + 1)
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hbound : ∀ u ≤ s₀ + 1, edist ((h.memLp_state u).toLp (X u))
      ((h.memLp_state s₀).toLp (X s₀)) ≤ K * ENNReal.ofReal |(u : ℝ) - s₀| ^ (2⁻¹ : ℝ) := by
    intro u hu
    rw [Lp.edist_toLp_toLp]
    rcases le_total s₀ u with hsu | hus
    · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsu))]
      exact hle s₀ u hsu hu
    · rw [eLpNorm_sub_comm, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hus)), neg_sub]
      exact hle u s₀ hus le_self_add
  have h1 : Tendsto (fun u : ℝ≥0 ↦ |(u : ℝ) - s₀|) (𝓝 s₀) (𝓝 0) := by
    have := ((NNReal.continuous_coe.tendsto s₀).sub_const (s₀ : ℝ)).abs
    simpa using this
  have h2 : Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal |(u : ℝ) - s₀| ^ (2⁻¹ : ℝ)) (𝓝 s₀)
      (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp h1)
    rwa [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hK)
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_le_nhds (lt_add_one s₀)] with u hu
  exact hbound u hu

end AnalysisBase.Stochastic
