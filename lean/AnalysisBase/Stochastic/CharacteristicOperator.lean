/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.ExpectedExitTime
import AnalysisBase.Stochastic.FirstExitTimeBasic
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.ItoIntegralWLinear
import AnalysisBase.Stochastic.ItoProcess

/-! # The characteristic operator of an Itô diffusion

Øksendal, *Stochastic Differential Equations*, Section 7.5: the characteristic operator, traps,
Lemma 7.5.3 and Theorem 7.5.4.

**Proof.** The open sets `U ∋ x` that shrink to `x` form a proper filter, so the limit in the
definition is unique. If the coefficients vanish at `x`, the constant process `x` solves the
equation, so it is the diffusion by uniqueness, and `x` is a trap. Suppose that `E[τ_U] = ∞` for
every open `U ∋ x`. Then `L f(x) = 0` for every `C²` function `f`, by Dynkin's formula at
`min(k, τ_U)` (`ExpectedExitTime`). With `f(y) = y_i` this is `b_i(x) = 0`, and with
`f(y) = (y_i - x_i)²` it is `∑_l σ_il(x)² = 0`. So the coefficients vanish at `x`, and `x` is a
trap: this is Lemma 7.5.3. For Theorem 7.5.4, the same fact is the case where every `E[τ_U]` is
infinite. If `E[τ_{U₀}] < ∞` for some open `U₀ ∋ x`, let `ε > 0`, and let `U ∋ x` be an open subset
of `U₀` in a closed ball around `x` on which `|L f - L f(x)| ≤ ε`. Then `0 < E[τ_U] < ∞`, and
Dynkin's formula at `τ_U` gives `|E[f(X_{τ_U})] - f(x) - L f(x) E[τ_U]| ≤ ε E[τ_U]`.

## Main results

* `AnalysisBase.Stochastic.HasCharacteristicOperatorAt.unique`: Definition 7.5.1 is a definition.
* `AnalysisBase.Stochastic.isTrap_iff_ae_firstExitTime_singleton_eq_top`,
  `AnalysisBase.Stochastic.isTrap_of_isItoDiffusion`: traps.
* `AnalysisBase.Stochastic.exists_lintegral_firstExitTime_lt_top_of_not_isTrap`: Lemma 7.5.3.
* `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_of_isItoDiffusion`: Theorem 7.5.4. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- The open sets `U ∋ x` that shrink to `x` form a proper filter. -/
private lemma neBot_smallSets_inf_principal_isOpen {E : Type*} [TopologicalSpace E] (x : E) :
    ((𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}).NeBot := by
  refine inf_principal_neBot_iff.2 fun S hS ↦ ?_
  obtain ⟨V, hV, hVS⟩ := (eventually_smallSets (p := fun U ↦ U ∈ S)).1 hS
  exact ⟨interior V, hVS _ interior_subset, isOpen_interior, mem_interior_iff_mem_nhds.2 hV⟩

/-- **The characteristic operator at a point is well defined** (Øksendal, Definition 7.5.1): there
is at most one `a` with `𝒜 f(x) = a`. -/
theorem HasCharacteristicOperatorAt.unique {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {P : Measure Ω} {f : E → ℝ} {x : E} {a a' : ℝ}
    (h : HasCharacteristicOperatorAt X P f x a) (h' : HasCharacteristicOperatorAt X P f x a') :
    a = a' := by
  by_cases hU : ∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞
  · have := neBot_smallSets_inf_principal_isOpen x
    exact tendsto_nhds_unique (h.tendsto hU) (h'.tendsto hU)
  · have hU' : ∀ U, IsOpen U → x ∈ U →
        ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P = ∞ :=
      fun U hUo hxU ↦ not_lt_top_iff.1 fun hlt ↦ hU ⟨U, hUo, hxU, hlt⟩
    rw [h.eq_zero hU', h'.eq_zero hU']

/-- **Traps and exit times** (Øksendal, after Definition 7.5.2): let `X` be a process started at
`x`. The point `x` is a trap if and only if `τ_{x} = inf {t > 0 ; X_t ≠ x}` is `∞` almost surely. -/
theorem isTrap_iff_ae_firstExitTime_singleton_eq_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} {x : E} (hX : ∀ᵐ ω ∂P, X 0 ω = x) :
    IsTrap X P x ↔ ∀ᵐ ω ∂P, firstExitTime {x} 0 (fun t ↦ X t ω) = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    by_contra hne
    obtain ⟨s, -, hs⟩ := firstExitTime_ne_top_iff.1 hne
    exact hs (Set.mem_singleton_iff.2 (hω s))
  · filter_upwards [h, hX] with ω hω h0 t
    rcases eq_or_ne t 0 with rfl | ht
    · exact h0
    · by_contra hne
      exact firstExitTime_ne_top_iff.2
        ⟨t, pos_iff_ne_zero.2 ht, fun h ↦ hne (Set.mem_singleton_iff.1 h)⟩ hω

/-- **A point where the coefficients vanish is a trap** (Øksendal, after Definition 7.5.2): if
`b(x) = 0` and `σ(x) = 0`, then the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`
stays at `x`. -/
theorem isTrap_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hb : b x = 0) (hσ : ∀ i j, σ x i j = 0) :
    IsTrap X P x := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  -- the constant process `x` solves the equation
  have hX' : IsItoDiffusion (fun _ _ ↦ x) b σ 0 x B ℱ P :=
    { exists_lipschitz := hX.exists_lipschitz
      brownian := hX.brownian
      measurable_brownian := hX.measurable_brownian
      ae_continuous_brownian := hX.ae_continuous_brownian
      measurable := measurable_const
      adapted := fun _ ↦ measurable_const
      ae_continuousOn := ae_of_all _ fun _ ↦ continuousOn_const
      lintegral_sq_lt_top := fun T ↦ by
        rw [lintegral_const, lintegral_const, timeVolume_univ]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
          ENNReal.ofReal_lt_top) (measure_lt_top _ _)
      ae_eq := fun t ht i ↦ by
        have h : ∀ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 t (fun _ _ ↦ σ x i j) =ᵐ[P] 0 :=
          fun j ↦ by
            simp only [hσ]
            exact itoIntegralW_zero_ae (hX.brownian.isFilteredPreBrownianReal_coord j) ht
        filter_upwards [ae_all_iff.2 h] with ω hω
        simp [hω, hb] }
  filter_upwards [ae_eq_of_isItoDiffusion hX hX'] with ω hω t
  exact hω t zero_le

/-- The operator `L` on a function `φ(y_i)` of one coordinate:
`L(φ(y_i))(x) = b_i(x) φ'(x_i) + ½ (∑_l σ_il(x)²) φ''(x_i)`. -/
private lemma diffusionOperator_comp_coord {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) {φ φ' : ℝ → ℝ} {c : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h1 : ∀ s, HasDerivAt φ (φ' s) s)
    (h2 : HasDerivAt φ' c (x i)) :
    diffusionOperator b σ (fun y ↦ φ (y i)) x = b x i * φ' (x i) + (∑ l, σ x i l ^ 2) * c / 2 := by
  have hp : ∀ y : EuclideanSpace ℝ (Fin n), HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
    fun y ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hf : ∀ (j : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) y (EuclideanSpace.single j 1) =
        φ' (y i) * if i = j then 1 else 0 := fun j y ↦ by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i))
        (φ' (y i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y :=
      (h1 (y i)).comp_hasFDerivAt y (hp y)
    rw [h.fderiv]
    simp
  have hs : ∀ j k : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single k 1) =
          c * (if i = k then 1 else 0) * if i = j then 1 else 0 := fun j k ↦ by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ' (y i) * if i = j then 1 else 0)
        ((if i = j then (1 : ℝ) else 0) •
          (c • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x :=
      (h2.comp_hasFDerivAt x (hp x)).mul_const _
    simp only [hf j]
    rw [h.fderiv]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  unfold diffusionOperator
  simp only [hs]
  simp only [hf]
  simp [pow_two]

/-- **Expected exit times from small sets** (Øksendal, Lemma 7.5.3): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`. If `x` is not a trap for `X`, then there is an open
set `U ∋ x` with `E[τ_U] < ∞`. -/
theorem exists_lintegral_firstExitTime_lt_top_of_not_isTrap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hx : ¬ IsTrap X P x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ := by
  by_contra hU
  -- `L f(x) = 0` for every `C²` function `f`
  have hL : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 f → diffusionOperator b σ f x = 0 :=
    fun f hf ↦ by_contra fun h ↦
      hU (exists_lintegral_firstExitTime_lt_top_of_diffusionOperator_ne_zero hX hf h)
  have hc : ∀ i, ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin n) ↦ y i := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  refine hx (isTrap_of_isItoDiffusion hX ?_ ?_)
  · ext i
    have h := hL _ (hc i)
    rw [diffusionOperator_comp_coord b σ (φ := fun s ↦ s) (φ' := fun _ ↦ 1) (c := 0) x i
      (fun s ↦ hasDerivAt_id' s) (hasDerivAt_const _ _)] at h
    simpa using h
  · intro i j
    have h := hL _ (((hc i).sub contDiff_const).pow 2 : ContDiff ℝ 2 fun y ↦ (y i - x i) ^ 2)
    have h1 : ∀ s, HasDerivAt (fun s ↦ (s - x i) ^ 2) (2 * (s - x i)) s := fun s ↦ by
      simpa using ((hasDerivAt_id' s).sub_const (x i)).fun_pow 2
    have h2 : HasDerivAt (fun s ↦ 2 * (s - x i)) 2 (x i) := by
      simpa using ((hasDerivAt_id' (x i)).sub_const (x i)).const_mul 2
    rw [diffusionOperator_comp_coord b σ (φ := fun s ↦ (s - x i) ^ 2) x i h1 h2] at h
    have h3 : ∑ l, σ x i l ^ 2 = 0 := by
      rw [sub_self, mul_zero, mul_zero, zero_add, mul_div_cancel_right₀ _ two_ne_zero] at h
      exact h
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).1 h3 j (Finset.mem_univ j))

/-- **The characteristic operator of an Itô diffusion** (Øksendal, Theorem 7.5.4): let `X` be the
Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function. Then
the characteristic operator of `X` is defined for `f` at `x`, and
`𝒜 f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)` (7.5.2). -/
theorem hasCharacteristicOperatorAt_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : HasCharacteristicOperatorAt X P f x (diffusionOperator b σ f x) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨hb, hσ⟩ := continuous_of_lipschitz hD
  have hLc := continuous_diffusionOperator hb hσ hf
  refine ⟨fun U hU hxU ↦ lintegral_firstExitTime_pos_of_isItoDiffusion hX hU hxU, ?_, ?_, ?_,
    fun h ↦ by_contra fun h0 ↦ ?_⟩
  · rintro ⟨U₀, hU₀, hxU₀, hfin⟩
    have hm : AEMeasurable (fun ω ↦ (firstExitTime U₀ 0 (fun t ↦ X t ω) : ℝ≥0∞)) P :=
      aemeasurable_firstExitTime hXm hX.ae_continuous hU₀.measurableSet 0
    refine eventually_inf_principal.2 (eventually_smallSets.2
      ⟨U₀, hU₀.mem_nhds hxU₀, fun U hU _ ↦ ?_⟩)
    filter_upwards [ae_lt_top' hm hfin.ne] with ω hω
    exact ne_top_of_le_ne_top (by exact_mod_cast hω.ne) (firstExitTime_mono hU 0 fun t ↦ X t ω)
  · rintro ⟨U₀, hU₀, hxU₀, hfin⟩
    refine eventually_inf_principal.2 (eventually_smallSets.2
      ⟨U₀ ∩ Metric.closedBall x 1, inter_mem (hU₀.mem_nhds hxU₀)
        (Metric.closedBall_mem_nhds x one_pos), fun U hU hUx ↦ ?_⟩)
    have hlt : ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ :=
      (lintegral_mono fun ω ↦ firstExitTime_mono (hU.trans Set.inter_subset_left) 0
        fun t ↦ X t ω).trans_lt hfin
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall x 1).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine Integrable.of_bound (hf.continuous.comp_aestronglyMeasurable
      (aemeasurable_comp_firstExitTime hXm hX.ae_continuous
        hUx.1.measurableSet 0).aestronglyMeasurable) M ?_
    have hm : AEMeasurable (fun ω ↦ (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞)) P :=
      aemeasurable_firstExitTime hXm hX.ae_continuous hUx.1.measurableSet 0
    filter_upwards [hX.ae_mem_closure_of_le_firstExitTime hUx.2, ae_lt_top' hm hlt.ne] with ω h ht
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht.ne
    have h1 : (firstExitTime U 0 fun t ↦ X t ω).untopA = t := by
      rw [← ht]
      exact WithTop.untopD_coe _ t
    rw [h1]
    exact hM _ (closure_minimal (hU.trans Set.inter_subset_right) Metric.isClosed_closedBall
      (h t ht.le))
  · rintro ⟨U₀, hU₀, hxU₀, hfin⟩
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨r, hr, hrε⟩ :=
      Metric.continuousAt_iff.1 (hLc.continuousAt (x := x)) (ε / 2) (half_pos hε)
    refine eventually_inf_principal.2 (eventually_smallSets.2
      ⟨U₀ ∩ Metric.closedBall x (r / 2), inter_mem (hU₀.mem_nhds hxU₀)
        (Metric.closedBall_mem_nhds x (half_pos hr)), fun U hU hUx ↦ ?_⟩)
    have hlt : ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ :=
      (lintegral_mono fun ω ↦ firstExitTime_mono (hU.trans Set.inter_subset_left) 0
        fun t ↦ X t ω).trans_lt hfin
    have hpos :=
        ENNReal.toReal_pos (lintegral_firstExitTime_pos_of_isItoDiffusion hX hUx.1 hUx.2).ne' hlt.ne
    have hDy := integral_comp_firstExitTime_eq_of_isBounded hX hUx.1.measurableSet
      (Metric.isBounded_closedBall.subset (hU.trans Set.inter_subset_right)) hlt hf
    have hE := abs_integral_timeVolume_untopA_sub_le
      (K := fun s ω ↦ diffusionOperator b σ f (X s ω)) (c := diffusionOperator b σ f x)
      (δ := ε / 2) (hLc.measurable.comp hX.measurable)
      (aemeasurable_firstExitTime hXm hX.ae_continuous hUx.1.measurableSet 0) hlt
      ((hX.ae_mem_closure_of_le_firstExitTime hUx.2).mono fun ω h s hs ↦
        (hrε ((Metric.mem_closedBall.1 (closure_minimal (hU.trans Set.inter_subset_right)
          Metric.isClosed_closedBall (h s hs))).trans_lt (half_lt_self hr))).le)
    rw [hDy, add_sub_cancel_left, Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos,
      div_lt_iff₀ hpos, mul_comm _ (diffusionOperator b σ f x)]
    exact hE.trans_lt (by gcongr; exact half_lt_self hε)
  · obtain ⟨U, hU, hxU, hlt⟩ :=
      exists_lintegral_firstExitTime_lt_top_of_diffusionOperator_ne_zero hX hf h0
    exact hlt.ne (h U hU hxU)

end AnalysisBase.Stochastic
