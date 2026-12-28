/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFiltering
import AnalysisBase.Stochastic.ItoIntegralDeterministicSpan
import AnalysisBase.Stochastic.LinearFilteringObservationBounds
import AnalysisBase.Stochastic.LinearFilteringObservationSteps

/-! # The closed span of the observations (Øksendal, Lemma 6.2.4)

In the one-dimensional linear filtering problem (6.2.3), (6.2.4), the closure `L(Z, T)` in `L²(P)`
of the span of `1` and the observations `Z_t`, `t ≤ T`, is the set of the random variables
`c₀ + ∫_0^T f dZ`, `c₀ ∈ ℝ`, `f ∈ L²[0, T]`, where `∫_0^T f dZ = ∫_0^T f G X dt + ∫_0^T f D dV`
(`AnalysisBase.Stochastic.observationIntegral`).

The proof follows the book. The map `Φ (c, f) = c + ∫_0^T f dZ` is continuous and linear from
`ℝ × L²[0, T]` to `L²(P)`, and by the estimate (6.2.11) it is bounded below
(`IsLinearFilteringProblem.exists_le_eLpNorm_const_add_observationIntegral`), so its range is
closed. The range contains `1` and every `Z_t = ∫_0^T 1_{[0, t)} dZ`, hence the
closure of their span. Conversely the step functions are dense in `L²[0, T]`
(`AnalysisBase.Stochastic.exists_sum_indicator_Ico_mul_sub_eLpNorm_lt`), and `Φ` maps them into the
span of the observations, so the range lies in the closure.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff`: Øksendal,
  Lemma 6.2.4. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- In the linear filtering problem, `f ↦ ∫_0^T f dZ` is a continuous linear map from `L²[0, T]` to
`L²(P)`. -/
private lemma IsLinearFilteringProblem.exists_observationIntegralCLM {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) :
    ∃ Ψ : Lp ℝ 2 (timeVolume 0 T) →L[ℝ] Lp ℝ 2 P,
      ∀ φ, (Ψ φ : Ω → ℝ) =ᵐ[P] observationIntegral X V G D ℱ P T φ := by
  obtain ⟨K, hK⟩ := h.exists_eLpNorm_observationIntegral_le T
  have hmem : ∀ φ : Lp ℝ 2 (timeVolume 0 T),
      MemLp (observationIntegral X V G D ℱ P T φ) 2 P := fun φ ↦
    h.memLp_observationIntegral (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
  let L : Lp ℝ 2 (timeVolume 0 T) →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun φ ↦ (hmem φ).toLp _
      map_add' := fun φ ψ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [observationIntegral_congr_ae (Lp.coeFn_add φ ψ)]
        exact h.observationIntegral_add (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
          (Lp.stronglyMeasurable ψ).measurable (Lp.memLp ψ)
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [observationIntegral_congr_ae (Lp.coeFn_smul c φ)]
        exact h.observationIntegral_const_mul (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ) c }
  refine ⟨L.mkContinuous K fun φ ↦ ?_, fun φ ↦ (hmem φ).coeFn_toLp⟩
  have hφ := hK φ (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
  have hfin : (K : ℝ≥0∞) * eLpNorm φ 2 (timeVolume 0 T) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top φ)
  change ‖(hmem φ).toLp _‖ ≤ K * ‖φ‖
  rw [Lp.norm_toLp, Lp.norm_def φ]
  have := ENNReal.toReal_mono hfin hφ
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this

/-- `c (1_{[0, b)} - 1_{[0, a)}) = 1_{[a, b)} c` for `a ≤ b`. -/
private lemma mul_indicator_Iio_sub_indicator_Iio {a b : ℝ≥0} (hab : a ≤ b) (t : ℝ≥0) (c : ℝ) :
    c * ((Iio b).indicator (1 : ℝ≥0 → ℝ) t - (Iio a).indicator 1 t) =
      (Ico a b).indicator 1 t * c := by
  by_cases hta : t < a
  · have htb : t < b := hta.trans_le hab
    simp [hta, htb, Set.mem_Ico, not_le.2 hta]
  · by_cases htb : t < b
    · simp [hta, htb, Set.mem_Ico, not_lt.1 hta]
    · simp [hta, htb, Set.mem_Ico]

/-- **The closed span of the observations** (Øksendal, Lemma 6.2.4): in the one-dimensional
linear filtering problem (6.2.3), (6.2.4), for `T ≥ 0`, an element `Y` of `L²(P)` lies in the
closure `L(Z, T)` of the span of `1` and the observations `Z_t`, `t ≤ T`, if and only if
`Y = c₀ + ∫_0^T f(t) dZ_t` almost surely for some `c₀ ∈ ℝ` and some `f ∈ L²[0, T]`,
where `∫_0^T f dZ = ∫_0^T f(t) G(t) X_t dt + ∫_0^T f(t) D(t) dV_t`. -/
theorem IsLinearFilteringProblem.mem_closure_span_observations_iff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (T : ℝ≥0) (Y : Lp ℝ 2 P) :
    Y ∈ (Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
        ∃ t ≤ T, (W : Ω → ℝ) =ᵐ[P] Z t}).topologicalClosure ↔
      ∃ (c₀ : ℝ) (f : ℝ≥0 → ℝ), MemLp f 2 (timeVolume 0 T) ∧
        (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + (∫ t, f t * G t * X t ω ∂(timeVolume 0 T) +
          itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω) := by
  set S : Set (Lp ℝ 2 P) := {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
    ∃ t ≤ T, (W : Ω → ℝ) =ᵐ[P] Z t} with hS
  obtain ⟨Ψ, hΨ⟩ := h.exists_observationIntegralCLM T
  -- the constant `1` and the indicators of `[0, b)`, and their images
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  set one : Lp ℝ 2 P := h1.toLp _ with hone
  have hE : ∀ b : ℝ≥0, MemLp ((Iio b).indicator (1 : ℝ≥0 → ℝ)) 2 (timeVolume 0 T) := fun b ↦
    (memLp_const (1 : ℝ)).indicator measurableSet_Iio.nullMeasurableSet
  have hone_mem : one ∈ S := Or.inl h1.coeFn_toLp
  have hΨE : ∀ b ≤ T, (Ψ ((hE b).toLp _) : Ω → ℝ) =ᵐ[P] Z b := fun b hb ↦ by
    refine (hΨ _).trans ?_
    rw [observationIntegral_congr_ae (hE b).coeFn_toLp]
    exact h.observationIntegral_indicator_Iio_ae_eq hb
  have hΨE_mem : ∀ b ≤ T, Ψ ((hE b).toLp _) ∈ S := fun b hb ↦ Or.inr ⟨b, hb, hΨE b hb⟩
  -- the map `Φ (c, φ) = c + ∫_0^T φ dZ`
  let Φ : ℝ × Lp ℝ 2 (timeVolume 0 T) →L[ℝ] Lp ℝ 2 P :=
    (ContinuousLinearMap.toSpanSingleton ℝ one).coprod Ψ
  have hΦ_apply : ∀ c φ, Φ (c, φ) = c • one + Ψ φ := fun c φ ↦ by
    simp [Φ]
  have hΦ : ∀ c φ, (Φ (c, φ) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ c + observationIntegral X V G D ℱ P T φ ω := by
    intro c φ
    rw [hΦ_apply]
    filter_upwards [Lp.coeFn_add (c • one) (Ψ φ), Lp.coeFn_smul c one, h1.coeFn_toLp, hΨ φ]
      with ω h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul, mul_one]
  -- `Φ` is bounded below, so its range is closed
  obtain ⟨K, hK⟩ := h.exists_le_eLpNorm_const_add_observationIntegral T
  have hbound : ∀ x, ‖x‖ ≤ K * ‖Φ x‖ := by
    rintro ⟨c, φ⟩
    obtain ⟨hc, hφ⟩ := hK c φ (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
    have heq : eLpNorm (fun ω ↦ c + observationIntegral X V G D ℱ P T φ ω) 2 P =
        eLpNorm (Φ (c, φ)) 2 P := eLpNorm_congr_ae (hΦ c φ).symm
    rw [heq] at hc hφ
    have hfin : (K : ℝ≥0∞) * eLpNorm (Φ (c, φ)) 2 P ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)
    rw [Prod.norm_def, Lp.norm_def (Φ (c, φ))]
    refine max_le ?_ ?_
    · have := ENNReal.toReal_mono hfin hc
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] at this
    · have := ENNReal.toReal_mono hfin hφ
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def] at this
  have hclosed : IsClosed (Set.range Φ) :=
    (Φ.antilipschitz_of_bound hbound).isClosed_range Φ.uniformContinuous
  -- the closure of the span lies in the range of `Φ`
  have hle : (Submodule.span ℝ S).topologicalClosure ≤
      LinearMap.range (Φ : ℝ × Lp ℝ 2 (timeVolume 0 T) →ₗ[ℝ] Lp ℝ 2 P) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro W (hW | ⟨t, ht, hW⟩)
      · refine ⟨(1, 0), Lp.ext ?_⟩
        change ((Φ (1, 0) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] W
        rw [hΦ_apply, map_zero, add_zero, one_smul]
        exact h1.coeFn_toLp.trans hW.symm
      · refine ⟨(0, (hE t).toLp _), Lp.ext ?_⟩
        change ((Φ (0, (hE t).toLp _) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] W
        rw [hΦ_apply, zero_smul, zero_add]
        exact (hΨE t ht).trans hW.symm
    · rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
      exact hclosed
  -- the range of `Φ` lies in the closure of the span: the step functions are dense
  have hge : ∀ x, Φ x ∈ (Submodule.span ℝ S).topologicalClosure := by
    rintro ⟨c, φ⟩
    rw [hΦ_apply]
    refine Submodule.add_mem _ (Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ c (Submodule.subset_span hone_mem))) ?_
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < ε / (‖Ψ‖ + 1) := div_pos hε (by positivity)
    obtain ⟨I, a, b, c', habT, hlt⟩ := exists_sum_indicator_Ico_mul_sub_eLpNorm_lt
      (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ) hε'
    set σ : Lp ℝ 2 (timeVolume 0 T) := ∑ k ∈ I, c' k • ((hE (b k)).toLp _ - (hE (a k)).toLp _)
      with hσ_def
    refine ⟨Ψ σ, ?_, ?_⟩
    · rw [hσ_def, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul, map_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (hΨE_mem _ (habT k).2))
        (Submodule.subset_span (hΨE_mem _ ((habT k).1.trans (habT k).2))))
    · have hk : ∀ᵐ t ∂(timeVolume 0 T), ∀ k : ℤ,
          (c' k • ((hE (b k)).toLp _ - (hE (a k)).toLp _) : Lp ℝ 2 (timeVolume 0 T)) t =
            (Ico (a k) (b k)).indicator 1 t * c' k := by
        rw [ae_all_iff]
        intro k
        filter_upwards [Lp.coeFn_smul (c' k) ((hE (b k)).toLp _ - (hE (a k)).toLp _),
          Lp.coeFn_sub ((hE (b k)).toLp _) ((hE (a k)).toLp _), (hE (b k)).coeFn_toLp,
          (hE (a k)).coeFn_toLp] with t h₁ h₂ h₃ h₄
        rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, smul_eq_mul]
        exact mul_indicator_Iio_sub_indicator_Iio (habT k).1 t (c' k)
      have hσ : (φ - σ : Lp ℝ 2 (timeVolume 0 T)) =ᵐ[timeVolume 0 T]
          fun t ↦ φ t - ∑ k ∈ I, (Ico (a k) (b k)).indicator 1 t * c' k := by
        filter_upwards [Lp.coeFn_sub φ σ, Lp.coeFn_finsetSum I
          (fun k ↦ c' k • ((hE (b k)).toLp _ - (hE (a k)).toLp _)), hk] with t h₁ h₂ h₃
        rw [h₁, Pi.sub_apply, hσ_def, h₂, Finset.sum_apply]
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ h₃ k)
      have hnorm : ‖φ - σ‖ < ε / (‖Ψ‖ + 1) := by
        rw [Lp.norm_def, eLpNorm_congr_ae hσ]
        exact (ENNReal.toReal_lt_toReal (hlt.trans ENNReal.ofReal_lt_top).ne
          ENNReal.ofReal_ne_top).2 hlt |>.trans_eq (ENNReal.toReal_ofReal hε'.le)
      rw [dist_eq_norm, ← map_sub]
      calc ‖Ψ (φ - σ)‖ ≤ ‖Ψ‖ * ‖φ - σ‖ := Ψ.le_opNorm _
        _ ≤ ‖Ψ‖ * (ε / (‖Ψ‖ + 1)) := by gcongr
        _ < (‖Ψ‖ + 1) * (ε / (‖Ψ‖ + 1)) := by gcongr; linarith
        _ = ε := mul_div_cancel₀ _ (by positivity)
  -- the range of `Φ` is the set of the `c₀ + ∫_0^T f dZ`
  have hrange : Y ∈ Set.range Φ ↔ ∃ (c₀ : ℝ) (f : ℝ≥0 → ℝ), MemLp f 2 (timeVolume 0 T) ∧
      (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + observationIntegral X V G D ℱ P T f ω := by
    constructor
    · rintro ⟨⟨c, φ⟩, rfl⟩
      exact ⟨c, φ, Lp.memLp φ, hΦ c φ⟩
    · rintro ⟨c, f, hf, hY⟩
      refine ⟨(c, hf.toLp f), Lp.ext ?_⟩
      refine (hΦ c _).trans ?_
      rw [observationIntegral_congr_ae hf.coeFn_toLp]
      exact hY.symm
  have hiff : Y ∈ (Submodule.span ℝ S).topologicalClosure ↔ Y ∈ Set.range Φ := by
    constructor
    · intro hY
      obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (hle hY)
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact hge x
  rw [hiff, hrange]
  exact Iff.rfl

end AnalysisBase.Stochastic
