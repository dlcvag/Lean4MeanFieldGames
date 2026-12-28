/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.Stochastic.SDEIterateBound

/-!
# The Picard iterates converge to the solution of an SDE

Øksendal, *Stochastic Differential Equations*, proof of Theorem 5.2.1: let `B` be an
`m`-dimensional Brownian motion for a filtration `ℱ`, let `b` and `σ` satisfy the growth
condition (5.2.1) and the Lipschitz condition (5.2.2) for `t ≤ T`, and let `X` solve
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`. If jointly measurable adapted
processes `Y_k` with `E ∫_0^T |Y_k(t)|² dt < ∞` satisfy the Picard recursion (5.2.12),
`Y_{k+1}(t) = Z + ∫_0^t b(s, Y_k(s)) ds + ∫_0^t σ(s, Y_k(s)) dB_s`, then
`E|X_t - Y_k(t)|² → 0` for each `t ≤ T`, and so `Y_k(t) → X_t` in probability.

The proof is the estimate of Øksendal's uniqueness proof. With `v_k(t) = E|X_t - Y_k(t)|²` and
`A₀ = 2 (1 + T) D²`, the estimate `lintegral_norm_sub_sq_le_of_sde`, applied to `X` and `Y_k`,
gives `v_{k+1}(t) ≤ A₀ ∫_0^t v_k(s) ds` for `t ≤ T`. By (5.2.5) for `X` and for `Y_0`,
`∫_0^T v_0 < ∞`, so `v_1` is bounded on `[0, T]` and `v_2(t) ≤ A t` for a constant `A ≥ A₀`.
The bound of the Picard iterates, `le_ofReal_exp_mul_geometric`, then gives
`v_{k+2}(t) ≤ e^{4AT} 4⁻ᵏ`. The first process `Y_0` need not be `Z`.

This is groundwork for Øksendal's Lemma 5.3.1 (weak uniqueness): on its own probability space, a
solution is the `L²` limit of the Picard iterates.

## Main results

* `AnalysisBase.Stochastic.tendsto_lintegral_sq_sub_of_isSDESolution`: `E|X_t - Y_k(t)|² → 0`
  for `t ≤ T`.
* `AnalysisBase.Stochastic.tendstoInMeasure_of_isSDESolution`: `Y_k(t) → X_t` in probability
  for `t ≤ T`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- The pointwise inequality `|x - y|² ≤ 2 |x|² + 2 |y|²`, in `ℝ≥0∞`. -/
private lemma enorm_sub_sq_le_two_mul_enorm_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) : ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simp only [enorm_eq_nnnorm]
  have h2 : ‖x - y‖₊ ^ 2 ≤ 2 * ‖x‖₊ ^ 2 + 2 * ‖y‖₊ ^ 2 :=
    calc ‖x - y‖₊ ^ 2 ≤ (‖x‖₊ + ‖y‖₊) ^ 2 := by gcongr; exact nnnorm_sub_le x y
      _ ≤ 2 * (‖x‖₊ ^ 2 + ‖y‖₊ ^ 2) := add_sq_le
      _ = 2 * ‖x‖₊ ^ 2 + 2 * ‖y‖₊ ^ 2 := mul_add _ _ _
  exact_mod_cast h2

/-- A bound for each `s ≤ t` integrates over `[0, t]` to the bound times `t`. -/
private lemma lintegral_timeVolume_le_mul_of_forall_le {t : ℝ≥0} {f : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ s ≤ t, f s ≤ c) : ∫⁻ s, f s ∂(timeVolume 0 t) ≤ c * t := by
  have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
  calc ∫⁻ s, f s ∂(timeVolume 0 t) ≤ ∫⁻ _, c ∂(timeVolume 0 t) :=
        lintegral_mono_ae (hmem.mono fun s hs ↦ h s hs.2)
    _ = c * t := by rw [lintegral_const, timeVolume_univ]; simp

end Helpers

/-- **The Picard iterates converge to the solution** (Øksendal, proof of Theorem 5.2.1): let `B`
be an `m`-dimensional Brownian motion for `ℱ`, let `b` and `σ` be measurable, with linear growth
(5.2.1) and Lipschitz (5.2.2) in `x` for `t ≤ T`, and let `X` solve
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`. Let `Y_k` be jointly measurable
adapted processes with `E ∫_0^T |Y_k(t)|² dt < ∞` (5.2.5) that satisfy the Picard recursion
(5.2.12), `Y_{k+1}(t) = Z + ∫_0^t b(s, Y_k(s)) ds + ∫_0^t σ(s, Y_k(s)) dB_s`, almost surely for
each `t ≤ T` and coordinate by coordinate. Then `E|X_t - Y_k(t)|² → 0` for each `t ≤ T`. The
first process `Y_0` need not be `Z`. -/
theorem tendsto_lintegral_sq_sub_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T)
    {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : ∀ k, Measurable (Function.uncurry (Y k))) (hYa : ∀ k, Adapted ℱ (Y k))
    (hY2 : ∀ k, ∫⁻ ω, ∫⁻ t, ‖Y k t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hYeq : ∀ k, ∀ t ≤ T, ∀ i, (fun ω ↦ Y (k + 1) t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y k s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y k s ω) i j) ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun k ↦ ∫⁻ ω, ‖X t ω - Y k t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  -- the step `v_{k+1}(s) ≤ A₀ ∫_0^s v_k`, from the Lipschitz condition (5.2.2)
  have hstep : ∀ k, ∀ s ≤ T, ∫⁻ ω, ‖X s ω - Y (k + 1) s ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
        ∫⁻ r, ∫⁻ ω, ‖X r ω - Y k r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 s) :=
    fun k s hs ↦ lintegral_norm_sub_sq_le_of_sde hB hb hσ hC hD hX.measurable hX.adapted
      hX.lintegral_sq_lt_top (hYm k) (hYa k) (hY2 k) hs (hX.ae_eq s hs) (hYeq k s hs)
  -- `∫_0^T v_0 < ∞`, from (5.2.5) for `X` and for `Y 0`
  obtain ⟨M, hM_eq⟩ : ∃ M, ∫⁻ r, ∫⁻ ω, ‖X r ω - Y 0 r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) = M :=
    ⟨_, rfl⟩
  have hM : M < ∞ := by
    rw [← hM_eq]
    have hX2 : Measurable (Function.uncurry fun r ω ↦ ‖X r ω‖ₑ ^ 2) :=
      hX.measurable.enorm.pow_const 2
    have hY02 : Measurable (Function.uncurry fun r ω ↦ ‖Y 0 r ω‖ₑ ^ 2) :=
      (hYm 0).enorm.pow_const 2
    calc ∫⁻ r, ∫⁻ ω, ‖X r ω - Y 0 r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T)
        ≤ ∫⁻ r, ∫⁻ ω, (2 * ‖X r ω‖ₑ ^ 2 + 2 * ‖Y 0 r ω‖ₑ ^ 2) ∂P ∂(timeVolume 0 T) :=
          lintegral_mono fun r ↦ lintegral_mono fun ω ↦
            enorm_sub_sq_le_two_mul_enorm_sq_add _ _
      _ = ∫⁻ ω, ∫⁻ r, (2 * ‖X r ω‖ₑ ^ 2 + 2 * ‖Y 0 r ω‖ₑ ^ 2) ∂(timeVolume 0 T) ∂P :=
          lintegral_lintegral_swap ((hX2.const_mul 2).add (hY02.const_mul 2)).aemeasurable
      _ = 2 * ∫⁻ ω, ∫⁻ r, ‖X r ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P +
            2 * ∫⁻ ω, ∫⁻ r, ‖Y 0 r ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P :=
          lintegral_lintegral_const_mul_add hX2 ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hX.lintegral_sq_lt_top,
            ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hY2 0)⟩
  -- the constants
  have hA₀ : 0 ≤ 2 * (1 + (T : ℝ)) * D ^ 2 := by positivity
  obtain ⟨A, hA₁, hA₂⟩ : ∃ A : ℝ,
      2 * (1 + T) * D ^ 2 * (2 * (1 + T) * D ^ 2 * M.toReal) ≤ A ∧ 2 * (1 + T) * D ^ 2 ≤ A :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hA : 0 ≤ A := hA₀.trans hA₂
  -- `v_1 ≤ A₀ M` on `[0, T]`
  have hv1 : ∀ s ≤ T, ∫⁻ ω, ‖X s ω - Y 1 s ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (2 * (1 + T) * D ^ 2) * M := by
    intro s hs
    refine (hstep 0 s hs).trans (mul_le_mul_right ?_ _)
    rw [← hM_eq]
    exact lintegral_mono' (timeVolume_zero_mono hs) le_rfl
  -- `v_2(s) ≤ A s` on `[0, T]`
  have hv2 : ∀ s ≤ T, ∫⁻ ω, ‖X s ω - Y (0 + 2) s ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (A * s) := by
    intro s hs
    have h1 : ∫⁻ r, ∫⁻ ω, ‖X r ω - Y 1 r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 s) ≤
        ENNReal.ofReal (2 * (1 + T) * D ^ 2) * M * s :=
      lintegral_timeVolume_le_mul_of_forall_le fun r hr ↦ hv1 r (hr.trans hs)
    calc ∫⁻ ω, ‖X s ω - Y (0 + 2) s ω‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
            ∫⁻ r, ∫⁻ ω, ‖X r ω - Y 1 r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 s) := hstep 1 s hs
      _ ≤ ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
            (ENNReal.ofReal (2 * (1 + T) * D ^ 2) * M * s) := mul_le_mul_right h1 _
      _ = ENNReal.ofReal (2 * (1 + T) * D ^ 2 * (2 * (1 + T) * D ^ 2 * M.toReal) * s) := by
          rw [ENNReal.ofReal_mul' (NNReal.coe_nonneg s), ENNReal.ofReal_mul hA₀,
            ENNReal.ofReal_mul hA₀, ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_coe_nnreal]
          exact (mul_assoc _ _ _).symm
      _ ≤ ENNReal.ofReal (A * s) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA₁ (NNReal.coe_nonneg s))
  -- the later steps, with the constant `A`
  have hvs : ∀ k, ∀ s ≤ T, ∫⁻ ω, ‖X s ω - Y (k + 1 + 2) s ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal A * ∫⁻ r, ∫⁻ ω, ‖X r ω - Y (k + 2) r ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 s) :=
    fun k s hs ↦ (hstep (k + 2) s hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA₂) _)
  have hgeo := le_ofReal_exp_mul_geometric hA
    (v := fun k s ↦ ∫⁻ ω, ‖X s ω - Y (k + 2) s ω‖ₑ ^ 2 ∂P) hv2 hvs
  -- the limit
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (4 * A * T) * (1 / 4) ^ k)) atTop
      (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (Real.exp (4 * A * T))
    rw [mul_zero] at h
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun k ↦ hgeo k t ht

/-- **The Picard iterates converge to the solution in probability** (Øksendal, proof of Theorem
5.2.1): under the hypotheses of `tendsto_lintegral_sq_sub_of_isSDESolution`, for each `t ≤ T`,
`Y_k(t) → X_t` in probability. -/
theorem tendstoInMeasure_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T)
    {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : ∀ k, Measurable (Function.uncurry (Y k))) (hYa : ∀ k, Adapted ℱ (Y k))
    (hY2 : ∀ k, ∫⁻ ω, ∫⁻ t, ‖Y k t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hYeq : ∀ k, ∀ t ≤ T, ∀ i, (fun ω ↦ Y (k + 1) t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y k s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y k s ω) i j) ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    TendstoInMeasure P (fun k ↦ Y k t) atTop (X t) := by
  have hv := tendsto_lintegral_sq_sub_of_isSDESolution hB hb hσ hC hD hX hYm hYa hY2 hYeq ht
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h : ∀ k, eLpNorm (Y k t - X t) 2 P =
      (∫⁻ ω, ‖X t ω - Y k t ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    intro k
    have hm : AEStronglyMeasurable (Y k t - X t) P :=
      (((hYm k).comp measurable_prodMk_left).sub
        (hX.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.sub_apply, enorm_sub_rev, ENNReal.rpow_two]
  refine Tendsto.congr (fun k ↦ (h k).symm) ?_
  have h2 := hv.ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h2

end AnalysisBase.Stochastic
