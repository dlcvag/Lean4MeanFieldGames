/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoFormulaMultidimElementaryProcess
import AnalysisBase.Stochastic.ItoIntegralWLinear

/-! # Itô processes with elementary coefficients approximate an `n`-dimensional Itô process

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1. Let
`X_i(s) = X_i(0) + ∫_0^s u_i dr + ∑_l ∫_0^s v_il dB_l` be an `n`-dimensional Itô process, and let
`φ_k i` and `ψ_k i l` be elementary processes on `[0, t]` with `∫_0^t |φ_k i - u_i| dr → 0` and
`∫_0^t (ψ_k i l - v_il)² dr → 0` in probability. Then each coordinate of the Itô process with
elementary coefficients `elementaryItoProcessMultidim B (X 0) (φ k) (ψ k)` converges to that of
`X_s` in probability, for each `s ≤ t`. This is the `n`-dimensional analogue of
`AnalysisBase.Stochastic.tendstoInMeasure_elementaryItoProcess`.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_elementaryItoProcessMultidim`: the convergence of each
  coordinate in probability. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The path of an elementary process is integrable for a finite measure. -/
private lemma integrable_sum_process_approx (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun r ↦ φ.sum fun γ c ↦ c * γ.process r ω) μ := by
  unfold Finsupp.sum
  refine integrable_finsetSum _ fun γ _ ↦ ?_
  change Integrable (fun r ↦ φ γ * ((Set.Ico γ.a γ.b).indicator 1 r * γ.e ω)) μ
  exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const (γ.e ω)).const_mul _

/-- A constant sequence of real functions converges in measure to its value. -/
private lemma tendstoInMeasure_const_self_approx {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} (g : α → ℝ) : TendstoInMeasure μ (fun _ : ℕ ↦ g) atTop g := by
  intro ε hε
  have h : ∀ x, ¬ ε ≤ edist (g x) (g x) := fun x ↦ by
    rw [edist_self]
    exact not_le.2 hε
  simp only [h, Set.ofPred_false, measure_empty]
  exact tendsto_const_nhds

/-- Lebesgue measure on `[0, s]` is at most Lebesgue measure on `[0, t]` for `s ≤ t`. -/
private lemma timeVolume_zero_le_approx {s t : ℝ≥0} (hs : s ≤ t) :
    timeVolume 0 s ≤ timeVolume 0 t := by
  rw [timeVolume_eq_restrict le_rfl hs]
  exact Measure.restrict_le_self

/-- **The Itô processes with elementary coefficients converge at each time** (Øksendal, proof of
Theorem 4.2.1): let `B` be an `m`-dimensional Brownian motion for `ℱ` and `X` the `n`-dimensional
Itô process `dX_i = u_i dt + ∑_l v_il dB_l`, and let `φ_k i` and `ψ_k i l` be elementary processes
on `[0, t]` with `∫_0^t |φ_k i - u_i| dr → 0` and `∫_0^t (ψ_k i l - v_il)² dr → 0` in probability.
Then, for every `s ≤ t` and every coordinate `i`,
`X_i(0) + ∫_0^s φ_k i dr + ∑_l ∫_0^s ψ_k i l dB_l → X_i(s)` in probability. -/
theorem tendstoInMeasure_elementaryItoProcessMultidim {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hX : IsItoProcessMultidim X u v B ℱ P) {t : ℝ≥0}
    {φ : ℕ → Fin n → (ElementaryGen ℱ 0 t →₀ ℝ)}
    {ψ : ℕ → Fin n → Fin m → (ElementaryGen ℱ 0 t →₀ ℝ)}
    (hφ : ∀ i, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ‖((φ k i).sum fun γ c ↦ c * γ.process s ω) - u i s ω‖ₑ ∂(timeVolume 0 t)}) atTop
      (𝓝 0))
    (hψ : ∀ i l, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal ((((ψ k i l).sum fun γ c ↦ c * γ.process s ω) - v i l s ω) ^ 2)
        ∂(timeVolume 0 t)}) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ≤ t) (i : Fin n) :
    TendstoInMeasure P (fun k ω ↦ elementaryItoProcessMultidim B (X 0) (φ k) (ψ k) s ω i) atTop
      (fun ω ↦ X s ω i) := by
  -- the drift integrals converge in probability
  have hdrift : TendstoInMeasure P
      (fun k ω ↦ ∫ r, ((φ k i).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s)) atTop
      (fun ω ↦ ∫ r, u i r ω ∂(timeVolume 0 s)) := by
    have key : ∀ ω, (∀ t' : ℝ≥0, ∫⁻ r, ‖u i r ω‖ₑ ∂(timeVolume 0 t') < ∞) → ∀ k,
        ENNReal.ofReal (dist (∫ r, ((φ k i).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s))
          (∫ r, u i r ω ∂(timeVolume 0 s))) ≤
        ∫⁻ r, ‖((φ k i).sum fun γ c ↦ c * γ.process r ω) - u i r ω‖ₑ ∂(timeVolume 0 t) := by
      intro ω hω k
      have hu : Integrable (fun r ↦ u i r ω) (timeVolume 0 s) :=
        ⟨((hX.measurable_drift i).comp measurable_prodMk_right).aestronglyMeasurable,
          hasFiniteIntegral_iff_enorm.2 (hω s)⟩
      rw [dist_eq_norm, ← integral_sub (integrable_sum_process_approx (φ k i) ω _) hu,
        ofReal_norm]
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono' (timeVolume_zero_le_approx hs) le_rfl)
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ i ε hε)
      (fun _ ↦ zero_le) fun k ↦ ?_
    refine measure_mono_ae ((hX.ae_lintegral_drift_lt_top i).mono fun ω hω hmem ↦ ?_)
    exact (ENNReal.ofReal_le_ofReal hmem).trans (key ω hω k)
  -- the `dB_l`-terms converge in probability
  have hdB : ∀ l, TendstoInMeasure P
      (fun k ↦ elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ k i l) s) atTop
      (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 s (v i l)) := by
    intro l
    have hBl := hB.isFilteredPreBrownianReal_coord l
    have hv := hX.mem_itoClassW i l s
    have hlim : TendstoInMeasure P (fun k ↦ itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 s
        (fun r ω ↦ (ψ k i l).sum fun γ c ↦ c * γ.process r ω)) atTop
        (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 s (v i l)) := by
      refine tendstoInMeasure_itoIntegralW_of_tendsto hBl (zero_le : (0 : ℝ≥0) ≤ s)
        (fun k ↦ sum_process_mem_itoClassW (ψ k i l) 0 s)
        (fun ω ↦ (hv.1.comp measurable_prodMk_right).aemeasurable) fun ε hε ↦ ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ i l ε hε)
        (fun _ ↦ zero_le) fun k ↦ ?_
      refine measure_mono fun ω hω ↦ ?_
      exact le_trans hω (lintegral_mono' (timeVolume_zero_le_approx hs) le_rfl)
    exact hlim.congr_left fun k ↦
      (elementaryIntegralProcess_ae_eq_itoIntegralW hBl (ψ k i l) s).symm
  have h := TendstoInMeasure.add (TendstoInMeasure.add
    (tendstoInMeasure_const_self_approx fun ω ↦ X 0 ω i) hdrift)
    (tendstoInMeasure_finset_sum Finset.univ fun l _ ↦ hdB l)
  exact h.congr_right (hX.ae_eq i s).symm

end AnalysisBase.Stochastic
