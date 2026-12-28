/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.SDEStability
import AnalysisBase.Stochastic.StrongMarkovProperty

/-! # Itô diffusions are Feller-continuous

Øksendal, *Stochastic Differential Equations*, Lemma 8.1.4: `x ↦ E^x[g(X_t)]` is lower
semicontinuous if `g ≥ 0` is, and bounded and continuous if `g` is.

**Proof.** By the stability estimate (5.2.10), `E|X^y_t - X^x_t|² ≤ C |y - x|²`. So if `x_k → x`,
then `X^{x_k}_t → X^x_t` in mean square, hence in probability, and almost surely along a
subsequence. Along it, Fatou's lemma gives
`E[g(X^x_t)] ≤ E[lim inf g(X^{x_k}_t)] ≤ lim inf E[g(X^{x_k}_t)]` for a lower semicontinuous
`g ≥ 0`. Since every sequence that tends to `x` has such a subsequence, a) follows. Statement b) is
the case of one time in `continuous_integral_comp_of_isItoDiffusion`, which the proof of the strong
Markov property uses for bounded continuous functions of the values at finitely many times.

## Main results

* `AnalysisBase.Stochastic.exists_seq_tendsto_ae_of_isItoDiffusion`: if `x_k → x`, then
  `X^{x_k}_t → X^x_t` almost surely along a subsequence.
* `AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion`: Lemma 8.1.4 a).
* `AnalysisBase.Stochastic.continuous_integral_comp_apply_of_isItoDiffusion`: Lemma 8.1.4 b). -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- **Diffusions started at nearby points**: let `X y` be the Itô diffusions with the same
coefficients started at `y`, and let `x_k → x`. Then `X^{x_k}_t → X^x_t` almost surely along a
subsequence. By (5.2.10) the convergence is in mean square along the whole sequence. -/
theorem exists_seq_tendsto_ae_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) (t : ℝ≥0) {x : EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin n)} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ X (u (ms k)) t ω) atTop (𝓝 (X x t ω)) := by
  have := (hX x).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := (hX x).exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  obtain ⟨hbm, hσm⟩ := measurable_of_lipschitz hD
  have hm : ∀ y, Measurable fun ω ↦ X y t ω := fun y ↦
    (hX y).measurable.comp measurable_prodMk_left
  -- (5.2.10)
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (4 * (1 + t) * D ^ 2 * t)) with hc
  have hest : ∀ y, ∫⁻ ω, ‖X y t ω - X x t ω‖ₑ ^ 2 ∂P ≤ c * ‖y - x‖ₑ ^ 2 := fun y ↦ by
    have h := lintegral_norm_sub_sq_le_of_isSDESolution (hX x).brownian hbm hσm
      (fun _ _ ↦ hC) (fun _ _ ↦ hD) measurable_const measurable_const
      ((hX y).isSDESolution t) ((hX x).isSDESolution t) le_rfl
    simpa only [lintegral_const, measure_univ, mul_one] using h
  -- the right side tends to `0` along the sequence
  have h1 : Tendsto (fun k ↦ ‖u k - x‖ₑ) atTop (𝓝 0) := by
    have h := (continuous_enorm.tendsto (x - x)).comp (hu.sub_const x)
    rwa [sub_self, enorm_zero] at h
  have h2 : Tendsto (fun k ↦ (c * ‖u k - x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (ENNReal.Tendsto.const_mul (a := c) (ENNReal.Tendsto.pow (n := 2) h1)
      (Or.inr ENNReal.ofReal_ne_top)).ennrpow_const (1 / 2)
    have h0 : (c * (0 : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = 0 := by simp
    rwa [h0] at h
  have hmeas : TendstoInMeasure P (fun k ω ↦ X (u k) t ω) atTop fun ω ↦ X x t ω := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ zero_le) fun k ↦ ?_
    change eLpNorm ((fun ω ↦ X (u k) t ω) - fun ω ↦ X x t ω) 2 P ≤ _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hm (u k)).sub (hm x)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply]
    exact ENNReal.rpow_le_rpow (hest (u k)) (by norm_num)
  exact hmeas.exists_seq_tendsto_ae

/-- **Lower semicontinuity in the starting point** (Øksendal, Lemma 8.1.4 a)): if `g ≥ 0` is lower
semicontinuous, then so is `x ↦ E^x[g(X_t)]`. -/
theorem lowerSemicontinuous_lintegral_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (t : ℝ≥0) :
    LowerSemicontinuous fun x ↦ ∫⁻ ω, g (X x t ω) ∂P := by
  have hm : ∀ y, Measurable fun ω ↦ X y t ω := fun y ↦
    (hX y).measurable.comp measurable_prodMk_left
  intro x y hy
  -- otherwise `E[g(X^{x_k}_t)] ≤ y` along a sequence `x_k → x`
  by_contra hcon
  obtain ⟨u, hu, hun⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨ms, -, hae⟩ := exists_seq_tendsto_ae_of_isItoDiffusion hX t hu
  refine absurd hy (not_lt.2 ?_)
  calc ∫⁻ ω, g (X x t ω) ∂P
      ≤ ∫⁻ ω, liminf (fun k ↦ g (X (u (ms k)) t ω)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        exact (hg.le_liminf _).trans (liminf_le_liminf_of_le hω)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, g (X (u (ms k)) t ω) ∂P) atTop :=
        lintegral_liminf_le fun k ↦ hg.measurable.comp (hm _)
    _ ≤ liminf (fun _ : ℕ ↦ y) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦ not_lt.1 (hun (ms k)))
    _ = y := liminf_const y

/-- **Itô diffusions are Feller-continuous** (Øksendal, Lemma 8.1.4 b)): if `g` is bounded and
continuous, then so is `x ↦ E^x[g(X_t)]`. -/
theorem continuous_integral_comp_apply_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) (t : ℝ≥0) :
    Continuous fun x ↦ ∫ ω, g (X x t ω) ∂P := by
  obtain ⟨M, hM⟩ := hgb
  exact continuous_integral_comp_of_isItoDiffusion hX {t} (.ofNormedAddCommGroup
    (fun w ↦ g (w ⟨t, Finset.mem_singleton_self t⟩)) (hg.comp (continuous_apply _)) M
    fun w ↦ hM _)

end AnalysisBase.Stochastic
