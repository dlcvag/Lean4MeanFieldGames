/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ContinuousModification
import AnalysisBase.Stochastic.ElementaryIntegralProcess
import AnalysisBase.Stochastic.ItoIntegralWContinuousVersion

/-! # Continuous martingales converging uniformly to the Itô integral on `W`

Øksendal, *Stochastic Differential Equations*, Section 3.3, p. 35: the integral of a process `f`
of the class `W` (Definition 3.3.2) is the limit in probability of the integrals of elementary
processes `φ_n` with `∫_0^T (φ_n - f)² dt → 0` in probability, and "as before" it has a
`t`-continuous version. This file records what that construction gives besides the version itself.
For a real Brownian motion `B` for `ℱ` with almost surely continuous paths, a filtration whose
`ℱ_0` contains the null sets (Øksendal, Definition 3.1.2), `f ∈ W(0, T)` and a version `M` of
`t ↦ ∫_0^t f dB` with paths almost surely continuous on `[0, T]`, there are martingales `I_n` for
`ℱ`, with every path continuous, `I_n(0) = 0` and `I_n(t) = I_n(T)` for `t ≥ T`, such that almost
surely `I_n → M` uniformly on `[0, T]`. These approximations are what the localization argument
for the integral on `W` uses.

The proof follows the construction of the continuous version
(`AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW`).

* **Approximation.** A fast approximation `φ_n` of `f` on `[0, T]`
  (`exists_elementary_fast_tendsto_lintegral_sq_sub`) has indefinite integrals
  `t ↦ ∫_0^t φ_n dB` that are martingales (`martingale_elementaryIntegralProcess`), with paths
  continuous where those of `B` are (`continuous_elementaryIntegralProcess`), and constant from
  time `T` on (`elementaryIntegralProcess_of_le`).
* **The good event.** On a measurable event `G` of full measure, every path of these integrals is
  continuous and, for `n` large, they are `2⁻ⁿ`-close to the next ones uniformly on `[0, T]`
  (`exists_measurableSet_ae_dist_elementaryIntegralProcess_le`), so they converge uniformly on
  `[0, T]` to their pointwise limit `L`, which is continuous on `[0, T]`.
* **Null sets.** The complement of `G` is a measurable null set, so it is in `ℱ_0`, and so is
  `G`. The processes `I_n = 1_G ∫_0^· φ_n dB` are then adapted, and almost surely equal to the
  martingales `∫_0^· φ_n dB` at each time, hence martingales (`Martingale.congr`); every path of
  `I_n` is continuous, since off `G` it is `0`.
* **Identification.** For `t ∈ [0, T]`, `∫_0^t φ_n dB → ∫_0^t f dB` in probability
  (`tendstoInMeasure_elementaryIntegralProcess_itoIntegralW`), and a subsequence converges almost
  surely, so `L_t = ∫_0^t f dB = M_t` almost surely. Both `L` and `M` are almost surely
  continuous on `[0, T]`, so almost surely they agree at every time of `[0, T]` at once
  (`ae_forall_mem_eq_of_continuousOn`), and there `I_n → M` uniformly on `[0, T]`.

## Main results

* `AnalysisBase.Stochastic.exists_martingale_tendstoUniformlyOn_itoIntegralW`: martingales with
  continuous paths, starting at `0` and constant after `T`, converging almost surely to a
  continuous version of `t ↦ ∫_0^t f dB` uniformly on `[0, T]`. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Continuous martingales converging uniformly to the Itô integral on `W`** (Øksendal,
Section 3.3, p. 35). For a real Brownian motion `B` for `ℱ` with almost surely continuous paths,
a filtration whose `ℱ 0` contains the null sets, `f ∈ W(0, T)` and a version `M` of
`t ↦ ∫_0^t f dB` on `[0, T]` with almost surely continuous paths there, there are martingales
`I n` with every path continuous, starting at `0` and constant after `T`, that converge to `M`
uniformly on `[0, T]` almost surely. -/
theorem exists_martingale_tendstoUniformlyOn_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hM : ∀ t ∈ Set.Icc 0 T, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) :
    ∃ I : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, Martingale (I n) ℱ P) ∧
      (∀ n ω, Continuous fun t ↦ I n t ω) ∧ (∀ n ω, I n 0 ω = 0) ∧
      (∀ n t ω, T ≤ t → I n t ω = I n T ω) ∧
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ I n t ω) (fun t ↦ M t ω) atTop (Set.Icc 0 T) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hfm : Measurable (Function.uncurry f) := hf.1
  obtain ⟨Φ, hΦconv, hΦfast⟩ := exists_elementary_fast_tendsto_lintegral_sq_sub hf
  obtain ⟨G, hGmeas, hGae, hGgood⟩ :=
    exists_measurableSet_ae_dist_elementaryIntegralProcess_le hB hBc hΦfast
  -- The good event is in `ℱ 0`, and so in every `ℱ t`: its complement is a measurable null set.
  have hG0 : MeasurableSet[ℱ 0] G := (hnull Gᶜ hGmeas.compl (mem_ae_iff.1 hGae)).of_compl
  have hGt : ∀ t, MeasurableSet[ℱ t] G := fun t ↦ ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) G hG0
  -- On the good event the paths converge uniformly on `[0, T]` to their pointwise limit.
  have hunif : ∀ ω ∈ G, TendstoUniformlyOn (fun n t ↦ elementaryIntegralProcess B (Φ n) t ω)
      (fun t ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)) atTop
      (Set.Icc 0 T) :=
    fun ω hω ↦ tendstoUniformlyOn_limUnder_of_dist_le_geometric (hGgood ω hω).2
  -- At each time of `[0, T]` the pointwise limit is `∫_0^t f dB`, and so `M t`, almost surely.
  have hLM : ∀ t ∈ Set.Icc 0 T,
      (fun ω ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)) =ᵐ[P] M t := by
    intro t ht
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_elementaryIntegralProcess_itoIntegralW hB hfm hΦconv
        ht.2).exists_seq_tendsto_ae
    filter_upwards [hae, hGae, hM t ht] with ω hω hωG hωM
    rw [hωM]
    exact tendsto_nhds_unique (((hunif ω hωG).tendsto_at ht).comp hns.tendsto_atTop) hω
  -- Both are almost surely continuous on `[0, T]`, so almost surely they agree on all of it.
  have hLMall : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T,
      limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω) = M t ω := by
    refine ae_forall_mem_eq_of_continuousOn
      (X := fun t ω ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)) (Y := M)
      ?_ hMc hLM
    filter_upwards [hGae] with ω hω
    exact (hunif ω hω).continuousOn
      (Frequently.of_forall fun n ↦ ((hGgood ω hω).1 n).continuousOn)
  refine ⟨fun n t ↦ G.indicator (elementaryIntegralProcess B (Φ n) t), fun n ↦ ?_,
    fun n ω ↦ ?_, fun n ω ↦ ?_, fun n t ω ht ↦ ?_, ?_⟩
  · -- A martingale: adapted since `G ∈ ℱ 0`, and almost surely equal to a martingale.
    refine (martingale_elementaryIntegralProcess hB (Φ n)).congr
      (fun t ↦ ((martingale_elementaryIntegralProcess hB (Φ n)).stronglyMeasurable t).indicator
        (hGt t)) fun t ↦ ?_
    filter_upwards [hGae] with ω hω
    exact (Set.indicator_of_mem hω _).symm
  · -- Every path is continuous: on `G` by the choice of `G`, and off `G` it is `0`.
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hGgood ω hω).1 n
    · simp only [Set.indicator_of_notMem hω]
      exact continuous_const
  · -- The paths start at `0`, since `B_{b ∧ 0} - B_{a ∧ 0} = B_0 - B_0`.
    dsimp only
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      simp [elementaryIntegralProcess, ElementaryGen.integralProcess, Finsupp.sum]
    · exact Set.indicator_of_notMem hω _
  · -- From time `T` on, the indefinite integrals are constant.
    dsimp only
    rw [elementaryIntegralProcess_of_le B (Φ n) ht, elementaryIntegralProcess_of_le B (Φ n) le_rfl]
  · -- Uniform convergence to `M` on `[0, T]`, on `G` and where `L` and `M` agree on `[0, T]`.
    filter_upwards [hGae, hLMall] with ω hωG hω
    have h1 : TendstoUniformlyOn (fun n t ↦ G.indicator (elementaryIntegralProcess B (Φ n) t) ω)
        (fun t ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω)) atTop
        (Set.Icc 0 T) :=
      (hunif ω hωG).congr (Eventually.of_forall fun n t _ ↦ (Set.indicator_of_mem hωG _).symm)
    exact h1.congr_right hω

end AnalysisBase.Stochastic
