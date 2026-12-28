/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaMultidimIncrements
import AnalysisBase.Stochastic.ItoFormulaMultidimLimits

/-! # The general Itô formula along exact increments, with the limits proved

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1. Let `B` be an
`m`-dimensional Brownian motion for the filtration `ℱ`, and let the increments of a process `X` in
`ℝⁿ` along partitions of `[0, t]` whose mesh tends to `0` be given exactly by
`ΔXᵢ(j) = ∫_{τ_j}^{τ_{j+1}} uᵢ ds + ∑_l v_il(τ_j) ΔB_l(j)`, with the `v_il` bounded, adapted and
constant on each interval of the partitions. This file proves the two limits in probability that
`ae_eq_ito_formula_multidim_of_increments_of_limits` takes as hypotheses: the rule
`dB_l dB_l' = δ_ll' dt` along the partitions
(`tendstoInMeasure_sum_sum_mul_inc_mul_inc_sub_of_mesh`), and the convergence of the left-point
sums of the `dB`-terms to the Itô integrals (`tendstoInMeasure_sum_sum_mul_inc_itoIntegralW`). It is
the `n`-dimensional analogue of `AnalysisBase.Stochastic.ItoFormulaExactIncrements`.

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim_of_increments`: almost surely,
  `g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl) ds
    + ∑_l ∫_0^t ∑ᵢ ∂ᵢg v_il dB_l`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The general Itô formula along exact increments** (Øksendal, proof of Theorem 4.2.1): let `B`
be an `m`-dimensional Brownian motion for `ℱ` with almost every path continuous. Let `X` be a
jointly measurable, adapted process in `ℝⁿ` with almost every path continuous, whose increments
along partitions `τ N` of `[0, t]` with mesh tending to `0` are, almost surely,
`ΔXᵢ(j) = ∫_{τ_j}^{τ_{j+1}} uᵢ ds + ∑_l v_il(τ_j) ΔB_l(j)`, where the paths of the `uᵢ` are almost
surely integrable on `[0, t]` and the `v_il` are jointly measurable, adapted, bounded and constant
on each interval of the partitions. If `g` is `C²` on `[0, ∞) × ℝⁿ` and vanishes for `‖x‖ ≥ R`, then
almost surely
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl) ds
  + ∑_l ∫_0^t ∑ᵢ ∂ᵢg v_il dB_l`. -/
theorem ae_eq_ito_formula_multidim_of_increments {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X))
    (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω)
    (hum : ∀ i, Measurable (Function.uncurry (u i)))
    (hu : ∀ᵐ ω ∂P, ∀ i, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞)
    (hvm : ∀ i l, Measurable (Function.uncurry (v i l))) (hva : ∀ i l, Adapted ℱ (v i l))
    {M : ℝ} (hvM : ∀ i l s ω, |v i l s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), ∀ i l,
      v i l s = v i l (τ N j))
    (hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, ∀ i, X (τ N (j + 1)) ω i - X (τ N j) ω i =
      ∫ s, u i s ω ∂(timeVolume (τ N j) (τ N (j + 1))) +
        ∑ l, v i l (τ N j) ω * (B (τ N (j + 1)) ω l - B (τ N j) ω l))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support_multidim hg hgR t
  have hG : ∀ i : Fin n, ContinuousOn
      (Function.uncurry fun s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1))
      (Set.Ici 0 ×ˢ Set.univ) := fun i ↦
    (continuousOn_fderiv_slice_multidim hg).clm_apply continuousOn_const
  refine ae_eq_ito_formula_multidim_of_increments_of_limits hBc hτ hτ0 hτK hmesh hXa hXc hum hu
    hvm hva hvM hvτ hΔ hg hgR
    (fun c hcm C hcb ↦ tendstoInMeasure_sum_sum_mul_inc_mul_inc_sub_of_mesh hB hτ hτ0 hτK hmesh
      c hcm C hcb) ?_
  refine tendstoInMeasure_sum_sum_mul_inc_itoIntegralW hB hτ hτ0 hτK hmesh
    (h := fun i s ω ↦ fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1))
    (fun i ↦ measurable_uncurry_comp_of_continuousOn_multidim (hG i) hXm)
    (fun i ↦ adapted_comp_of_continuousOn_multidim (hG i) hXa) (fun i ↦ ?_) (D := D)
    (fun i s ω hs ↦ (hD s (X s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs)).2.1 i)
    hvm hva hvM hvτ
  filter_upwards [hXc] with ω hω
  exact ((hG i).comp_continuous (NNReal.continuous_coe.prodMk hω)
    fun s ↦ ⟨NNReal.coe_nonneg s, Set.mem_univ _⟩).continuousOn

end AnalysisBase.Stochastic
