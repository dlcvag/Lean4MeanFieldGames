/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegrationByPartsLimit
import AnalysisBase.Stochastic.RefiningPartition
import AnalysisBase.Stochastic.RiemannStieltjesSum

/-!
# Integration by parts for the Itô integral (Øksendal, Theorem 4.1.5)

Øksendal, *Stochastic Differential Equations*, Theorem 4.1.5: if `f(s, ω)` is continuous and of
bounded variation in `s ∈ [0, t]` for almost every `ω`, then
`∫_0^t f(s) dB_s = f(t) B_t - ∫_0^t B_s df_s`.

Here `∫_0^t B_s df_s` is the Riemann–Stieltjes integral along each path. The proof puts together
two pieces:

* along almost every path, the Riemann–Stieltjes sums of the continuous path of `B` against the
  continuous path of `f`, of bounded variation, converge to one limit `L` whatever the tags
  (`exists_tendsto_riemannStieltjes_sum`);
* wherever the sums with the tags at the right ends converge to some `L` along one sequence of
  partitions, `∫_0^t f dB = f(t) B_t - f(0) B_0 - L` almost surely, by summation by parts
  (`ae_itoIntegralW_eq_of_tendsto_sum_mul_sub`);

and `B_0 = 0` almost surely.

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Integration by parts for the Itô integral** (Øksendal, Theorem 4.1.5): let `B` be a real
Brownian motion for `ℱ` with almost every path continuous, and let `f(s, ω)` be jointly
measurable, adapted to `ℱ`, and, for almost every `ω`, continuous and of bounded variation in
`s ∈ [0, t]`. Then for almost every `ω` the Riemann–Stieltjes integral `L = ∫_0^t B_s df_s` exists,
as the common limit of the sums `∑_j B(σ_j) (f(τ_{j+1}) - f(τ_j))` along tagged partitions of
`[0, t]` whose mesh tends to `0`, and `∫_0^t f(s) dB_s = f(t) B_t - L`. -/
theorem itoIntegralW_eq_mul_sub_riemannStieltjes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B f : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω)
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) {t : ℝ≥0}
    (hfc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Set.Icc 0 t))
    (hfv : ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ f s ω) (Set.Icc 0 t)) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      (∀ (K : ℕ → ℕ) (τ σ : ℕ → ℕ → ℝ≥0), (∀ N, Monotone (τ N)) → (∀ N, τ N 0 = 0) →
        (∀ N, τ N (K N) = t) → (∀ N, ∀ j < K N, σ N j ∈ Set.Icc (τ N j) (τ N (j + 1))) →
        Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
          (𝓝 0) →
        Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
          B (σ N j) ω * (f (τ N (j + 1)) ω - f (τ N j) ω)) atTop (𝓝 L)) ∧
      itoIntegralW B ℱ P 0 t f ω = f t ω * B t ω - L := by
  obtain ⟨K, τ, hτ, hτ0, hτK, hmesh, -⟩ := exists_partitions_refining t ∅
  filter_upwards [ae_itoIntegralW_eq_of_tendsto_sum_mul_sub hB hτ hτ0 hτK hmesh hfm hfa hfc,
    hB.eval_zero_ae_eq_zero, hBc, hfc, hfv] with ω hω hB0 hBcω hfcω hfvω
  obtain ⟨L, hL⟩ := exists_tendsto_riemannStieltjes_sum (g := fun s ↦ B s ω)
    (h := fun s ↦ f s ω) hBcω.continuousOn hfcω hfvω
  refine ⟨L, hL, ?_⟩
  have hR := hL K τ (fun N j ↦ τ N (j + 1)) hτ hτ0 hτK
    (fun N j _ ↦ ⟨hτ N (Nat.le_succ j), le_rfl⟩) hmesh
  rw [hω L hR, hB0, mul_zero, sub_zero]

end AnalysisBase.Stochastic
