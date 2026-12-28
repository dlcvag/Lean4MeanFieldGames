/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# Challenge: `(dB)² = dt` and `dt · dB = 0` as the mesh tends to `0` (Øksendal, Theorem 4.1.2)

Target statements for Øksendal, *Stochastic Differential Equations*, the proof of Theorem 4.1.2:
the two limits "as `Δt_j → 0`" of that proof, for arbitrary partitions
`0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_K = t` of `[0, t]` whose mesh `max_j Δt_j` tends to `0`. For bounded
random variables `a_j`, each `ℱ_{t_j}`-measurable, `∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j → 0` (the
formula `(dB_t)² = dt`, (4.1.13)) and `∑_j a_j Δt_j ΔB_j → 0`, both in `L²(P)`.

* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **`(dB)² = dt` as the mesh tends to `0`** (Øksendal, (4.1.13), in the proof of Theorem 4.1.2):
for a real Brownian motion `B` for `ℱ`, partitions `0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of
`[0, t]` whose mesh tends to `0`, and random variables `a_{N,j}` bounded by a common `M`, each
`ℱ_{τ_{N,j}}`-measurable, `∑_j a_{N,j} (ΔB_j)² - ∑_j a_{N,j} Δτ_j → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {a : ℕ → ℕ → Ω → ℝ} (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range (K N), a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), a N j ω * ((τ N (j + 1) : ℝ) - τ N j)) 2 P) atTop (𝓝 0) := by
  sorry

/-- **`dt · dB = 0` as the mesh tends to `0`** (Øksendal, proof of Theorem 4.1.2): for a real
Brownian motion `B` for `ℱ`, partitions `0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]`
whose mesh tends to `0`, and random variables `a_{N,j}` bounded by a common `M`, each
`ℱ_{τ_{N,j}}`-measurable, `∑_j a_{N,j} Δτ_j ΔB_j → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_mul_inc_of_mesh {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {a : ℕ → ℕ → Ω → ℝ} (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (K N),
        a N j ω * ((τ N (j + 1) : ℝ) - τ N j) * (B (τ N (j + 1)) ω - B (τ N j) ω)) 2 P)
      atTop (𝓝 0) := by
  sorry

end AnalysisBase.Stochastic
