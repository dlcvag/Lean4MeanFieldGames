/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: `∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` (Øksendal, (4.1.13))

Target statement for Øksendal, *Stochastic Differential Equations*, the proof of Theorem 4.1.2
(printed pp. 47–48). With `a(t) = ∂ₓₓg(t, X_t) v²(t, ω)` and `a_j = a(t_j)`, the book establishes
`∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` in `L²(P)` as `Δt_j → 0`, "the striking formula
`(dB_t)² = dt`" (4.1.13). The setting is the book's, after its reductions: `∂ₓₓg` is bounded,
`X` has continuous paths, `v` is bounded, and `v` is constant on each cell of the partitions,
which contain the jump times of the elementary `v`.

* `B` is a real Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`).
* The partitions `0 = τ_{N,0} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` have mesh tending to `0`.
* `g` is `C²` on `[0, ∞) × ℝ`, and its second derivative in `x`, taken along the line
  `x ↦ g(s, x)`, is bounded on the half-plane.
* `X` is jointly measurable and adapted, with almost every path continuous.
* `v` is jointly measurable, adapted, bounded, and constant on each cell of each partition.

* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **`∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` in `L²(P)`** (Øksendal, (4.1.13), in the proof of
Theorem 4.1.2), with the book's `a(s) = ∂ₓₓg(s, X_s) v_s²`: for a real Brownian motion `B` for
`ℱ`, partitions `0 = τ_{N,0} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` whose mesh tends to `0`, `g` of
class `C²` on `[0, ∞) × ℝ` with `∂ₓₓg` bounded, `X` jointly measurable and adapted with almost
every path continuous, and `v` jointly measurable, adapted, bounded and constant on each cell
`[τ_{N,j}, τ_{N,j+1})`,
`∑_j ∂ₓₓg(τ_{N,j}, X_{τ_{N,j}}) v_{τ_{N,j}}² (ΔB_j)² → ∫_0^t ∂ₓₓg(s, X_s) v_s² ds`. -/
theorem tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {C : ℝ}
    (hgC : ∀ s x, 0 ≤ s → |deriv (deriv (g s)) x| ≤ C)
    {X v : ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω)
    (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) {M : ℝ}
    (hvM : ∀ s ω, |v s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j)) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (X (τ N j) ω) * v (τ N j) ω ^ 2 *
          (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∫ s, deriv (deriv (g s)) (X s ω) * v s ω ^ 2 ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Stochastic
