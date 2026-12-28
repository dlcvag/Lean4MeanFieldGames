/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: `L^{p*}` differentiability a.e. for `W^{1,p}` (Evans–Gariepy, Theorem 6.2)
-/

open MeasureTheory Metric Filter Topology TopologicalSpace
open scoped ENNReal InnerProductSpace
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- **Theorem 6.2** (Evans–Gariepy, Section 6.1.2, p. 260), in dimension `n + 1`, on an open set:
for `u ∈ W^{1,p}(Ω)`, `1 ≤ p < n + 1`, for almost every `x ∈ Ω`,
`(⨍_{B(x,r)} |u - u(x) - ⟪∇u(x), · - x⟫|^{p*})^{1/p*} = o(r)` as `r → 0⁺`,
`p* = (n + 1) p / (n + 1 - p)`. -/
theorem ae_tendsto_lpstar_w1p {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens (Ambient (n + 1))}
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
      Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
        (⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - TauCeti.W1p.value u x -
          ⟪TauCeti.W1p.gradient u x, y - x⟫_ℝ‖ₑ ^ (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
          (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p))) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **Theorem 6.2** for `f` locally in `W^{1,p}` with weak gradient `g`: every point has an open
neighbourhood `U` and an element `w` of `W^{1,p}(U)` whose value is `f` and whose gradient is `g`
almost everywhere on `U`. Then for almost every `x`,
`(⨍_{B(x,r)} |f(y) - f(x) - ⟪g(x), y - x⟫|^{p*} dy)^{1/p*} = o(r)` as `r → 0⁺`. -/
theorem ae_tendsto_lpstar_of_locally_w1p {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < (n : ℝ) + 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : Ambient (n + 1) → ℝ}
    {g : Ambient (n + 1) → Ambient (n + 1)}
    (hloc : ∀ x, ∃ U : Opens (Ambient (n + 1)), x ∈ U ∧ ∃ w : W1p volume U (ENNReal.ofReal p),
      ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict (U : Set (Ambient (n + 1)))] f ∧
        ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict (U : Set (Ambient (n + 1)))] g) :
    ∀ᵐ x, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r, ‖f y - f x - ⟪g x, y - x⟫_ℝ‖ₑ ^
        (((n : ℝ) + 1) * p / ((n : ℝ) + 1 - p)) ∂volume) ^
        (((n : ℝ) + 1 - p) / (((n : ℝ) + 1) * p))) (𝓝[>] 0) (𝓝 0) := by
  sorry

end AnalysisBase.Sobolev
