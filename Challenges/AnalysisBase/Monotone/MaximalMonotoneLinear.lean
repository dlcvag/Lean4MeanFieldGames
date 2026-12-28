/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Linear

/-!
# Challenge: maximal monotone linear operators, resolvent and Yosida approximation

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Proposition 7.1 (printed p. 181) and Proposition 7.2 (printed pp. 182–183).
-/

open Filter Set Topology
open scoped RealInnerProductSpace NNReal

namespace AnalysisBase.Monotone

/-- **Brezis Proposition 7.1 (p. 181).** Let `A : H →ₗ.[ℝ] H` be a maximal monotone unbounded
linear operator on a real Hilbert space `H`. Then:
* `(a)` `D(A)` is dense in `H`;
* `(b)` `A` is a closed operator (`A.graph` is closed in `H × H`);
* `(c)` for every `λ > 0`, `I + λ A` is bijective from `D(A)` onto `H`, its two-sided inverse is
  the continuous linear operator `monotoneResolvent A λ : H →L[ℝ] H`, and
  `‖monotoneResolvent A λ‖ ≤ 1`. -/
theorem IsMaximalMonotoneLinear.dense_isClosed_and_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    Dense (A.domain : Set H) ∧
      A.IsClosed ∧
      ∀ ⦃lam : ℝ⦄, 0 < lam →
        Function.Bijective (fun u : A.domain => (u : H) + lam • A u) ∧
          (∀ u : A.domain, monotoneResolvent A lam ((u : H) + lam • A u) = (u : H)) ∧
          (∀ f : H, ∃ u : A.domain,
            monotoneResolvent A lam f = (u : H) ∧ (u : H) + lam • A u = f) ∧
          ‖monotoneResolvent A lam‖ ≤ 1 := by
  sorry

/-- **Brezis Proposition 7.2 (pp. 182–183).** Let `A : H →ₗ.[ℝ] H` be a maximal monotone unbounded
linear operator on a real Hilbert space `H`, with resolvent `J_λ = monotoneResolvent A λ` and
Yosida approximation `A_λ = yosidaApprox A λ`. Then:
* `(a₁)` for all `v ∈ H` and `λ > 0`, `J_λ v ∈ D(A)` and `A_λ v = A (J_λ v)`;
* `(a₂)` for all `v ∈ D(A)` and `λ > 0`, `A_λ v = J_λ (A v)`;
* `(b)` for all `v ∈ D(A)` and `λ > 0`, `‖A_λ v‖ ≤ ‖A v‖`;
* `(c)` for all `v ∈ H`, `J_λ v → v` as `λ → 0⁺` (`𝓝[>] 0`);
* `(d)` for all `v ∈ D(A)`, `A_λ v → A v` as `λ → 0⁺` (`𝓝[>] 0`);
* `(e)` for all `v ∈ H` and `λ > 0`, `0 ≤ ⟪A_λ v, v⟫`;
* `(f)` for all `v ∈ H` and `λ > 0`, `‖A_λ v‖ ≤ (1 / λ) * ‖v‖`.

Because `J_λ` and `A_λ` are defined in Brezis only for `λ > 0` (printed p. 182), the limits in
`(c)` and `(d)` are right-hand limits along `𝓝[>] (0 : ℝ)`. -/
theorem IsMaximalMonotoneLinear.yosidaApprox_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotoneLinear A) :
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ∃ hv : monotoneResolvent A lam v ∈ A.domain,
        yosidaApprox A lam v = A ⟨monotoneResolvent A lam v, hv⟩) ∧
    (∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      yosidaApprox A lam (v : H) = monotoneResolvent A lam (A v)) ∧
    (∀ (v : A.domain) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam (v : H)‖ ≤ ‖A v‖) ∧
    (∀ v : H,
      Tendsto (fun lam : ℝ => monotoneResolvent A lam v) (𝓝[>] 0) (𝓝 v)) ∧
    (∀ v : A.domain,
      Tendsto (fun lam : ℝ => yosidaApprox A lam (v : H)) (𝓝[>] 0) (𝓝 (A v))) ∧
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      0 ≤ ⟪yosidaApprox A lam v, v⟫) ∧
    (∀ (v : H) ⦃lam : ℝ⦄, 0 < lam →
      ‖yosidaApprox A lam v‖ ≤ (1 / lam) * ‖v‖) := by
  sorry

end AnalysisBase.Monotone
