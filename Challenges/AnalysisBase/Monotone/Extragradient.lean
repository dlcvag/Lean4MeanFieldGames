/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the extragradient method in a Hilbert space

The dual extrapolation inequality, the regret and ergodic bounds, linear convergence of the
iterates and the failure of last-iterate convergence at the boundary step, for the extragradient
iteration `α (i + 1) = α i - γ • v (α i - γ • v (α i))` of a Lipschitz operator `v`.
-/

open Finset Filter
open scoped BigOperators InnerProductSpace

namespace AnalysisBase.Monotone.Extragradient

/-- **Dual extrapolation inequality (0-indexed)**: for sequences
`X, Xmid, Y, V, Vmid : ℕ → K` and a positive nonincreasing step-size sequence `γ : ℕ → ℝ`
with `Y 0 = (γ 0)⁻¹ • X 0`, `Xmid i = X i - γ i • V i`, `Y (i + 1) = Y i - Vmid i`, and
`X (i + 1) = γ (i + 1) • Y (i + 1)`, every `x : K` and `n : ℕ` satisfy
```
2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
  ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
    ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2).
``` -/
theorem dual_extrapolation
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (X Xmid Y V Vmid : ℕ → K) (γ : ℕ → ℝ)
    (hγ_pos : ∀ i, 0 < γ i)
    (hγ_antitone : ∀ i, γ (i + 1) ≤ γ i)
    (hY₀ : Y 0 = (γ 0)⁻¹ • X 0)
    (hXmid : ∀ i, Xmid i = X i - γ i • V i)
    (hY_succ : ∀ i, Y (i + 1) = Y i - Vmid i)
    (hX_succ : ∀ i, X (i + 1) = γ (i + 1) • Y (i + 1))
    (x : K) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, ⟪Vmid i, Xmid i - x⟫_ℝ ≤
      ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
        ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2) := by
  sorry

/-- **Regret bound for the extragradient method.** If `v` is `L`-Lipschitz, `0 < γ` and
`γ * L ≤ 1`, the iterates `α (i + 1) = α i - γ • v (α i - γ • v (α i))` satisfy, for every `x`,
`∑_{i < n} ⟪v (α_{i+1/2}), α_{i+1/2} - x⟫ ≤ ‖x - α 0‖ ^ 2 / (2 * γ)`, where
`α_{i+1/2} = α i - γ • v (α i)`. -/
theorem ergodic_sum_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : K → K} {L γ : ℝ} (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    {α : ℕ → K} (hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i))) (x : K) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        ⟪v (α i - γ • v (α i)), (α i - γ • v (α i)) - x⟫_ℝ ≤ ‖x - α 0‖ ^ 2 / (2 * γ) := by
  sorry

/-- **Ergodic rate for the extragradient method.** Let `v` be `L`-Lipschitz, `0 < γ`,
`γ * L ≤ 1`, and let `Φ : K → E` satisfy `c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫` with `c > 0`.
If `α*` solves the variational inequality `∀ x, 0 ≤ ⟪v α*, x - α*⟫`, then the iterates satisfy
`‖(1 / n) ∑_{i < n} Φ (α_{i+1/2}) - Φ α*‖ ^ 2 ≤ ‖α* - α 0‖ ^ 2 / (2 * γ * c * n)` for `n > 0`, and
`∑ ‖Φ (α_{i+1/2}) - Φ α*‖ ^ 2` converges. -/
theorem ergodic_rate
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : K → K} {Φ : K → E} {L c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
    (hmono : ∀ x y : K, c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {α : ℕ → K} (hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i)))
    {αStar : K} (hvi : ∀ x : K, 0 ≤ ⟪v αStar, x - αStar⟫_ℝ) :
    (∀ n : ℕ, 0 < n →
      ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ (α i - γ • v (α i))) - Φ αStar‖ ^ 2 ≤
        ‖αStar - α 0‖ ^ 2 / (2 * γ * c * n)) ∧
    Summable (fun i : ℕ ↦ ‖Φ (α i - γ • v (α i)) - Φ αStar‖ ^ 2) := by
  sorry

/-- **Linear convergence of the extragradient method.** If `v` is `L`-Lipschitz and
`c`-strongly monotone with `c > 0` and a zero `α*`, and `0 < γ < 1 / L` (as `γ * L < 1`), there
the explicit rate `r = √(1 - min (γ c) ((1 - γ² L²) / 2))`, which depends only on `γ`, `L`, `c`,
lies in `(0, 1)` and every iterate sequence satisfies `‖α n - α*‖ ≤ r ^ n * ‖α 0 - α*‖`,
and the midpoints decay as `‖α_{n+1/2} - α*‖ ^ 2 = o(1 / n)`. -/
theorem linear_convergence
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : K → K} {L c γ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hγ : 0 < γ) (hγL : γ * L < 1)
    (hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hmono : ∀ x y : K, c * ‖x - y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)
    {αStar : K} (hzero : v αStar = 0) :
    Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)) ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ α : ℕ → K,
      (∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i))) →
      (∀ n : ℕ, ‖α n - αStar‖ ≤
        (Real.sqrt (1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2))) ^ n * ‖α 0 - αStar‖) ∧
      (∀ C : ℝ, 0 < C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ‖(α n - γ • v (α n)) - αStar‖ ^ 2 ≤ C / (n : ℝ)) := by
  sorry

/-- **Sharpness at the boundary step `γ = 1 / L`.** For `v = id` on `ℝ`, which is `1`-Lipschitz
and `1`-strongly monotone with zero `0`, the extragradient iterates with `γ = 1` started at `1`
stay at `1`, although every midpoint is `0`: the last iterate does not converge. -/
theorem boundary_step_no_last_iterate :
    (∀ x y : ℝ, ‖(id x : ℝ) - id y‖ ≤ 1 * ‖x - y‖) ∧
    (∀ x y : ℝ, 1 * ‖x - y‖ ^ 2 ≤ ⟪(id x : ℝ) - id y, x - y⟫_ℝ) ∧
    ((id (0 : ℝ) : ℝ) = 0) ∧
    ∀ α : ℕ → ℝ, α 0 = 1 →
      (∀ i, α (i + 1) = α i - (1 : ℝ) • id (α i - (1 : ℝ) • id (α i))) →
      ∀ n : ℕ, α n = 1 ∧ α n - (1 : ℝ) • id (α n) = 0 := by
  sorry

end AnalysisBase.Monotone.Extragradient
