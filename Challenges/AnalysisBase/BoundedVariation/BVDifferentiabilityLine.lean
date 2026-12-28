/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: Theorem 6.1 of Evans–Gariepy at the endpoint `n = 1`, `1* = ∞`

Evans–Gariepy, revised edition, Section 6.1.1, Theorem 6.1 (printed p. 258), in dimension one. The
exponent `1* = n / (n - 1)` of the printed statement has no finite value there. It is read as `∞`,
and the `L^{1*}` average over `B(x, r)` as the essential supremum over `B(x, r)`. The book does not
discuss this case. For `n ≥ 2` the theorem is `bv_ae_lpstar_differentiable`, in the challenge
`Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean`.

The hypotheses are those of that challenge with `d = 1`. `f ∈ BV_loc(ℝ)` is `MemBV V f` for every
open `V` with compact closure. The derivative `[Df]` is the vector measure `σ μ`, with `μ` finite on
compact sets, `|σ| = 1` `μ`-a.e. and `∫ f div φ = -∫ φ · σ dμ` for `φ ∈ C¹_c`. `N` is a
Lebesgue-null Borel set carrying the singular part, and `g` is the locally integrable density of the
absolutely continuous part, so that `[Df] = ℒ¹ g + σ (μ restricted to N)`. Such data exist for every
`f ∈ BV_loc(ℝ)` (`bvLoc_structure` and `bvLoc_lebesgue_decomposition` with `U = ℝ`), and the
conclusion does not depend on the choice.

`E 1` is the line as a one-dimensional Euclidean space, so `inner ℝ (g x) (y - x)` is the product
`g(x) (y - x)`. The essential supremum is Mathlib's `eLpNorm` with exponent `∞`, taken in `[0, ∞]`,
so its finiteness for small `r` is part of the claim. Point values `f x` are those of the given
function, and the conclusion holds for almost every `x`.
-/

set_option autoImplicit false

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

/-- **Theorem 6.1** (Evans–Gariepy, Section 6.1.1, p. 258) at the endpoint `n = 1`, `1* = ∞`. For
`f ∈ BV_loc(ℝ)` with derivative measure `σ μ = ℒ¹ g + σ (μ restricted to N)` (see the module
docstring of the challenge), for almost every `x`,
`ess sup_{y ∈ B(x,r)} |f(y) - f(x) - g(x) · (y - x)| = o(r)` as `r → 0⁺`. -/
theorem bv_ae_linfty_differentiable_dim_one {f : E 1 → ℝ}
    (hf : ∀ V : Set (E 1), IsOpen V → IsCompact (closure V) → MemBV V f)
    {μ : Measure (E 1)} {σ g : E 1 → E 1} {N : Set (E 1)}
    (hμK : ∀ K : Set (E 1), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E 1 → E 1, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E 1), IsCompact K → ∀ A : Set (E 1), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) :
    ∀ᵐ x : E 1, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤ (volume.restrict (ball x r)))
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end AnalysisBase.BoundedVariation
