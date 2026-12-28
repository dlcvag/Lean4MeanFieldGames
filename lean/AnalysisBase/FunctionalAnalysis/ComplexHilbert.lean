/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Complex Hilbert spaces: projection onto a convex set, and Lax-Milgram

Following Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Section 11.4:

* `exists_unique_norm_sub_eq_iInf_complex`: Proposition 11.26 (p. 364), the projection onto a
  nonempty closed convex set of a complex Hilbert space, characterized through the real part
  of the inner product.
* `bijective_of_norm_inner_ge`: Proposition 11.29 (p. 365), the Lax-Milgram statement for an
  operator `T` with `|(Tu, u)| ≥ α |u|²`.

Mathlib's inner product is conjugate linear in the first variable, Brezis's is linear in the
first; the statements below only involve `Re ⟪·, ·⟫` and `‖⟪T u, u⟫‖`, which do not depend on
that convention.
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- Brezis, Proposition 11.26 (p. 364): let `K` be a nonempty closed convex subset of a complex
Hilbert space `H`. For every `f ∈ H` there is a unique `u ∈ K` with
`‖f - u‖ = min_{v ∈ K} ‖f - v‖ = dist(f, K)`, and an element `u` is such a minimizer if and
only if `u ∈ K` and `Re ⟪f - u, v - u⟫ ≤ 0` for all `v ∈ K`.

The minimum is written `‖f - u‖ = ⨅ v : K, ‖f - v‖` (the infimum is attained). Convexity is real
convexity, as in the book. Rests on Mathlib's `exists_norm_eq_iInf_of_complete_convex` and
`norm_eq_iInf_iff_real_inner_le_zero`, applied to the underlying real Hilbert space
`InnerProductSpace.rclikeToReal`; uniqueness is proved here. -/
theorem exists_unique_norm_sub_eq_iInf_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK : IsClosed K) (hconv : Convex ℝ K) (f : H) :
    (∃! u : H, u ∈ K ∧ ‖f - u‖ = ⨅ v : K, ‖f - v‖) ∧
      ∀ u : H, (u ∈ K ∧ ‖f - u‖ = ⨅ v : K, ‖f - v‖) ↔
        (u ∈ K ∧ ∀ v ∈ K, (⟪f - u, v - u⟫_ℂ).re ≤ 0) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have key : ∀ u ∈ K, (‖f - u‖ = ⨅ v : K, ‖f - v‖) ↔ ∀ v ∈ K, (⟪f - u, v - u⟫_ℂ).re ≤ 0 :=
    fun u hu => norm_eq_iInf_iff_real_inner_le_zero hconv hu
  have char : ∀ u : H, (u ∈ K ∧ ‖f - u‖ = ⨅ v : K, ‖f - v‖) ↔
      (u ∈ K ∧ ∀ v ∈ K, (⟪f - u, v - u⟫_ℂ).re ≤ 0) :=
    fun u => and_congr_right fun hu => key u hu
  refine ⟨?_, char⟩
  obtain ⟨u, huK, hu⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv f
  refine ⟨u, ⟨huK, hu⟩, ?_⟩
  rintro w ⟨hwK, hw⟩
  have h1 := ((char u).1 ⟨huK, hu⟩).2 w hwK
  have h2 := ((char w).1 ⟨hwK, hw⟩).2 u huK
  have h3 : ‖w - u‖ ^ 2 ≤ 0 := by
    have : (⟪f - u, w - u⟫_ℂ).re - (⟪f - w, w - u⟫_ℂ).re = ‖w - u‖ ^ 2 := by
      rw [← Complex.sub_re, ← inner_sub_left]
      have : f - u - (f - w) = w - u := by abel
      rw [this, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      exact Complex.ofReal_re _
    have h2' : (⟪f - w, w - u⟫_ℂ).re ≥ 0 := by
      have : u - w = -(w - u) := by abel
      rw [this, inner_neg_right, Complex.neg_re] at h2
      linarith
    linarith
  have : w - u = 0 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
    exact norm_eq_zero.1 this
  exact sub_eq_zero.1 this

/-- Brezis, Proposition 11.29 (p. 365), Lax-Milgram: let `H` be a complex Hilbert space and
`T ∈ L(H)` such that `|(Tu, u)| ≥ α |u|²` for all `u`, for some `α > 0`. Then `T` is bijective.
Rests on Mathlib's `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` and
`ContinuousLinearMap.isUnit_iff_bijective`. -/
theorem bijective_of_norm_inner_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {α : ℝ} (hα : 0 < α) (h : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖⟪T u, u⟫_ℂ‖) :
    Function.Bijective T := by
  rw [← ContinuousLinearMap.isUnit_iff_bijective]
  exact ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
    (c := ⟨α, hα.le⟩) (by exact_mod_cast hα) fun x => by
      have := h x
      rw [mul_comm] at this
      exact this

end AnalysisBase.FunctionalAnalysis
