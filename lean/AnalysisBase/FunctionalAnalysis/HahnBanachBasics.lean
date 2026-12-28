/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Basic consequences of the Hahn-Banach theorem

Real normed spaces, following Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011):

* `exists_dual_norm_eq_and_apply_eq_norm_sq`: Corollary 1.3 (p. 3).
* `isGreatest_abs_apply_closedUnitBall_dual`: Corollary 1.4 (p. 4).
* `isClosed_hyperplane_iff_continuous`: Proposition 1.5 (p. 5).

Corollaries 1.3 and 1.4 rest on Mathlib's `exists_dual_vector''`, and Proposition 1.5 on
`LinearMap.continuous_iff_isClosed_ker`.
-/

namespace AnalysisBase.FunctionalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Brezis, Corollary 1.3 (p. 3): for every `x` in a real normed space `E` there is
`f ∈ E*` with `‖f‖ = ‖x‖` and `⟨f, x⟩ = ‖x‖²`. Follows from Mathlib's
`exists_dual_vector''` by scaling with `‖x‖`. -/
theorem exists_dual_norm_eq_and_apply_eq_norm_sq (x : E) :
    ∃ f : StrongDual ℝ E, ‖f‖ = ‖x‖ ∧ f x = ‖x‖ ^ 2 := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
  refine ⟨‖x‖ • g, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · calc ‖‖x‖ • g‖ = ‖x‖ * ‖g‖ := by rw [norm_smul, norm_norm]
        _ ≤ ‖x‖ * 1 := by gcongr
        _ = ‖x‖ := mul_one _
    · have h := (‖x‖ • g).le_opNorm x
      have h2 : (‖x‖ • g) x = ‖x‖ ^ 2 := by simp [hgx, sq]
      rw [h2, Real.norm_of_nonneg (by positivity)] at h
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
        by_contra hlt
        push Not at hlt
        nlinarith
  · simp [hgx, sq]

/-- Brezis, Corollary 1.4 (p. 4): for every `x` in a real normed space `E`, the number `‖x‖`
is the greatest value of `|⟨f, x⟩|` over `f ∈ E*` with `‖f‖ ≤ 1`: the supremum equals `‖x‖`
and is attained. Stated as `IsGreatest` to avoid the junk value of `⨆` over an unbounded
family in `ℝ`. Rests on Mathlib's `exists_dual_vector''`. -/
theorem isGreatest_abs_apply_closedUnitBall_dual (x : E) :
    IsGreatest ((fun f : StrongDual ℝ E => |f x|) '' {f | ‖f‖ ≤ 1}) ‖x‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℝ x
    exact ⟨g, hg1, by
      show |g x| = ‖x‖
      rw [hgx]; simp⟩
  · rintro _ ⟨f, hf, rfl⟩
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr; exact hf
      _ = ‖x‖ := one_mul _

/-- Brezis, Proposition 1.5 (p. 5): the hyperplane `[f = α]` of a linear functional `f` on a
real normed space is closed if and only if `f` is continuous. The book assumes `f` is not
identically zero; this is not needed. Rests on Mathlib's
`LinearMap.continuous_iff_isClosed_ker`. -/
theorem isClosed_hyperplane_iff_continuous (f : E →ₗ[ℝ] ℝ) (α : ℝ) :
    IsClosed {x : E | f x = α} ↔ Continuous f := by
  constructor
  · intro h
    by_cases hf : f = 0
    · subst hf; exact continuous_const
    · obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
        by_contra hcon
        exact hf (LinearMap.ext fun y => by_contra fun h' => hcon ⟨y, h'⟩)
      set x₀ : E := (α / f y) • y with hx₀
      have hx₀f : f x₀ = α := by
        rw [hx₀, map_smul, smul_eq_mul]; field_simp
      rw [LinearMap.continuous_iff_isClosed_ker]
      have : (LinearMap.ker f : Set E) = (fun x => x + x₀) ⁻¹' {x : E | f x = α} := by
        ext x; simp [hx₀f]
      rw [this]
      exact h.preimage (continuous_id.add continuous_const)
  · intro h
    exact isClosed_eq h continuous_const

end AnalysisBase.FunctionalAnalysis
