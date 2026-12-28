/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Algebra of orthogonal projections

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.3 (pp. 209-212):
for closed subspaces `M`, `N`, `L` of a Hilbert space `E` over `ℝ` or `ℂ` (`RCLike 𝕜`), with
`P_M = M.starProjection` the orthogonal projection onto `M`:

* `starProjection_mul_starProjection_eq_zero_iff`: `P_M P_N = 0 ↔ M ⟂ N` (Theorem 6.3.3).
* `isStarProjection_add_iff`, `add_starProjection_eq_sup`: `P_M + P_N` is an orthogonal projection
  iff `P_M P_N = 0`, and then it is the projection onto `M ⊔ N` (Theorem 6.3.4).
* `isStarProjection_mul_iff`, `mul_starProjection_eq_inf`: `P_M P_N` is an orthogonal projection
  iff `P_M` and `P_N` commute, and then it is the projection onto `M ⊓ N` (Theorem 6.3.5).
* `le_tfae`: the equivalent forms of `L ≤ M` (Theorem 6.3.6).
* `isStarProjection_sub_iff`, `sub_starProjection_eq_inf_orthogonal`: `P_M - P_L` is an orthogonal
  projection iff `L ≤ M`, and then it is the projection onto `M ⊓ Lᗮ` (Theorem 6.3.8).

Friedman's "projection" is a bounded idempotent self-adjoint operator (Theorems 6.3.1, 6.3.2: these
are exactly the orthogonal projections onto closed subspaces), which is Mathlib's
`IsStarProjection`. "`M` is a closed subspace of the Hilbert space `E`" is the instance
`M.HasOrthogonalProjection` (Mathlib's name for a subspace with a complete underlying space, which
for a complete `E` is the same as closed). Where the book says the projection `P_M + P_N` is
`P_{M ⊕ N}`, the statement here is that there is a subspace instance for `M ⊔ N` (the book's
`M ⊕ N`) for which the two operators are equal.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

namespace AnalysisBase.FunctionalAnalysis

section OrthogonalProjections

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- A star projection with range `K` is the orthogonal projection onto `K`. -/
private theorem exists_starProjection_eq_of_range_eq {p : E →L[𝕜] E} (hp : IsStarProjection p)
    (K : Submodule 𝕜 E) (hK : p.range = K) :
    ∃ _ : K.HasOrthogonalProjection, p = K.starProjection := by
  obtain ⟨hI, hp'⟩ := isStarProjection_iff_eq_starProjection_range.1 hp
  subst hK
  exact ⟨hI, hp'⟩

variable (M N L : Submodule 𝕜 E) [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
  [L.HasOrthogonalProjection]

/-- Friedman, Theorem 6.3.3 (p. 210): two orthogonal projections `P_M`, `P_N` satisfy
`P_M P_N = 0` if and only if `M ⟂ N`. -/
theorem starProjection_mul_starProjection_eq_zero_iff :
    M.starProjection * N.starProjection = 0 ↔ M ⟂ N :=
  Submodule.starProjection_comp_starProjection_eq_zero_iff

/-- Friedman, Theorem 6.3.4 (p. 210), first part: `P_M + P_N` is an orthogonal projection if and
only if `P_M P_N = 0`. -/
theorem isStarProjection_add_iff :
    IsStarProjection (M.starProjection + N.starProjection) ↔
      M.starProjection * N.starProjection = 0 := by
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hN : IsStarProjection N.starProjection := isStarProjection_starProjection
  refine ⟨fun h => ?_, fun h => hM.add hN h⟩
  have : HasUniqueDiv (E →L[𝕜] E) := .of_isTorsionFree 𝕜 _
  have h1 := (hM.isIdempotentElem.add_iff hN.isIdempotentElem).1 h.isIdempotentElem
  exact IsIdempotentElem.mul_eq_zero_of_anticommute hM.isIdempotentElem h1

/-- Friedman, Theorem 6.3.4 (p. 210), second part: if `P_M P_N = 0`, then `P_M + P_N` is the
orthogonal projection onto `M ⊔ N` (the book's `M ⊕ N`). -/
theorem add_starProjection_eq_sup (h : M.starProjection * N.starProjection = 0) :
    ∃ _ : (M ⊔ N).HasOrthogonalProjection,
      M.starProjection + N.starProjection = (M ⊔ N).starProjection := by
  have hMN : M ⟂ N := (starProjection_mul_starProjection_eq_zero_iff M N).1 h
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hN : IsStarProjection N.starProjection := isStarProjection_starProjection
  refine exists_starProjection_eq_of_range_eq (hM.add hN h) _ ?_
  ext z
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_sup,
    add_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, Submodule.starProjection_apply_mem M y, _, Submodule.starProjection_apply_mem N y,
      rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + y, ?_⟩
    have h1 : N.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff N).2 (Submodule.isOrtho_iff_le.1 hMN hx)
    have h2 : M.starProjection y = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff M).2
        (Submodule.isOrtho_iff_le.1 hMN.symm hy)
    simp [h1, h2, Submodule.starProjection_eq_self_iff.2 hx,
      Submodule.starProjection_eq_self_iff.2 hy]

/-- Friedman, Theorem 6.3.5 (p. 211), first part: `P_M P_N` is an orthogonal projection if and
only if `P_M` and `P_N` commute. -/
theorem isStarProjection_mul_iff :
    IsStarProjection (M.starProjection * N.starProjection) ↔
      Commute M.starProjection N.starProjection := by
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hN : IsStarProjection N.starProjection := isStarProjection_starProjection
  exact ⟨fun h => (IsSelfAdjoint.commute_iff hM.isSelfAdjoint hN.isSelfAdjoint).2
    h.isSelfAdjoint, fun h => hM.mul hN h⟩

/-- Friedman, Theorem 6.3.5 (p. 211), second part: if `P_M` and `P_N` commute, then `P_M P_N` is
the orthogonal projection onto `M ⊓ N` (the book's `M ∩ N`). -/
theorem mul_starProjection_eq_inf (h : Commute M.starProjection N.starProjection) :
    ∃ _ : (M ⊓ N).HasOrthogonalProjection,
      M.starProjection * N.starProjection = (M ⊓ N).starProjection := by
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hN : IsStarProjection N.starProjection := isStarProjection_starProjection
  refine exists_starProjection_eq_of_range_eq (hM.mul hN h) _ ?_
  ext z
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_inf]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Submodule.starProjection_apply_mem M _, ?_⟩
    show M.starProjection (N.starProjection y) ∈ N
    have : M.starProjection (N.starProjection y) = N.starProjection (M.starProjection y) :=
      congrArg (fun T : E →L[𝕜] E => T y) h.eq
    rw [this]
    exact Submodule.starProjection_apply_mem N _
  · rintro ⟨hzM, hzN⟩
    exact ⟨z, by
      show M.starProjection (N.starProjection z) = z
      rw [Submodule.starProjection_eq_self_iff.2 hzN,
      Submodule.starProjection_eq_self_iff.2 hzM]⟩

/-- Friedman, Theorem 6.3.6 (p. 211): for orthogonal projections `P_L`, `P_M` ("`P_L` is a part of
`P_M`" means `L ≤ M`), the following are equivalent: `L ≤ M`; `P_M P_L = P_L` (i);
`P_L P_M = P_L` (ii); `‖P_L x‖ ≤ ‖P_M x‖` for all `x` (iii). -/
theorem le_tfae :
    List.TFAE [L ≤ M, M.starProjection * L.starProjection = L.starProjection,
      L.starProjection * M.starProjection = L.starProjection,
      ∀ x : E, ‖L.starProjection x‖ ≤ ‖M.starProjection x‖] := by
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hL : IsStarProjection L.starProjection := isStarProjection_starProjection
  tfae_have 1 → 2 := fun h => ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.2 (h (Submodule.starProjection_apply_mem L x))
  tfae_have 2 → 3 := fun h => by
    have := congrArg star h
    simpa [star_mul, hM.isSelfAdjoint.star_eq, hL.isSelfAdjoint.star_eq] using this
  tfae_have 3 → 2 := fun h => by
    have := congrArg star h
    simpa [star_mul, hM.isSelfAdjoint.star_eq, hL.isSelfAdjoint.star_eq] using this
  tfae_have 3 → 4 := fun h x => by
    have : L.starProjection x = L.starProjection (M.starProjection x) :=
      (congrArg (fun T : E →L[𝕜] E => T x) h).symm
    rw [this]
    exact Submodule.norm_starProjection_apply_le _ _
  tfae_have 4 → 1 := fun h x hx => by
    refine (Submodule.mem_iff_norm_starProjection M x).2 (le_antisymm
      (Submodule.norm_starProjection_apply_le _ _) ?_)
    have := h x
    rwa [Submodule.norm_starProjection_apply _ hx] at this
  tfae_finish

/-- Friedman, Theorem 6.3.8 (p. 212), first part: `P_M - P_L` is an orthogonal projection if and
only if `L ≤ M` (`P_L` is a part of `P_M`). -/
theorem isStarProjection_sub_iff :
    IsStarProjection (M.starProjection - L.starProjection) ↔ L ≤ M := by
  have hM : IsStarProjection M.starProjection := isStarProjection_starProjection
  have hL : IsStarProjection L.starProjection := isStarProjection_starProjection
  have : HasUniqueDiv (E →L[𝕜] E) := .of_isTorsionFree 𝕜 _
  rw [IsStarProjection.sub_iff_mul_eq_right hL hM]
  exact (le_tfae M L).out 2 1

/-- Friedman, Theorem 6.3.8 (p. 212), second part: if `L ≤ M`, then `P_M - P_L` is the orthogonal
projection onto `M ⊓ Lᗮ` (the book's `M ⊖ L`). -/
theorem sub_starProjection_eq_inf_orthogonal (h : L ≤ M) :
    ∃ _ : (M ⊓ Lᗮ).HasOrthogonalProjection,
      M.starProjection - L.starProjection = (M ⊓ Lᗮ).starProjection := by
  have hsub : IsStarProjection (M.starProjection - L.starProjection) :=
    (isStarProjection_sub_iff M L).2 h
  have h3 : L.starProjection * M.starProjection = L.starProjection :=
    ((le_tfae M L).out 1 3).1 h
  refine exists_starProjection_eq_of_range_eq hsub _ ?_
  ext z
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_inf,
    sub_apply]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem M y)
      (h (Submodule.starProjection_apply_mem L y)), ?_⟩
    have e : L.starProjection (M.starProjection y) = L.starProjection y :=
      congrArg (fun T : E →L[𝕜] E => T y) h3
    refine (Submodule.starProjection_apply_eq_zero_iff L).1 ?_
    show L.starProjection (M.starProjection y - L.starProjection y) = 0
    rw [map_sub, e, Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem L y), sub_self]
  · rintro ⟨hzM, hzL⟩
    refine ⟨z, ?_⟩
    show M.starProjection z - L.starProjection z = z
    rw [Submodule.starProjection_eq_self_iff.2 hzM,
      (Submodule.starProjection_apply_eq_zero_iff L).2 hzL, sub_zero]

end OrthogonalProjections

end AnalysisBase.FunctionalAnalysis
