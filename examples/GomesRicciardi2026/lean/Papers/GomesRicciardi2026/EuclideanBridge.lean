/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.Spec.Definitions

/-!
# The bridge between the challenge's coordinate space and `EuclideanSpace`

Record: `docs/proposals/GR-P1.md`. The challenge states everything on `Fin N → ℝ` with
the Euclidean norm `vnorm`; the convex-analysis library (`AnalysisBase.Convex`) works on inner
product spaces, here `EuclideanSpace ℝ (Fin N)`. This file is the dictionary: `toE`,
`vnorm_eq_norm`, the inner product, and strict convexity transported along the linear
equivalence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-- The point of `EuclideanSpace` with the given coordinates. -/
def toE (p : Point N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 p

@[simp] theorem toE_apply (p : Point N) (i : Fin N) : toE p i = p i := rfl

/-- The linear equivalence `Fin N → ℝ ≃ EuclideanSpace ℝ (Fin N)`. -/
def toEquiv (N : ℕ) : Point N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm

@[simp] theorem toEquiv_apply (p : Point N) : toEquiv N p = toE p := rfl

theorem toE_injective : Function.Injective (toE : Point N → EuclideanSpace ℝ (Fin N)) :=
  (toEquiv N).injective

theorem toE_surjective : Function.Surjective (toE : Point N → EuclideanSpace ℝ (Fin N)) :=
  (toEquiv N).surjective

/-- `|p|` is the norm in `EuclideanSpace`. -/
theorem vnorm_eq_norm (p : Point N) : vnorm p = ‖toE p‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm dotProduct
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toE_apply, Real.norm_eq_abs, sq_abs, sq]

/-- The inner product is the dot product. -/
theorem inner_toE (p q : Point N) : inner ℝ (toE p) (toE q) = q ⬝ p := by
  simp [toE, PiLp.inner_apply, dotProduct, mul_comm]

/-- Strict convexity transported along a linear equivalence. -/
theorem strictConvexOn_comp_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) {φ : F → ℝ}
    (h : StrictConvexOn ℝ univ φ) : StrictConvexOn ℝ univ (fun x => φ (e x)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have := h.2 (mem_univ (e x)) (mem_univ (e y)) (e.injective.ne hxy) ha hb hab
  simpa [map_add, map_smul] using this

/-- `Hstar H x` is bounded by `⨆` over the real family, by definition; the family is bounded above
whenever `Hstar` is meant to be the supremum (see `Hstar_bddAbove` in `ConjugateFacts`). -/
theorem Hstar_def (H : Point N → Point N → ℝ) (x p : Point N) :
    Hstar H x p = ⨆ q : Point N, (q ⬝ p - H x q) := rfl

end GomesRicciardiChallenge
