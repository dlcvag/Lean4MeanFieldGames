/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.Regularized
import Papers.GomesUcer2026.Spec.Definitions

/-!
# The momentum dictionary: supremum norm against the Euclidean norm

The challenge states momenta in `Fin d → ℝ` (supremum norm, `dotProduct`, `dotFunctional`),
the proofs in `EuclideanSpace ℝ (Fin d)` (Euclidean norm, `inner`, `HasGradientAt`). The
linear structure is the same (`WithLp.toLp 2` and `ofLp`); only the norm differs, with
`‖ofLp p‖ ≤ ‖p‖ ≤ √d ‖ofLp p‖`. This is the piece D2 of `docs/proposals/GU-BRIDGE.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- The challenge's dot product is the Euclidean inner product. -/
theorem dotProduct_eq_inner (q w : Fin d → ℝ) :
    dotProduct q w = inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 w) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The challenge's `dotFunctional q` is `w ↦ q ⬝ w`. -/
theorem dotFunctional_apply (q w : Fin d → ℝ) : dotFunctional q w = dotProduct q w := by
  simp [dotFunctional, dotProduct]

/-- The supremum norm is at most the Euclidean norm. -/
theorem norm_ofLp_le (p : E d) : ‖WithLp.ofLp p‖ ≤ ‖p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa using PiLp.norm_apply_le p i

/-- The Euclidean norm is at most `√d` times the supremum norm. -/
theorem norm_le_sqrt_mul (p : E d) : ‖p‖ ≤ Real.sqrt d * ‖WithLp.ofLp p‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖p i‖ ^ 2 ≤ d * ‖WithLp.ofLp p‖ ^ 2 := by
    calc ∑ i, ‖p i‖ ^ 2 ≤ ∑ _i : Fin d, ‖WithLp.ofLp p‖ ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp p) i) 2
      _ = d * ‖WithLp.ofLp p‖ ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖p i‖ ^ 2) ≤ Real.sqrt (d * ‖WithLp.ofLp p‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt d * ‖WithLp.ofLp p‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]

/-- Powers: `‖p‖₂^a ≤ (√d)^a ‖p‖_∞^a` for `a ≥ 0`. -/
theorem norm_rpow_le (p : E d) {a : ℝ} (ha : 0 ≤ a) :
    ‖p‖ ^ a ≤ Real.sqrt d ^ a * ‖WithLp.ofLp p‖ ^ a := by
  rw [← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_sqrt_mul p) ha

/-- The Euclidean norm to a power is at most the supremum norm to that power, `a ≥ 0`. -/
theorem norm_ofLp_rpow_le (p : E d) {a : ℝ} (ha : 0 ≤ a) :
    ‖WithLp.ofLp p‖ ^ a ≤ ‖p‖ ^ a :=
  Real.rpow_le_rpow (norm_nonneg _) (norm_ofLp_le p) ha

/-- A function differentiable with derivative `dotFunctional q` has the Euclidean gradient
`toLp q`: the challenge's `hasFDerivAt_H_p` is the proofs' `gradient_H`. -/
theorem hasGradientAt_of_hasFDerivAt_dotFunctional {f : (Fin d → ℝ) → ℝ} {q p : Fin d → ℝ}
    (h : HasFDerivAt f (dotFunctional q) p) :
    HasGradientAt (fun x : E d => f (WithLp.ofLp x)) (WithLp.toLp 2 q) (WithLp.toLp 2 p) := by
  have h2 := h.comp (WithLp.toLp 2 p)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : InnerProductSpace.toDual ℝ (E d) (WithLp.toLp 2 q) =
      (dotFunctional q).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) : E d ≃L[ℝ] (Fin d → ℝ)) :
          E d →L[ℝ] (Fin d → ℝ)) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, dotFunctional_apply, dotProduct_eq_inner]
    rfl
  rw [hd]
  exact h2

end

end Papers.GomesUcer2026
