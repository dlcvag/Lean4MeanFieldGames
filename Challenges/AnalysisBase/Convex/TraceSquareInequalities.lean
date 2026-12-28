/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: trace and square inequalities for positive semidefinite matrices
-/

open MeasureTheory
open scoped Matrix

namespace AnalysisBase.Convex

section Trace

/-- **Trace of a product against a positive semidefinite matrix.** For `K` positive semidefinite
and `R` symmetric, `(tr (K R))² ≤ d * tr ((K R)²)`. -/
theorem trace_mul_sq_ge_sq_trace_div_d {d : ℕ} {K R : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hR : R.IsSymm) :
    ((K * R).trace) ^ 2 ≤ (d : ℝ) * ((K * R) * (K * R)).trace := by
  sorry

/-- **Lower bound on the trace of a square.** If `K - κ • 1` is positive semidefinite with
`0 ≤ κ` and `R` is symmetric, then `κ² tr (R²) ≤ tr ((K R)²)`. -/
theorem trace_mul_sq_ge_kappa_sq {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {K R : Matrix (Fin d) (Fin d) ℝ}
    (hK : (K - κ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hR : R.IsSymm) :
    κ ^ 2 * (R * R).trace ≤ ((K * R) * (K * R)).trace := by
  sorry

/-- **McCann's pointwise trace bound.** If `1 ≤ d`, `K` is PSD, `R` is symmetric, `0 ≤ P` and
`(1 - 1/d) * P ≤ m * P'`, then `0 ≤ P * tr((KR)²) + (m * P' - P) * (tr(KR))²`. -/
theorem mccann_matrix_trace_nonneg {d : ℕ} (hd : 1 ≤ d) {K R : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hR : R.IsSymm) {m P P' : ℝ}
    (hP0 : 0 ≤ P) (hMcCann : (1 - 1 / (d : ℝ)) * P ≤ m * P') :
    0 ≤ P * ((K * R) * (K * R)).trace + (m * P' - P) * ((K * R).trace) ^ 2 := by
  sorry

end Trace

section Variance

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

/-- **Matrix variance.** For a probability weight `m` (nonnegative, with `∫ m = 1`) and a
symmetric-matrix-valued `R` with `m R` and `m R²` integrable, put `M = ∫ m R` and
`R2 = ∫ m R²` entrywise. Then `R2 - M² = ∫ m (R - M)²` and this matrix is positive
semidefinite. -/
theorem posSemidef_integral_sq_sub_sq {μ : Measure α} {m : α → ℝ} (hm_nonneg : ∀ x, 0 ≤ m x)
    (hm_mass : ∫ x, m x ∂μ = 1) {R : α → Matrix (Fin d) (Fin d) ℝ}
    (hR_symm : ∀ x, (R x).IsSymm)
    (hR_int : ∀ i j, Integrable (fun x ↦ m x * R x i j) μ)
    (hRR_int : ∀ i j, Integrable (fun x ↦ m x * (R x * R x) i j) μ) :
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j ↦ ∫ x, m x * R x i j ∂μ)
    let R2 : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of (fun i j ↦ ∫ x, m x * (R x * R x) i j ∂μ)
    let diff2 : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of (fun i j ↦ ∫ x, m x * ((R x - M) * (R x - M)) i j ∂μ)
    R2 - M * M = diff2 ∧ (R2 - M * M).PosSemidef := by
  sorry

end Variance

section Rpow

open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hessian bound for a regularized power of the norm.** For `h(w) = (‖w‖² + ε)^(β/2) / β` with
`ε ≥ 0`, `β > 0` and `‖p‖² + ε > 0`, every direction `ξ` satisfies
`((β - 1)/β) (Dh(p) ξ)² ≤ h(p) D²h(p)(ξ, ξ)`. -/
theorem rpow_norm_eps_hessian_bound {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) {p : E}
    (hp : 0 < ‖p‖ ^ 2 + ε) (ξ : E) :
    let h : E → ℝ := fun w ↦ (‖w‖ ^ 2 + ε) ^ (β / 2) / β
    ((β - 1) / β) * (fderiv ℝ h p ξ) ^ 2 ≤ h p * fderiv ℝ (fderiv ℝ h) p ξ ξ := by
  sorry

end Rpow

end AnalysisBase.Convex
