/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Trace and square inequalities for positive semidefinite matrices

Inequalities for real `d × d` matrices, used for second-derivative estimates of convex
functionals.

* `AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d`: for `K` positive semidefinite and `R`
  symmetric, `(tr (K R))² ≤ d tr ((K R)²)`.
* `AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq`: if `K - κ I` is positive semidefinite with
  `κ ≥ 0` and `R` is symmetric, then `κ² tr (R²) ≤ tr ((K R)²)`.
* `AnalysisBase.Convex.mccann_matrix_trace_nonneg`: McCann's pointwise bound
  `P tr ((K R)²) + (m P' - P) (tr (K R))² ≥ 0` when `(1 - 1/d) P ≤ m P'`.
* `AnalysisBase.Convex.posSemidef_integral_sq_sub_sq`: the matrix variance
  `∫ m R² - M² = ∫ m (R - M)² ⪰ 0` for a probability weight `m` on a measure space.
* `AnalysisBase.Convex.rpow_norm_eps_hessian_bound`: for `h(p) = (‖p‖² + ε)^(β/2) / β`,
  `((β - 1)/β) (Dh(p) ξ)² ≤ h(p) D²h(p)(ξ, ξ)`.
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
  have hK_herm : K.IsHermitian := hK.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hK_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hK_herm.eigenvalues
  have hev_nonneg : ∀ i, 0 ≤ ev i := fun i ↦ hK.eigenvalues_nonneg i
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ev
  have hK_eq : K = U * D * star U := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply] using hK_herm.spectral_theorem
  have hU_mul : star U * U = 1 := by simp [U]
  let R' : Matrix (Fin d) (Fin d) ℝ := star U * R * U
  have hR'_symm : R'.IsSymm := by
    simp only [Matrix.IsSymm, R']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR.eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
  have htr1 : (K * R).trace = (D * R').trace := by
    rw [hK_eq]
    calc ((U * D * star U) * R).trace
        = (U * (D * (star U * R))).trace := by simp [Matrix.mul_assoc]
      _ = ((D * (star U * R)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * R').trace := by simp [R', Matrix.mul_assoc]
  have htr2 : ((K * R) * (K * R)).trace = ((D * R') * (D * R')).trace := by
    rw [hK_eq]
    calc ((U * D * star U * R) * (U * D * star U * R)).trace
        = (U * (D * R' * D * (star U * R))).trace := by simp [R', Matrix.mul_assoc]
      _ = ((D * R' * D * (star U * R)) * U).trace := Matrix.trace_mul_comm _ _
      _ = ((D * R') * (D * R')).trace := by simp [R', Matrix.mul_assoc]
  rw [htr1, htr2]
  have h_diag_tr : (D * R').trace = ∑ i : Fin d, ev i * R' i i := by
    simp [Matrix.trace, Matrix.diag, D]
  have h_diag_tr2 : ((D * R') * (D * R')).trace =
      ∑ i : Fin d, ∑ j : Fin d, ev i * ev j * (R' i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
    have hsym : R' j i = R' i j := (hR'_symm.apply j i).symm
    rw [hsym]
    ring
  rw [h_diag_tr, h_diag_tr2]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ ev i * R' i i)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  refine le_trans hcs ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  have hterm : (ev i * R' i i) ^ 2 = ev i * ev i * (R' i i) ^ 2 := by ring
  rw [hterm]
  refine Finset.single_le_sum (f := fun j ↦ ev i * ev j * (R' i j) ^ 2)
    (fun j _ ↦ mul_nonneg (mul_nonneg (hev_nonneg i) (hev_nonneg j)) (sq_nonneg _))
    (Finset.mem_univ i)

/-- **Lower bound on the trace of a square.** If `K - κ • 1` is positive semidefinite with
`0 ≤ κ` and `R` is symmetric, then `κ² tr (R²) ≤ tr ((K R)²)`. -/
theorem trace_mul_sq_ge_kappa_sq {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {K R : Matrix (Fin d) (Fin d) ℝ}
    (hK : (K - κ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hR : R.IsSymm) :
    κ ^ 2 * (R * R).trace ≤ ((K * R) * (K * R)).trace := by
  have hK_herm : K.IsHermitian := by
    have h1 := hK.isHermitian
    have h2 : (κ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    simpa using h1.add h2
  let U : Matrix (Fin d) (Fin d) ℝ := (hK_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hK_herm.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ev
  have hK_eq : K = U * D * star U := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply] using hK_herm.spectral_theorem
  have hev_ge : ∀ i, κ ≤ ev i := by
    intro i
    let v : Fin d → ℝ := (hK_herm.eigenvectorBasis i).ofLp
    have hv_dot : (v ⬝ᵥ ((K - κ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v)) = ev i - κ := by
      have h1 : K.mulVec v = ev i • v := by
        simpa [v, ev] using hK_herm.mulVec_eigenvectorBasis i
      have hnorm : v ⬝ᵥ v = 1 := by
        have h_in : inner ℝ (hK_herm.eigenvectorBasis i) (hK_herm.eigenvectorBasis i) = 1 := by
          rw [real_inner_self_eq_norm_sq, hK_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h_in
        exact h_in
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul]
      ring
    have hnn := hK.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hnn
    linarith [hv_dot]
  let R' : Matrix (Fin d) (Fin d) ℝ := star U * R * U
  have hR'_symm : R'.IsSymm := by
    simp only [Matrix.IsSymm, R']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR.eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hU_mul : U * star U = 1 := by simp [U]
  have htr_R : (R * R).trace = (R' * R').trace := by
    calc (R * R).trace
        = (R * (U * star U) * R).trace := by rw [hU_mul, Matrix.mul_one]
      _ = ((R * U) * (star U * R)).trace := by simp [Matrix.mul_assoc]
      _ = ((star U * R) * (R * U)).trace := Matrix.trace_mul_comm _ _
      _ = (star U * R * (U * star U) * R * U).trace := by
          rw [hU_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (R' * R').trace := by simp [R', Matrix.mul_assoc]
  have htr_KR : ((K * R) * (K * R)).trace = ((D * R') * (D * R')).trace := by
    rw [hK_eq]
    calc ((U * D * star U * R) * (U * D * star U * R)).trace
        = (U * (D * R' * D * (star U * R))).trace := by simp [R', Matrix.mul_assoc]
      _ = ((D * R' * D * (star U * R)) * U).trace := Matrix.trace_mul_comm _ _
      _ = ((D * R') * (D * R')).trace := by simp [R', Matrix.mul_assoc]
  have h_diag_tr2 : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      M.IsSymm → ((Matrix.diagonal w * M) * (Matrix.diagonal w * M)).trace =
        ∑ i : Fin d, ∑ j : Fin d, w i * w j * (M i j) ^ 2 := by
    intro M w hM
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
    have hsym : M j i = M i j := (hM.apply j i).symm
    rw [hsym]
    ring
  rw [htr_R, htr_KR]
  have hR_sum : (R' * R').trace = ∑ i : Fin d, ∑ j : Fin d, (R' i j) ^ 2 := by
    have h1 := h_diag_tr2 R' (fun _ ↦ 1) hR'_symm
    simpa [Matrix.diagonal_one] using h1
  rw [hR_sum, h_diag_tr2 R' ev hR'_symm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ ↦ ?_)
  have hev_i : 0 ≤ ev i := le_trans hκ (hev_ge i)
  have hev_j : 0 ≤ ev j := le_trans hκ (hev_ge j)
  have hprod : κ ^ 2 ≤ ev i * ev j := by nlinarith [hev_ge i, hev_ge j]
  exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

/-- **McCann's pointwise trace bound.** If `1 ≤ d`, `K` is PSD, `R` is symmetric, `0 ≤ P` and
`(1 - 1/d) * P ≤ m * P'`, then `0 ≤ P * tr((KR)²) + (m * P' - P) * (tr(KR))²`. -/
theorem mccann_matrix_trace_nonneg {d : ℕ} (hd : 1 ≤ d) {K R : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hR : R.IsSymm) {m P P' : ℝ}
    (hP0 : 0 ≤ P) (hMcCann : (1 - 1 / (d : ℝ)) * P ≤ m * P') :
    0 ≤ P * ((K * R) * (K * R)).trace + (m * P' - P) * ((K * R).trace) ^ 2 := by
  have htr_sq : ((K * R).trace) ^ 2 ≤ (d : ℝ) * ((K * R) * (K * R)).trace :=
    trace_mul_sq_ge_sq_trace_div_d hK hR
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdiv_sq : ((K * R).trace) ^ 2 / d ≤ ((K * R) * (K * R)).trace :=
    (div_le_iff₀ hd_pos).mpr (by linarith)
  have hstep : P * (((K * R).trace) ^ 2 / d) ≤ P * ((K * R) * (K * R)).trace :=
    mul_le_mul_of_nonneg_left hdiv_sq hP0
  have hcomb : (m * P' - (1 - 1 / (d : ℝ)) * P) * ((K * R).trace) ^ 2 ≤
      P * ((K * R) * (K * R)).trace + (m * P' - P) * ((K * R).trace) ^ 2 := by
    have : (m * P' - (1 - 1 / (d : ℝ)) * P) * ((K * R).trace) ^ 2 =
        P * (((K * R).trace) ^ 2 / d) + (m * P' - P) * ((K * R).trace) ^ 2 := by
      field_simp; ring
    linarith
  exact le_trans (mul_nonneg (sub_nonneg.mpr hMcCann) (sq_nonneg _)) hcomb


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
  intro M R2 diff2
  have hm_int : Integrable m μ := by
    by_contra h
    rw [integral_undef h] at hm_mass
    norm_num at hm_mass
  have hpt : ∀ i j x, m x * ((R x - M) * (R x - M)) i j =
      m x * (R x * R x) i j - (((∑ k : Fin d, (m x * R x i k) * M k j) +
        (∑ k : Fin d, M i k * (m x * R x k j))) - (∑ k : Fin d, (M i k * M k j) * m x)) := by
    intro i j x
    simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  have hi_s1 : ∀ i j, Integrable (fun x ↦ ∑ k : Fin d, (m x * R x i k) * M k j) μ :=
    fun i j ↦ integrable_finsetSum _ (fun k _ ↦ (hR_int i k).mul_const _)
  have hi_s2 : ∀ i j, Integrable (fun x ↦ ∑ k : Fin d, M i k * (m x * R x k j)) μ :=
    fun i j ↦ integrable_finsetSum _ (fun k _ ↦ (hR_int k j).const_mul _)
  have hi_s3 : ∀ i j, Integrable (fun x ↦ ∑ k : Fin d, (M i k * M k j) * m x) μ :=
    fun i j ↦ integrable_finsetSum _ (fun k _ ↦ hm_int.const_mul _)
  have hi_rhs : ∀ i j, Integrable (fun x ↦ ((∑ k : Fin d, (m x * R x i k) * M k j) +
      (∑ k : Fin d, M i k * (m x * R x k j))) - (∑ k : Fin d, (M i k * M k j) * m x)) μ :=
    fun i j ↦ ((hi_s1 i j).add (hi_s2 i j)).sub (hi_s3 i j)
  have hint_ij : ∀ i j, Integrable (fun x ↦ m x * ((R x - M) * (R x - M)) i j) μ := by
    intro i j
    have h := (hRR_int i j).sub (hi_rhs i j)
    have hfun : (fun x ↦ m x * ((R x - M) * (R x - M)) i j) = fun x ↦ m x * (R x * R x) i j -
        (((∑ k : Fin d, (m x * R x i k) * M k j) + (∑ k : Fin d, M i k * (m x * R x k j))) -
          (∑ k : Fin d, (M i k * M k j) * m x)) := funext (hpt i j)
    rw [hfun]
    exact h
  have h_id : R2 - M * M = diff2 := by
    ext i j
    have hdiff : ∫ x, m x * ((R x - M) * (R x - M)) i j ∂μ =
        (∫ x, m x * (R x * R x) i j ∂μ) - (((∑ k : Fin d, (∫ x, (m x * R x i k) ∂μ) * M k j) +
          (∑ k : Fin d, M i k * (∫ x, (m x * R x k j) ∂μ))) -
          (∑ k : Fin d, (M i k * M k j) * (∫ x, m x ∂μ))) := by
      have hadd : Integrable (fun x ↦ (∑ k : Fin d, (m x * R x i k) * M k j) +
          (∑ k : Fin d, M i k * (m x * R x k j))) μ := (hi_s1 i j).add (hi_s2 i j)
      simp_rw [hpt i j]
      rw [integral_sub (hRR_int i j) (hi_rhs i j), integral_sub hadd (hi_s3 i j),
        integral_add (hi_s1 i j) (hi_s2 i j),
        integral_finsetSum _ (fun k _ ↦ (hR_int i k).mul_const _),
        integral_finsetSum _ (fun k _ ↦ (hR_int k j).const_mul _),
        integral_finsetSum _ (fun k _ ↦ hm_int.const_mul _)]
      simp only [integral_mul_const, integral_const_mul]
    show (∫ x, m x * (R x * R x) i j ∂μ) - (M * M) i j =
      ∫ x, m x * ((R x - M) * (R x - M)) i j ∂μ
    rw [hdiff, hm_mass, Matrix.mul_apply]
    simp only [M, Matrix.of_apply, mul_one]
    ring
  refine ⟨h_id, ?_⟩
  rw [h_id]
  have hM_symm : M.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (m x * ·) ((hR_symm x).apply j i).symm)
  have h_diff_symm : ∀ x, ((R x - M) * (R x - M)).IsSymm := fun x ↦ by
    have hs : (R x - M).IsSymm := (hR_symm x).sub hM_symm
    simp only [Matrix.IsSymm]
    rw [Matrix.transpose_mul, hs.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, diff2, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (m x * ·) ((h_diff_symm x).apply j i).symm)
  · intro v
    have hdot : star v ⬝ᵥ (diff2.mulVec v) =
        ∫ x, m x * (star v ⬝ᵥ (((R x - M) * (R x - M)).mulVec v)) ∂μ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, diff2, Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      have hint_i : ∀ i, Integrable
          (fun x ↦ ∑ j : Fin d, v i * (m x * ((R x - M) * (R x - M)) i j * v j)) μ :=
        fun i ↦ integrable_finsetSum _
          (fun j _ ↦ ((hint_ij i j).mul_const (v j)).const_mul (v i))
      have hint_j : ∀ i, (∑ j : Fin d, v i * ((∫ x, m x * ((R x - M) * (R x - M)) i j ∂μ) * v j)) =
          ∫ x, ∑ j : Fin d, v i * (m x * ((R x - M) * (R x - M)) i j * v j) ∂μ := by
        intro i
        rw [integral_finsetSum _
          (fun j _ ↦ ((hint_ij i j).mul_const (v j)).const_mul (v i))]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [← integral_mul_const, ← integral_const_mul]
      simp_rw [hint_j]
      rw [← integral_finsetSum _ (fun i _ ↦ hint_i i)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    rw [hdot]
    refine integral_nonneg (fun x ↦ ?_)
    change (0 : ℝ) ≤ _
    have hsq : ((R x - M) * (R x - M)).PosSemidef := by
      have hs : (R x - M)ᴴ * (R x - M) = (R x - M) * (R x - M) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, ((hR_symm x).sub hM_symm).eq]
      rw [← hs]
      exact Matrix.posSemidef_conjTranspose_mul_self (R x - M)
    exact mul_nonneg (hm_nonneg x) (hsq.dotProduct_mulVec_nonneg v)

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
  intro h
  have hβ0 : β ≠ 0 := hβ.ne'
  set R : E → ℝ := fun w ↦ ‖w‖ ^ 2 + ε with hR
  have hR_d : ∀ w, HasFDerivAt R ((2 : ℝ) • innerSL ℝ w) w := fun w ↦ by
    have h0 := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const ε
    convert h0 using 1
    ext v
    simp
  have hR_cont : Continuous R := by fun_prop
  have hpos_ev : ∀ᶠ w in 𝓝 p, 0 < R w :=
    hR_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hp)
  have hgrad : ∀ w, 0 < R w → HasFDerivAt h ((R w) ^ (β / 2 - 1) • innerSL ℝ w) w := by
    intro w hw
    have h0 : HasFDerivAt (fun x ↦ (R x) ^ (β / 2))
        ((β / 2 * (R w) ^ (β / 2 - 1)) • ((2 : ℝ) • innerSL ℝ w)) w :=
      (hR_d w).rpow_const (p := β / 2) (Or.inl hw.ne')
    have h1 := h0.const_smul β⁻¹
    have hfun : h = β⁻¹ • fun x ↦ (R x) ^ (β / 2) := by
      funext w
      simp [h, R, div_eq_inv_mul]
    rw [hfun]
    convert h1 using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp
  have hgrad_eq : fderiv ℝ h =ᶠ[𝓝 p] fun w ↦ (R w) ^ (β / 2 - 1) • innerSL ℝ w := by
    filter_upwards [hpos_ev] with w hw
    exact (hgrad w hw).fderiv
  have hc_d : HasFDerivAt (fun w ↦ (R w) ^ (β / 2 - 1))
      (((β / 2 - 1) * (R p) ^ (β / 2 - 1 - 1)) • ((2 : ℝ) • innerSL ℝ p)) p :=
    (hR_d p).rpow_const (p := β / 2 - 1) (Or.inl hp.ne')
  have hhess := hc_d.smul (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  have hh : fderiv ℝ (fun w ↦ (R w) ^ (β / 2 - 1) • innerSL ℝ w) p = _ := hhess.fderiv
  rw [hgrad_eq.fderiv_eq, hh, (hgrad p hp).fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  set c : ℝ := (R p) ^ (β / 2 - 1) with hc
  have hRp : 0 < R p := hp
  have hp_sq : (R p) ^ (β / 2) * (R p) ^ (β / 2 - 1 - 1) = c ^ 2 := by
    rw [hc, ← Real.rpow_natCast ((R p) ^ (β / 2 - 1)), ← Real.rpow_mul hRp.le,
      ← Real.rpow_add hRp]
    congr 1
    push_cast
    ring
  have hp_r : (R p) ^ (β / 2) * c = R p * c ^ 2 := by
    rw [hc]
    conv_rhs => left; rw [← Real.rpow_one (R p)]
    rw [← Real.rpow_natCast ((R p) ^ (β / 2 - 1)), ← Real.rpow_mul hRp.le,
      ← Real.rpow_add hRp, ← Real.rpow_add hRp]
    congr 1
    push_cast
    ring
  have hcs : (⟪p, ξ⟫_ℝ) ^ 2 ≤ ‖p‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have := abs_real_inner_le_norm p ξ
    nlinarith [abs_nonneg ⟪p, ξ⟫_ℝ, norm_nonneg p, norm_nonneg ξ, sq_abs ⟪p, ξ⟫_ℝ,
      mul_nonneg (norm_nonneg p) (norm_nonneg ξ)]
  have hξ : ⟪ξ, ξ⟫_ℝ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  have hpξ : ⟪ξ, p⟫_ℝ = ⟪p, ξ⟫_ℝ := real_inner_comm _ _
  change ((β - 1) / β) * ((R p) ^ (β / 2 - 1) * ⟪p, ξ⟫_ℝ) ^ 2 ≤ _
  rw [← hc]
  have e1 : (innerSL ℝ ξ) ξ = ‖ξ‖ ^ 2 := by rw [innerSL_apply_apply, hξ]
  have e2 : (innerSL ℝ p) ξ = ⟪p, ξ⟫_ℝ := innerSL_apply_apply ℝ p ξ
  rw [e1, e2]
  have hhp : h p = (R p) ^ (β / 2) / β := rfl
  have hRn : ‖p‖ ^ 2 ≤ R p := by simp [R, hε]
  have key : h p * (c * ‖ξ‖ ^ 2 + (β / 2 - 1) * (R p) ^ (β / 2 - 1 - 1) * (2 * ⟪p, ξ⟫_ℝ) *
      ⟪p, ξ⟫_ℝ) - (β - 1) / β * (c * ⟪p, ξ⟫_ℝ) ^ 2 =
      c ^ 2 / β * (R p * ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2) := by
    rw [hhp]
    generalize (R p) ^ (β / 2) = A at hp_sq hp_r ⊢
    generalize (R p) ^ (β / 2 - 1 - 1) = B at hp_sq ⊢
    field_simp
    linear_combination (‖ξ‖ ^ 2) * hp_r + ((β - 2) * ⟪p, ξ⟫_ℝ ^ 2) * hp_sq
  have hnn : 0 ≤ c ^ 2 / β * (R p * ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2) := by
    refine mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) ?_
    nlinarith [mul_le_mul_of_nonneg_right hRn (sq_nonneg ‖ξ‖)]
  linarith

end Rpow

end AnalysisBase.Convex
