/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.PeriodicFokkerPlanck
import NumericsBase.Schemes.MonotoneMatrix

/-!
# The periodic finite-difference Fokker–Planck scheme with a midpoint time step

On the periodic grid `ZMod N` (`N ≥ 1`, mesh `h`) the centred Fokker–Planck operator
`L_FP m = -Δₕ(ν m) + Dᶜ(b m)` is the formal adjoint of `L_HJB U = -ν Δₕ U - b Dᶜ U`
(`periodicFPOp_adjoint`), and its matrix has zero column sums, so a midpoint (Crank–Nicolson)
step conserves the discrete mass. Under the Péclet condition `h |b| / 2 ≤ ν` the midpoint value of
a nonnegative density is nonnegative, and under the CFL condition `Δt ν / h² ≤ 1` so is the new
value. The proof of the first claim applies the library's Z-matrix comparison principle
(`NumericsBase.Schemes.IsZMatrixWithMargin`) to the transpose, whose row sums are the column sums
of the matrix of the step. The first and second moments change as for the continuous equation,
when the midpoint density vanishes at the nodes `0` and `-1`: the node `x_i = xMin + h i.val` is
not periodic, so the wrap-around of the second difference at those two nodes is the only place the
balances use that hypothesis. The two-dimensional Strang splitting made of three such steps
conserves mass and nonnegativity.

* `NumericsBase.Schemes.periodicFPOp_adjoint`, `NumericsBase.Schemes.sum_periodicFPOp`,
  `NumericsBase.Schemes.sum_col_periodicFPMatrix`.
* `NumericsBase.Schemes.IsPeriodicFPMidpointStep.mass_eq`.
* `NumericsBase.Schemes.IsPeriodicFPMidpointStep.half_nonneg`, `.nonneg`.
* `NumericsBase.Schemes.periodicCentralDiff_laplacian_quad_interior`,
  `NumericsBase.Schemes.IsPeriodicFPMidpointStep.firstMoment_balance`, `.secondMoment_balance`.
* `NumericsBase.Schemes.IsPeriodicStrangStep2D.mass_eq`, `.nonneg`.

The definitions are in `NumericsBase.Spec.Schemes.PeriodicFokkerPlanck`.
-/

set_option autoImplicit false

open Finset Matrix

noncomputable section

namespace NumericsBase.Schemes

/-! ### Inverse positivity from column sums -/

section ColumnSums

variable {ι : Type*} [Fintype ι]

/-- A Z-matrix whose column sums are at least `δ > 0` is inverse-positive: `0 ≤ A y` implies
`0 ≤ y`. It is the comparison principle `IsZMatrixWithMargin.inv_nonneg` for the transpose, whose
row sums are the column sums of `A`. -/
theorem nonneg_of_mulVec_nonneg_of_colSum {A : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hcol : ∀ j, δ ≤ ∑ i, A i j) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ (A *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  classical
  have hB : IsZMatrixWithMargin Aᵀ δ :=
    ⟨fun k j hjk => by simpa using hoff j k hjk, fun k => by simpa using hcol k⟩
  have hA : IsUnit A := by simpa using hB.isUnit hδ
  have hinv : ∀ i j, 0 ≤ A⁻¹ i j := fun i j => by
    have h := hB.inv_nonneg hδ j i
    rw [← Matrix.transpose_nonsing_inv] at h
    simpa using h
  have h2 : y = A⁻¹ *ᵥ (A *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mulVec]
  intro i
  have h3 : 0 ≤ (A⁻¹ *ᵥ (A *ᵥ y)) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hinv i j) (hy j)
  rwa [← h2] at h3

end ColumnSums

/-! ### Adjointness and mass conservation -/

section Adjoint

private lemma sum_shift_add {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ i : ZMod N, f (i + 1) = ∑ i : ZMod N, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ f fun _ => rfl

private lemma sum_shift_sub {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ i : ZMod N, f (i - 1) = ∑ i : ZMod N, f i :=
  Fintype.sum_equiv (Equiv.subRight (1 : ZMod N)) _ f fun _ => rfl

/-- The matrix `periodicFPMatrix h ν b` represents the operator `periodicFPOp h ν b`. -/
theorem periodicFPMatrix_mulVec {N : ℕ} [NeZero N] (h : ℝ) (ν b m : ZMod N → ℝ) :
    periodicFPMatrix h ν b *ᵥ m = periodicFPOp h ν b m := by
  ext i
  rw [mulVec, dotProduct]
  simp only [periodicFPMatrix, periodicFPOp, periodicLaplacian, periodicCentralDiff,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- **Discrete adjointness.** For all grid functions `U, m`,
`∑ᵢ Uᵢ (L_FP m)ᵢ = ∑ᵢ (L_HJB U)ᵢ mᵢ`. -/
theorem periodicFPOp_adjoint {N : ℕ} [NeZero N] (h : ℝ) (ν b U m : ZMod N → ℝ) :
    ∑ i : ZMod N, U i * periodicFPOp h ν b m i =
      ∑ i : ZMod N, periodicHJBOp h ν b U i * m i := by
  simp only [periodicFPOp, periodicHJBOp, periodicLaplacian, periodicCentralDiff, mul_add]
  rw [Finset.sum_add_distrib]
  have hS1 : ∑ i : ZMod N, U i * -((ν (i + 1) * m (i + 1) - 2 * (ν i * m i) +
      ν (i - 1) * m (i - 1)) / h ^ 2) =
      ∑ i : ZMod N, -ν i * ((U (i + 1) - 2 * U i + U (i - 1)) / h ^ 2) * m i := by
    have hsep : ∀ i : ZMod N,
        U i * -((ν (i + 1) * m (i + 1) - 2 * (ν i * m i) + ν (i - 1) * m (i - 1)) / h ^ 2) =
        (-U i * ν (i + 1) * m (i + 1) / h ^ 2) + (2 * U i * ν i * m i / h ^ 2) +
          (-U i * ν (i - 1) * m (i - 1) / h ^ 2) := fun i => by ring
    simp_rw [hsep, Finset.sum_add_distrib]
    have ha : ∑ i : ZMod N, (-U i * ν (i + 1) * m (i + 1) / h ^ 2) =
        ∑ j : ZMod N, (-U (j - 1) * ν j * m j / h ^ 2) := by
      rw [← sum_shift_add (fun j => -U (j - 1) * ν j * m j / h ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [add_sub_cancel_right]
    have hb : ∑ i : ZMod N, (-U i * ν (i - 1) * m (i - 1) / h ^ 2) =
        ∑ j : ZMod N, (-U (j + 1) * ν j * m j / h ^ 2) := by
      rw [← sum_shift_sub (fun j => -U (j + 1) * ν j * m j / h ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sub_add_cancel]
    rw [ha, hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hS2 : ∑ i : ZMod N, U i * ((b (i + 1) * m (i + 1) - b (i - 1) * m (i - 1)) / (2 * h)) =
      ∑ i : ZMod N, (-b i * ((U (i + 1) - U (i - 1)) / (2 * h))) * m i := by
    have hsep : ∀ i : ZMod N,
        U i * ((b (i + 1) * m (i + 1) - b (i - 1) * m (i - 1)) / (2 * h)) =
        (U i * b (i + 1) * m (i + 1) / (2 * h)) + (-(U i * b (i - 1) * m (i - 1) / (2 * h))) :=
      fun i => by ring
    simp_rw [hsep, Finset.sum_add_distrib]
    have ha : ∑ i : ZMod N, (U i * b (i + 1) * m (i + 1) / (2 * h)) =
        ∑ j : ZMod N, (U (j - 1) * b j * m j / (2 * h)) := by
      rw [← sum_shift_add (fun j => U (j - 1) * b j * m j / (2 * h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [add_sub_cancel_right]
    have hb : ∑ i : ZMod N, (-(U i * b (i - 1) * m (i - 1) / (2 * h))) =
        ∑ j : ZMod N, (-(U (j + 1) * b j * m j / (2 * h))) := by
      rw [← sum_shift_sub (fun j => -(U (j + 1) * b j * m j / (2 * h)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sub_add_cancel]
    rw [ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The Fokker–Planck operator sums to zero. -/
theorem sum_periodicFPOp {N : ℕ} [NeZero N] (h : ℝ) (ν b m : ZMod N → ℝ) :
    ∑ i : ZMod N, periodicFPOp h ν b m i = 0 := by
  have hadj := periodicFPOp_adjoint h ν b (fun _ => 1) m
  have hL : ∀ i : ZMod N, periodicHJBOp h ν b (fun _ => 1) i = 0 := fun i => by
    simp only [periodicHJBOp, periodicLaplacian, periodicCentralDiff]
    ring
  simpa [hL] using hadj

/-- Every column sum of `periodicFPMatrix h ν b` is zero. -/
theorem sum_col_periodicFPMatrix {N : ℕ} [NeZero N] (h : ℝ) (ν b : ZMod N → ℝ) (j : ZMod N) :
    ∑ i : ZMod N, periodicFPMatrix h ν b i j = 0 := by
  have hcol : ∑ i : ZMod N, periodicFPMatrix h ν b i j =
      ∑ i : ZMod N, (periodicFPMatrix h ν b *ᵥ Pi.single j 1) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_single]
  rw [hcol, periodicFPMatrix_mulVec h ν b (Pi.single j 1), sum_periodicFPOp]

/-- The step relation solved for the increment: `m1 - m0 = -Δt L_FP mHalf`, for `Δt ≠ 0`. -/
theorem IsPeriodicFPMidpointStep.sub_eq {N : ℕ} {h Δt : ℝ} (hΔt : Δt ≠ 0)
    {ν b m0 mHalf m1 : ZMod N → ℝ} (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)
    (i : ZMod N) : m1 i - m0 i = -Δt * periodicFPOp h ν b mHalf i := by
  have hfp : (m1 i - m0 i) / Δt = -periodicFPOp h ν b mHalf i :=
    eq_neg_of_add_eq_zero_left (hstep.2 i)
  calc m1 i - m0 i = Δt * ((m1 i - m0 i) / Δt) := by field_simp
    _ = Δt * (-periodicFPOp h ν b mHalf i) := by rw [hfp]
    _ = -Δt * periodicFPOp h ν b mHalf i := by ring

/-- **Mass conservation.** A midpoint step with `Δt ≠ 0` conserves the discrete mass. -/
theorem IsPeriodicFPMidpointStep.mass_eq {N : ℕ} [NeZero N] {h Δt : ℝ} (hΔt : Δt ≠ 0)
    {ν b m0 mHalf m1 : ZMod N → ℝ} (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) :
    periodicMass h m1 = periodicMass h m0 := by
  have hsum : ∑ i : ZMod N, (m1 i - m0 i) = 0 := by
    simp_rw [hstep.sub_eq hΔt, ← Finset.mul_sum, sum_periodicFPOp, mul_zero]
  have hdiff : ∑ i : ZMod N, m1 i - ∑ i : ZMod N, m0 i = 0 := by
    simpa only [Finset.sum_sub_distrib] using hsum
  simp only [periodicMass]
  rw [sub_eq_zero.mp hdiff]

end Adjoint

/-! ### Positivity under the Péclet and CFL conditions -/

section Positivity

/-- The Péclet condition `h |b| / 2 ≤ ν` holds for the stabilized viscosity. -/
theorem periodicGridViscosity_peclet (h ν b : ℝ) : h * |b| / 2 ≤ periodicGridViscosity h ν b :=
  le_max_right _ _

private lemma peclet_bound {h ν b : ℝ} (hh : 0 < h) (hP : h * |b| / 2 ≤ ν) :
    |b| / (2 * h) ≤ ν / h ^ 2 := by
  have h1 : h * |b| ≤ 2 * ν := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hh]

private lemma peclet_right {h ν b : ℝ} (hh : 0 < h) (hP : h * |b| / 2 ≤ ν) :
    0 ≤ ν / h ^ 2 - b / (2 * h) := by
  have hle : b / (2 * h) ≤ |b| / (2 * h) :=
    div_le_div_of_nonneg_right (le_abs_self b) (by positivity)
  linarith [peclet_bound hh hP]

private lemma peclet_left {h ν b : ℝ} (hh : 0 < h) (hP : h * |b| / 2 ≤ ν) :
    0 ≤ ν / h ^ 2 + b / (2 * h) := by
  have hle : -(b / (2 * h)) ≤ |b| / (2 * h) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_abs b) (by positivity)
  linarith [peclet_bound hh hP]

/-- **Half-step positivity.** If `h, Δt > 0` and `h |b_j| / 2 ≤ ν_j` at every node, then
`0 ≤ m0` implies `0 ≤ mHalf`, with no condition on `Δt`. -/
theorem IsPeriodicFPMidpointStep.half_nonneg {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : 0 < h)
    (hΔt : 0 < Δt) {ν b m0 mHalf m1 : ZMod N → ℝ} (hPec : ∀ j, h * |b j| / 2 ≤ ν j)
    (hm0 : ∀ i, 0 ≤ m0 i) (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) :
    ∀ i, 0 ≤ mHalf i := by
  let A : Matrix (ZMod N) (ZMod N) ℝ := 1 + (Δt / 2) • periodicFPMatrix h ν b
  have hAy : ∀ i, (A *ᵥ mHalf) i = m0 i := fun i => by
    have hmul : A *ᵥ mHalf = mHalf + (Δt / 2) • periodicFPOp h ν b mHalf := by
      simp only [A, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        periodicFPMatrix_mulVec]
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h1 := hstep.sub_eq hΔt.ne' i
    rw [hi]
    linear_combination hstep.1 i + (1 / 2 : ℝ) * h1
  have hZ : ∀ i j : ZMod N, i ≠ j → A i j ≤ 0 := by
    intro i j hij
    have hone : (1 : Matrix (ZMod N) (ZMod N) ℝ) i j = 0 := Matrix.one_apply_ne hij
    simp only [A, Matrix.add_apply, hone, zero_add]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hdiv := peclet_bound hh (hPec j)
    have h1b : -ν j / h ^ 2 + b j / (2 * h) ≤ 0 := by
      have := peclet_right hh (hPec j)
      linarith [show -ν j / h ^ 2 = -(ν j / h ^ 2) from by ring]
    have h2b : -ν j / h ^ 2 - b j / (2 * h) ≤ 0 := by
      have := peclet_left hh (hPec j)
      linarith [show -ν j / h ^ 2 = -(ν j / h ^ 2) from by ring]
    have h0' : (if j = i then 2 * ν j / h ^ 2 else 0) = 0 := by simp [hij.symm]
    simp only [periodicFPMatrix]
    rw [h0', zero_add]
    split_ifs <;> linarith
  have hcol : ∀ j : ZMod N, 1 ≤ ∑ i : ZMod N, A i j := fun j => by
    have h1sum : ∑ i : ZMod N, (1 : Matrix (ZMod N) (ZMod N) ℝ) i j = 1 := by
      simp [Matrix.one_apply]
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_col_periodicFPMatrix, mul_zero, add_zero, h1sum, le_refl]
  exact nonneg_of_mulVec_nonneg_of_colSum one_pos hZ hcol fun i => by rw [hAy i]; exact hm0 i

/-- **Full-step positivity.** Under the Péclet condition `h |b_j| / 2 ≤ ν_j` and the CFL
condition `Δt ν_j / h² ≤ 1`, with `h, Δt > 0`, `0 ≤ m0` implies `0 ≤ m1`. -/
theorem IsPeriodicFPMidpointStep.nonneg {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : 0 < h)
    (hΔt : 0 < Δt) {ν b m0 mHalf m1 : ZMod N → ℝ} (hPec : ∀ j, h * |b j| / 2 ≤ ν j)
    (hCFL : ∀ j, Δt * ν j / h ^ 2 ≤ 1) (hm0 : ∀ i, 0 ≤ m0 i)
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) : ∀ i, 0 ≤ m1 i := by
  have hmHalf := hstep.half_nonneg hh hΔt hPec hm0
  intro i
  have hm1_eq : m1 i = mHalf i - (Δt / 2) * periodicFPOp h ν b mHalf i := by
    have h1 := hstep.sub_eq hΔt.ne' i
    have h2 := hstep.1 i
    linear_combination (1 / 2 : ℝ) * h1 - h2
  rw [hm1_eq]
  simp only [periodicFPOp, periodicLaplacian, periodicCentralDiff]
  have hdecomp : mHalf i - (Δt / 2) *
      (-((ν (i + 1) * mHalf (i + 1) - 2 * (ν i * mHalf i) + ν (i - 1) * mHalf (i - 1)) / h ^ 2) +
        (b (i + 1) * mHalf (i + 1) - b (i - 1) * mHalf (i - 1)) / (2 * h)) =
      (1 - Δt * ν i / h ^ 2) * mHalf i +
        (Δt / 2) * (ν (i + 1) / h ^ 2 - b (i + 1) / (2 * h)) * mHalf (i + 1) +
        (Δt / 2) * (ν (i - 1) / h ^ 2 + b (i - 1) / (2 * h)) * mHalf (i - 1) := by
    field_simp
    ring
  rw [hdecomp]
  have hc0 : 0 ≤ 1 - Δt * ν i / h ^ 2 := sub_nonneg.mpr (hCFL i)
  exact add_nonneg (add_nonneg (mul_nonneg hc0 (hmHalf i))
    (mul_nonneg (mul_nonneg (by positivity) (peclet_right hh (hPec (i + 1)))) (hmHalf (i + 1))))
    (mul_nonneg (mul_nonneg (by positivity) (peclet_left hh (hPec (i - 1)))) (hmHalf (i - 1)))

end Positivity

/-! ### Moment balances -/

section Moments

private lemma interior_vals {N : ℕ} [NeZero N] {i : ZMod N} (hi0 : i ≠ 0) (hi1 : i ≠ (-1 : ZMod N))
    :
    ((i - 1 : ZMod N).val : ℝ) = (i.val : ℝ) - 1 ∧
      ((i + 1 : ZMod N).val : ℝ) = (i.val : ℝ) + 1 := by
  have hlt_i := ZMod.val_lt i
  have hpos : 0 < i.val :=
    Nat.pos_of_ne_zero fun h => hi0 (by rw [← ZMod.natCast_zmod_val i, h]; simp)
  have hlt : i.val + 1 < N := by
    by_contra hge
    have hle : N - 1 ≤ i.val := by omega
    have heq : i.val = N - 1 := le_antisymm (Nat.le_pred_of_lt hlt_i) hle
    apply hi1
    rw [← ZMod.natCast_zmod_val i, heq, eq_neg_iff_add_eq_zero]
    have hsum : ((N - 1 : ℕ) : ZMod N) + 1 = (N : ZMod N) := by
      have : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
      norm_cast; rw [this]
    rw [hsum, ZMod.natCast_self]
  have hv_sub : (i - 1).val = i.val - 1 := by
    have heq : i = ((i.val - 1 : ℕ) : ZMod N) + 1 := by
      have : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hpos
      calc i = (i.val : ZMod N) := (ZMod.natCast_zmod_val i).symm
        _ = ((i.val - 1 + 1 : ℕ) : ZMod N) := by rw [this]
        _ = ((i.val - 1 : ℕ) : ZMod N) + 1 := by norm_cast
    conv_lhs => rw [heq, add_sub_cancel_right]
    exact ZMod.val_natCast_of_lt (by omega)
  have hv_add : (i + 1).val = i.val + 1 := by
    calc (i + 1).val = ((i.val + 1 : ℕ) : ZMod N).val := by
          congr 1; rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      _ = i.val + 1 := ZMod.val_natCast_of_lt hlt
  constructor
  · rw [hv_sub, Nat.cast_sub hpos, Nat.cast_one]
  · rw [hv_add, Nat.cast_add, Nat.cast_one]

/-- The centred and second differences are exact on `x_i` and `x_i²` at the nodes
`i ≠ 0, -1`, where the neighbours `i ± 1` have representatives `i.val ± 1`. -/
theorem periodicCentralDiff_laplacian_quad_interior {N : ℕ} [NeZero N] (xMin : ℝ) {h : ℝ}
    (hh : h ≠ 0) {i : ZMod N} (hi0 : i ≠ 0) (hi1 : i ≠ (-1 : ZMod N)) :
    periodicCentralDiff h (fun j => periodicGridNode xMin h j) i = 1 ∧
      periodicLaplacian h (fun j => periodicGridNode xMin h j) i = 0 ∧
      periodicCentralDiff h (fun j => periodicGridNode xMin h j ^ 2) i =
        2 * periodicGridNode xMin h i ∧
      periodicLaplacian h (fun j => periodicGridNode xMin h j ^ 2) i = 2 := by
  obtain ⟨hsub, hadd⟩ := interior_vals hi0 hi1
  simp only [periodicCentralDiff, periodicLaplacian, periodicGridNode, hsub, hadd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **First-moment balance.** If the midpoint density vanishes at the nodes `0` and `-1`, then
`(M₁(m1) - M₁(m0)) / Δt = h ∑ᵢ bᵢ mHalfᵢ`, where `M₁(m) = h ∑ᵢ xᵢ mᵢ`. -/
theorem IsPeriodicFPMidpointStep.firstMoment_balance {N : ℕ} [NeZero N] (xMin : ℝ) {h Δt : ℝ}
    (hh : h ≠ 0) (hΔt : Δt ≠ 0) {ν b m0 mHalf m1 : ZMod N → ℝ}
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)
    (hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod N) = 0) :
    (periodicFirstMoment xMin h m1 - periodicFirstMoment xMin h m0) / Δt =
      h * ∑ i : ZMod N, b i * mHalf i := by
  let x : ZMod N → ℝ := fun i => periodicGridNode xMin h i
  have hstep_sum : ∑ i : ZMod N, x i * (m1 i - m0 i) =
      -Δt * ∑ i : ZMod N, x i * periodicFPOp h ν b mHalf i := by
    simp_rw [hstep.sub_eq hΔt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdiff : periodicFirstMoment xMin h m1 - periodicFirstMoment xMin h m0 =
      -h * Δt * ∑ i : ZMod N, x i * periodicFPOp h ν b mHalf i := by
    simp only [periodicFirstMoment]
    rw [← _root_.mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← _root_.mul_sub]
    change h * ∑ i : ZMod N, x i * (m1 i - m0 i) = _
    rw [hstep_sum]
    ring
  rw [hdiff, periodicFPOp_adjoint h ν b x mHalf]
  have hcongr : ∑ i : ZMod N, -(periodicHJBOp h ν b x i * mHalf i) =
      ∑ i : ZMod N, b i * mHalf i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi0 : i = 0
    · simp [hi0, hbnd.1]
    · by_cases hi1 : i = (-1 : ZMod N)
      · simp [hi1, hbnd.2]
      · obtain ⟨hc, hl, _, _⟩ := periodicCentralDiff_laplacian_quad_interior xMin hh hi0 hi1
        simp only [periodicHJBOp, x, hc, hl]
        ring
  have hneg_sum : -h * Δt * ∑ i : ZMod N, periodicHJBOp h ν b x i * mHalf i =
      h * Δt * ∑ i : ZMod N, -(periodicHJBOp h ν b x i * mHalf i) := by
    rw [Finset.sum_neg_distrib]; ring
  rw [hneg_sum, hcongr]
  field_simp

/-- **Second-moment balance.** If the midpoint density vanishes at the nodes `0` and `-1`, then
`(h / Δt) ∑ᵢ xᵢ² (m1ᵢ - m0ᵢ) = 2 h ∑ᵢ (νᵢ + xᵢ bᵢ) mHalfᵢ`. -/
theorem IsPeriodicFPMidpointStep.secondMoment_balance {N : ℕ} [NeZero N] (xMin : ℝ) {h Δt : ℝ}
    (hh : h ≠ 0) (hΔt : Δt ≠ 0) {ν b m0 mHalf m1 : ZMod N → ℝ}
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)
    (hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod N) = 0) :
    (h / Δt) * ∑ i : ZMod N, periodicGridNode xMin h i ^ 2 * (m1 i - m0 i) =
      2 * h * ∑ i : ZMod N, (ν i + periodicGridNode xMin h i * b i) * mHalf i := by
  let x2 : ZMod N → ℝ := fun i => periodicGridNode xMin h i ^ 2
  have hstep_sum : ∑ i : ZMod N, x2 i * (m1 i - m0 i) =
      -Δt * ∑ i : ZMod N, x2 i * periodicFPOp h ν b mHalf i := by
    simp_rw [hstep.sub_eq hΔt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  change (h / Δt) * ∑ i : ZMod N, x2 i * (m1 i - m0 i) = _
  rw [hstep_sum, periodicFPOp_adjoint h ν b x2 mHalf]
  have hcongr : ∑ i : ZMod N, -(periodicHJBOp h ν b x2 i * mHalf i) =
      ∑ i : ZMod N, 2 * ((ν i + periodicGridNode xMin h i * b i) * mHalf i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi0 : i = 0
    · simp [hi0, hbnd.1]
    · by_cases hi1 : i = (-1 : ZMod N)
      · simp [hi1, hbnd.2]
      · obtain ⟨_, _, hc2, hl2⟩ := periodicCentralDiff_laplacian_quad_interior xMin hh hi0 hi1
        simp only [periodicHJBOp, x2, hc2, hl2]
        ring
  have hLHS : (h / Δt) * (-Δt * ∑ i : ZMod N, periodicHJBOp h ν b x2 i * mHalf i) =
      h * ∑ i : ZMod N, -(periodicHJBOp h ν b x2 i * mHalf i) := by
    rw [Finset.sum_neg_distrib]
    field_simp
  rw [hLHS, hcongr, ← Finset.mul_sum]
  ring

end Moments

/-! ### Two-dimensional Strang splitting -/

section Strang

/-- **Mass conservation of the Strang step.** -/
theorem IsPeriodicStrangStep2D.mass_eq {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : h ≠ 0) (hΔt : Δt ≠ 0)
    {ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ}
    (hstep : IsPeriodicStrangStep2D h Δt ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1
      mHalf3) :
    periodicMass2D h m1 = periodicMass2D h m0 := by
  have hhalf : Δt / 2 ≠ 0 := div_ne_zero hΔt two_ne_zero
  have hm13 : ∀ j : ZMod N, ∑ i : ZMod N, m13 i j = ∑ i : ZMod N, m0 i j := fun j => by
    have hm := (hstep.1 j).mass_eq hhalf
    simp only [periodicMass] at hm
    exact mul_left_cancel₀ hh hm
  have hm23 : ∀ i : ZMod N, ∑ j : ZMod N, m23 i j = ∑ j : ZMod N, m13 i j := fun i => by
    have hm := (hstep.2.1 i).mass_eq hΔt
    simp only [periodicMass] at hm
    exact mul_left_cancel₀ hh hm
  have hm1 : ∀ j : ZMod N, ∑ i : ZMod N, m1 i j = ∑ i : ZMod N, m23 i j := fun j => by
    have hm := (hstep.2.2 j).mass_eq hhalf
    simp only [periodicMass] at hm
    exact mul_left_cancel₀ hh hm
  simp only [periodicMass2D]
  congr 1
  calc ∑ i : ZMod N, ∑ j : ZMod N, m1 i j
      = ∑ j : ZMod N, ∑ i : ZMod N, m1 i j := Finset.sum_comm
    _ = ∑ j : ZMod N, ∑ i : ZMod N, m23 i j := Finset.sum_congr rfl fun j _ => hm1 j
    _ = ∑ i : ZMod N, ∑ j : ZMod N, m23 i j := Finset.sum_comm
    _ = ∑ i : ZMod N, ∑ j : ZMod N, m13 i j := Finset.sum_congr rfl fun i _ => hm23 i
    _ = ∑ j : ZMod N, ∑ i : ZMod N, m13 i j := Finset.sum_comm
    _ = ∑ j : ZMod N, ∑ i : ZMod N, m0 i j := Finset.sum_congr rfl fun j _ => hm13 j
    _ = ∑ i : ZMod N, ∑ j : ZMod N, m0 i j := Finset.sum_comm

/-- **Nonnegativity of the Strang step** under the Péclet and CFL conditions of each substep. -/
theorem IsPeriodicStrangStep2D.nonneg {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : 0 < h) (hΔt : 0 < Δt)
    {ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ}
    (hPec1 : ∀ i j, h * |b₁ i j| / 2 ≤ ν₁ i j) (hPec2 : ∀ i j, h * |b₂ i j| / 2 ≤ ν₂ i j)
    (hPec1' : ∀ i j, h * |b₁' i j| / 2 ≤ ν₁' i j)
    (hCFL1 : ∀ i j, (Δt / 2) * ν₁ i j / h ^ 2 ≤ 1) (hCFL2 : ∀ i j, Δt * ν₂ i j / h ^ 2 ≤ 1)
    (hCFL1' : ∀ i j, (Δt / 2) * ν₁' i j / h ^ 2 ≤ 1) (hm0 : ∀ i j, 0 ≤ m0 i j)
    (hstep : IsPeriodicStrangStep2D h Δt ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1
      mHalf3) :
    ∀ i j, 0 ≤ m1 i j := by
  have hhalf : 0 < Δt / 2 := half_pos hΔt
  have hm13 : ∀ i j, 0 ≤ m13 i j := fun i j =>
    (hstep.1 j).nonneg hh hhalf (fun k => hPec1 k j) (fun k => hCFL1 k j) (fun k => hm0 k j) i
  have hm23 : ∀ i j, 0 ≤ m23 i j := fun i j =>
    (hstep.2.1 i).nonneg hh hΔt (fun k => hPec2 i k) (fun k => hCFL2 i k) (fun k => hm13 i k) j
  exact fun i j =>
    (hstep.2.2 j).nonneg hh hhalf (fun k => hPec1' k j) (fun k => hCFL1' k j)
      (fun k => hm23 k j) i

end Strang

/-! ### Witnesses: the hypotheses are satisfiable -/

section Witnesses

private lemma sum_zmod5 (f : ZMod 5 → ℝ) :
    ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have h0 : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  have h1 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
  have h2 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have h3 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
  rw [hu, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]
  ring

private lemma zmod5_facts :
    ((0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) + 1 = 3 ∧
      (3 : ZMod 5) + 1 = 4 ∧ (4 : ZMod 5) + 1 = 0) ∧
    ((0 : ZMod 5) - 1 = 4 ∧ (1 : ZMod 5) - 1 = 0 ∧ (2 : ZMod 5) - 1 = 1 ∧
      (3 : ZMod 5) - 1 = 2 ∧ (4 : ZMod 5) - 1 = 3) ∧
    (¬(1 : ZMod 5) = 0 ∧ ¬(2 : ZMod 5) = 0 ∧ ¬(2 : ZMod 5) = 1 ∧ ¬(3 : ZMod 5) = 0 ∧
      ¬(3 : ZMod 5) = 1 ∧ ¬(3 : ZMod 5) = 2 ∧ ¬(4 : ZMod 5) = 0 ∧ ¬(4 : ZMod 5) = 1 ∧
      ¬(4 : ZMod 5) = 2 ∧ ¬(4 : ZMod 5) = 3 ∧ ¬(0 : ZMod 5) = 2 ∧ ¬(1 : ZMod 5) = 2) := by
  decide

private lemma zmod5_mem (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have hi : i ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)) := by
    rw [← show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide]
    exact Finset.mem_univ i
  simpa [Finset.mem_insert, Finset.mem_singleton] using hi

/-- **A positive diffusion step.** On `ZMod 5` with `h = 1`, `Δt = 1 / 4`, `ν = 1` and `b = 0`
(so `h |b| / 2 = 0 ≤ ν` and `Δt ν / h² = 1 / 4 ≤ 1`), the midpoint density
`(1, 2, 4, 2, 1) / 10` gives a midpoint step from a strictly positive `m0` to a strictly positive
`m1 ≠ m0`, both of mass `1`. -/
theorem periodicFPMidpointStep_witness_positive :
    let mHalf : ZMod 5 → ℝ := fun i =>
      if i = 0 then 1 / 10 else if i = 1 then 2 / 10 else if i = 2 then 4 / 10
        else if i = 3 then 2 / 10 else 1 / 10
    let m0 : ZMod 5 → ℝ := fun i =>
      mHalf i + (1 / 8 : ℝ) * periodicFPOp 1 (fun _ => 1) (fun _ => 0) mHalf i
    let m1 : ZMod 5 → ℝ := fun i =>
      mHalf i - (1 / 8 : ℝ) * periodicFPOp 1 (fun _ => 1) (fun _ => 0) mHalf i
    IsPeriodicFPMidpointStep 1 (1 / 4) (fun _ => 1) (fun _ => 0) m0 mHalf m1 ∧
      periodicMass 1 m0 = 1 ∧ periodicMass 1 m1 = 1 ∧
      (∀ i : ZMod 5, 0 < m0 i) ∧ (∀ i : ZMod 5, 0 < m1 i) ∧ m1 ≠ m0 := by
  intro mHalf m0 m1
  obtain ⟨hzadd, hzsub, hzneq⟩ := zmod5_facts
  have hmH : mHalf 0 = 1 / 10 ∧ mHalf 1 = 2 / 10 ∧ mHalf 2 = 4 / 10 ∧
      mHalf 3 = 2 / 10 ∧ mHalf 4 = 1 / 10 := by
    simp only [mHalf, hzneq, ↓reduceIte, and_self]
  have hstep : IsPeriodicFPMidpointStep 1 (1 / 4) (fun _ => 1) (fun _ => 0) m0 mHalf m1 := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> dsimp only [m0, m1] <;> ring
  have hm0_pos : ∀ i : ZMod 5, 0 < m0 i := fun i => by
    rcases zmod5_mem i with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [m0, periodicFPOp, periodicLaplacian, periodicCentralDiff, hzadd, hzsub, hmH]
        norm_num
  have hm1_strict : ∀ i : ZMod 5, 0 < m1 i := fun i => by
    rcases zmod5_mem i with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [m1, periodicFPOp, periodicLaplacian, periodicCentralDiff, hzadd, hzsub, hmH]
        norm_num
  have hm1_ne : m1 ≠ m0 := by
    intro h
    have h0 := congrFun h 0
    simp only [m1, m0, periodicFPOp, periodicLaplacian, periodicCentralDiff, hzadd, hzsub,
      hmH] at h0
    norm_num at h0
  have hmass0 : periodicMass 1 m0 = 1 := by
    rw [periodicMass, sum_zmod5]
    simp only [m0, periodicFPOp, periodicLaplacian, periodicCentralDiff, hzadd, hzsub, hmH]
    norm_num
  exact ⟨hstep, hmass0, (hstep.mass_eq (by norm_num)).trans hmass0, hm0_pos, hm1_strict,
    hm1_ne⟩

/-- **A step with nonzero moment changes.** On `ZMod 5` with `h = 1`, `Δt = 1 / 4`, `ν = b = 1`
and `xMin = -2`, the midpoint density `δ₂` vanishes at the nodes `0` and `-1`, so the moment
balances apply; the first moment changes at rate `1` and the second at rate `2`, so they are not
trivial. -/
theorem periodicFPMidpointStep_witness_moments :
    let mHalf : ZMod 5 → ℝ := fun i => if i = 2 then 1 else 0
    let m0 : ZMod 5 → ℝ := fun i =>
      mHalf i + (1 / 8 : ℝ) * periodicFPOp 1 (fun _ => 1) (fun _ => 1) mHalf i
    let m1 : ZMod 5 → ℝ := fun i =>
      mHalf i - (1 / 8 : ℝ) * periodicFPOp 1 (fun _ => 1) (fun _ => 1) mHalf i
    IsPeriodicFPMidpointStep 1 (1 / 4) (fun _ => 1) (fun _ => 1) m0 mHalf m1 ∧
      mHalf 0 = 0 ∧ mHalf (-1 : ZMod 5) = 0 ∧
      (periodicFirstMoment (-2) 1 m1 - periodicFirstMoment (-2) 1 m0) / (1 / 4) = 1 ∧
      (1 / (1 / 4 : ℝ)) * ∑ i : ZMod 5, periodicGridNode (-2) 1 i ^ 2 * (m1 i - m0 i) = 2 := by
  intro mHalf m0 m1
  obtain ⟨-, -, hzneq⟩ := zmod5_facts
  have hmH : mHalf 0 = 0 ∧ mHalf 1 = 0 ∧ mHalf 2 = 1 ∧ mHalf 3 = 0 ∧ mHalf 4 = 0 := by
    simp only [mHalf, hzneq, ↓reduceIte, and_self]
  have hstep : IsPeriodicFPMidpointStep 1 (1 / 4) (fun _ => 1) (fun _ => 1) m0 mHalf m1 := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> dsimp only [m0, m1] <;> ring
  have hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod 5) = 0 := by
    rw [show (-1 : ZMod 5) = 4 by decide]
    exact ⟨hmH.1, hmH.2.2.2.2⟩
  have hmom1 := hstep.firstMoment_balance (-2) (by norm_num) (by norm_num) hbnd
  have hmom2 := hstep.secondMoment_balance (-2) (by norm_num) (by norm_num) hbnd
  have hr1 : 1 * ∑ i : ZMod 5, (1 : ℝ) * mHalf i = 1 := by
    rw [sum_zmod5, hmH.1, hmH.2.1, hmH.2.2.1, hmH.2.2.2.1, hmH.2.2.2.2]
    norm_num
  have hv2 : ((2 : ZMod 5).val : ℝ) = 2 := by
    rw [show (2 : ZMod 5).val = 2 by decide]; norm_num
  have hr2 : 2 * 1 * ∑ i : ZMod 5, ((1 : ℝ) + periodicGridNode (-2) 1 i * 1) * mHalf i = 2 := by
    rw [sum_zmod5, hmH.1, hmH.2.1, hmH.2.2.1, hmH.2.2.2.1, hmH.2.2.2.2]
    simp only [periodicGridNode, hv2]
    norm_num
  rw [hr1] at hmom1
  rw [hr2] at hmom2
  exact ⟨hstep, hbnd.1, hbnd.2, hmom1, hmom2⟩

end Witnesses

end NumericsBase.Schemes
