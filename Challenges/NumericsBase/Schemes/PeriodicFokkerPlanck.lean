/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.PeriodicFokkerPlanck

/-!
# Challenge: the periodic finite-difference Fokker–Planck scheme with a midpoint step

Targets from `NumericsBase.Schemes.PeriodicFokkerPlanck`: adjointness and zero column sums of the
centred Fokker–Planck operator, mass conservation and positivity of a midpoint step under the
Péclet and CFL conditions, the first and second moment balances (which assume that the midpoint
density vanishes at the nodes `0` and `-1`), and mass conservation and positivity of the
two-dimensional Strang splitting, and two witnesses that the hypotheses can be met. Each statement
is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Matrix

noncomputable section

namespace NumericsBase.Schemes

/-- The matrix `periodicFPMatrix h ν b` represents the operator `periodicFPOp h ν b`. -/
theorem periodicFPMatrix_mulVec {N : ℕ} [NeZero N] (h : ℝ) (ν b m : ZMod N → ℝ) :
    periodicFPMatrix h ν b *ᵥ m = periodicFPOp h ν b m := by
  sorry

/-- **Discrete adjointness.** For all grid functions `U, m`,
`∑ᵢ Uᵢ (L_FP m)ᵢ = ∑ᵢ (L_HJB U)ᵢ mᵢ`. -/
theorem periodicFPOp_adjoint {N : ℕ} [NeZero N] (h : ℝ) (ν b U m : ZMod N → ℝ) :
    ∑ i : ZMod N, U i * periodicFPOp h ν b m i =
      ∑ i : ZMod N, periodicHJBOp h ν b U i * m i := by
  sorry

/-- The Fokker–Planck operator sums to zero. -/
theorem sum_periodicFPOp {N : ℕ} [NeZero N] (h : ℝ) (ν b m : ZMod N → ℝ) :
    ∑ i : ZMod N, periodicFPOp h ν b m i = 0 := by
  sorry

/-- Every column sum of `periodicFPMatrix h ν b` is zero. -/
theorem sum_col_periodicFPMatrix {N : ℕ} [NeZero N] (h : ℝ) (ν b : ZMod N → ℝ) (j : ZMod N) :
    ∑ i : ZMod N, periodicFPMatrix h ν b i j = 0 := by
  sorry

/-- **Mass conservation.** A midpoint step with `Δt ≠ 0` conserves the discrete mass. -/
theorem IsPeriodicFPMidpointStep.mass_eq {N : ℕ} [NeZero N] {h Δt : ℝ} (hΔt : Δt ≠ 0)
    {ν b m0 mHalf m1 : ZMod N → ℝ} (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) :
    periodicMass h m1 = periodicMass h m0 := by
  sorry

/-- The Péclet condition `h |b| / 2 ≤ ν` holds for the stabilized viscosity. -/
theorem periodicGridViscosity_peclet (h ν b : ℝ) : h * |b| / 2 ≤ periodicGridViscosity h ν b := by
  sorry

/-- **Half-step positivity.** If `h, Δt > 0` and `h |b_j| / 2 ≤ ν_j` at every node, then
`0 ≤ m0` implies `0 ≤ mHalf`, with no condition on `Δt`. -/
theorem IsPeriodicFPMidpointStep.half_nonneg {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : 0 < h)
    (hΔt : 0 < Δt) {ν b m0 mHalf m1 : ZMod N → ℝ} (hPec : ∀ j, h * |b j| / 2 ≤ ν j)
    (hm0 : ∀ i, 0 ≤ m0 i) (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) :
    ∀ i, 0 ≤ mHalf i := by
  sorry

/-- **Full-step positivity.** Under the Péclet condition `h |b_j| / 2 ≤ ν_j` and the CFL
condition `Δt ν_j / h² ≤ 1`, with `h, Δt > 0`, `0 ≤ m0` implies `0 ≤ m1`. -/
theorem IsPeriodicFPMidpointStep.nonneg {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : 0 < h)
    (hΔt : 0 < Δt) {ν b m0 mHalf m1 : ZMod N → ℝ} (hPec : ∀ j, h * |b j| / 2 ≤ ν j)
    (hCFL : ∀ j, Δt * ν j / h ^ 2 ≤ 1) (hm0 : ∀ i, 0 ≤ m0 i)
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1) : ∀ i, 0 ≤ m1 i := by
  sorry

/-- The centred and second differences are exact on `x_i` and `x_i²` at the nodes
`i ≠ 0, -1`, where the neighbours `i ± 1` have representatives `i.val ± 1`. -/
theorem periodicCentralDiff_laplacian_quad_interior {N : ℕ} [NeZero N] (xMin : ℝ) {h : ℝ}
    (hh : h ≠ 0) {i : ZMod N} (hi0 : i ≠ 0) (hi1 : i ≠ (-1 : ZMod N)) :
    periodicCentralDiff h (fun j => periodicGridNode xMin h j) i = 1 ∧
      periodicLaplacian h (fun j => periodicGridNode xMin h j) i = 0 ∧
      periodicCentralDiff h (fun j => periodicGridNode xMin h j ^ 2) i =
        2 * periodicGridNode xMin h i ∧
      periodicLaplacian h (fun j => periodicGridNode xMin h j ^ 2) i = 2 := by
  sorry

/-- **First-moment balance.** If the midpoint density vanishes at the nodes `0` and `-1`, then
`(M₁(m1) - M₁(m0)) / Δt = h ∑ᵢ bᵢ mHalfᵢ`, where `M₁(m) = h ∑ᵢ xᵢ mᵢ`. -/
theorem IsPeriodicFPMidpointStep.firstMoment_balance {N : ℕ} [NeZero N] (xMin : ℝ) {h Δt : ℝ}
    (hh : h ≠ 0) (hΔt : Δt ≠ 0) {ν b m0 mHalf m1 : ZMod N → ℝ}
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)
    (hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod N) = 0) :
    (periodicFirstMoment xMin h m1 - periodicFirstMoment xMin h m0) / Δt =
      h * ∑ i : ZMod N, b i * mHalf i := by
  sorry

/-- **Second-moment balance.** If the midpoint density vanishes at the nodes `0` and `-1`, then
`(h / Δt) ∑ᵢ xᵢ² (m1ᵢ - m0ᵢ) = 2 h ∑ᵢ (νᵢ + xᵢ bᵢ) mHalfᵢ`. -/
theorem IsPeriodicFPMidpointStep.secondMoment_balance {N : ℕ} [NeZero N] (xMin : ℝ) {h Δt : ℝ}
    (hh : h ≠ 0) (hΔt : Δt ≠ 0) {ν b m0 mHalf m1 : ZMod N → ℝ}
    (hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1)
    (hbnd : mHalf 0 = 0 ∧ mHalf (-1 : ZMod N) = 0) :
    (h / Δt) * ∑ i : ZMod N, periodicGridNode xMin h i ^ 2 * (m1 i - m0 i) =
      2 * h * ∑ i : ZMod N, (ν i + periodicGridNode xMin h i * b i) * mHalf i := by
  sorry

/-- **Mass conservation of the Strang step.** -/
theorem IsPeriodicStrangStep2D.mass_eq {N : ℕ} [NeZero N] {h Δt : ℝ} (hh : h ≠ 0) (hΔt : Δt ≠ 0)
    {ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1 mHalf3 : ZMod N → ZMod N → ℝ}
    (hstep : IsPeriodicStrangStep2D h Δt ν₁ b₁ ν₂ b₂ ν₁' b₁' m0 m13 mHalf1 m23 mHalf2 m1
      mHalf3) :
    periodicMass2D h m1 = periodicMass2D h m0 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end NumericsBase.Schemes
