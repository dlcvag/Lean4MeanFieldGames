/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity

/-!
# Measures on the torus are determined by smooth periodic tests

Smooth periodic functions separate the points of the torus, so they determine every finite Borel
measure by their integrals, with no absolute continuity with respect to Haar measure required
(`measure_eq_of_smoothPeriodic`). The same holds for signed measures, including singular ones
(`signedMeasure_eq_zero_of_smoothPeriodic`).

These results were moved here from `AnalysisBase.BoundedVariation.SectionalBridge` so that
modules below it can use them; their names are unchanged and stay in the
`AnalysisBase.BoundedVariation` namespace.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.BoundedVariation

private theorem smoothPeriodic_separates {d : ℕ}
    {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) :
    ∃ φ : SmoothPeriodic d, φ.toTorus x ≠ φ.toTorus y := by
  let φ : SmoothPeriodic d := {
    toFun := fun z => Real.exp (∑ i : Fin d,
      (Real.cos (2 * Real.pi * (z i - torusSection d x i)) - 1))
    smooth := by fun_prop
    periodic := by
      intro k z
      apply congrArg Real.exp
      apply Finset.sum_congr rfl
      intro i _
      change Real.cos (2 * Real.pi * (z i + (k i : ℝ) - torusSection d x i)) - 1 = _
      rw [show 2 * Real.pi * (z i + (k i : ℝ) - torusSection d x i) =
        2 * Real.pi * (z i - torusSection d x i) + (k i : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi] }
  refine ⟨φ, fun heq => hxy ?_⟩
  have hs : (∑ i : Fin d,
      (Real.cos (2 * Real.pi * (torusSection d y i - torusSection d x i)) - 1)) = 0 := by
    apply Real.exp_injective
    simpa [φ, SmoothPeriodic.toTorus] using heq.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      sub_nonpos.mpr (Real.cos_le_one
        (2 * Real.pi * (torusSection d y i - torusSection d x i))))).mp hs
  have hqx : torusQuotient d (torusSection d x) = x := (cellEquiv d).symm_apply_apply x
  have hqy : torusQuotient d (torusSection d y) = y := (cellEquiv d).symm_apply_apply y
  rw [← hqx, ← hqy]
  ext i
  change ((torusSection d x i : ℝ) : UnitAddCircle) =
    ((torusSection d y i : ℝ) : UnitAddCircle)
  symm
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp (hterm i (by simp)))
  refine ⟨n, ?_⟩
  have he : (n : ℝ) = torusSection d y i - torusSection d x i := by
    nlinarith [Real.pi_pos]
  simpa only [zsmul_eq_mul, mul_one] using he

/-- Smooth periodic tests determine arbitrary finite Borel measures on the torus;
no absolute continuity with respect to Haar measure is required. -/
theorem measure_eq_of_smoothPeriodic {d : ℕ}
    (P N : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure N]
    (h : ∀ φ : SmoothPeriodic d, ∫ x, φ.toTorus x ∂P = ∫ x, φ.toTorus x ∂N) :
    P = N := by
  let A : StarSubalgebra ℝ (BoundedContinuousFunction (UnitAddTorus (Fin d)) ℝ) := {
    carrier := {f | ContDiff ℝ ∞ (fun x => f (torusQuotient d x))}
    zero_mem' := by
      change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ))
      exact contDiff_const
    one_mem' := by
      change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
      exact contDiff_const
    add_mem' := by
      intro f g hf hg
      change ContDiff ℝ ∞ (fun x => f (torusQuotient d x)) at hf
      change ContDiff ℝ ∞ (fun x => g (torusQuotient d x)) at hg
      simpa only [mem_ofPred_eq, BoundedContinuousFunction.add_apply] using hf.add hg
    mul_mem' := by
      intro f g hf hg
      change ContDiff ℝ ∞ (fun x => f (torusQuotient d x)) at hf
      change ContDiff ℝ ∞ (fun x => g (torusQuotient d x)) at hg
      simpa only [mem_ofPred_eq, BoundedContinuousFunction.mul_apply] using hf.mul hg
    algebraMap_mem' := fun r => by
      simp only [mem_ofPred_eq, BoundedContinuousFunction.algebraMap_apply]
      exact contDiff_const
    star_mem' := fun hf => by simpa using hf }
  apply MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A)
  · intro x y hxy
    obtain ⟨φ, hφ⟩ := smoothPeriodic_separates hxy
    let f := BoundedContinuousFunction.mkOfCompact
      ⟨φ.toTorus, AnalysisBase.Sobolev.TorusDensity.continuous_toTorus φ⟩
    have hf : f ∈ A := by
      change ContDiff ℝ ∞ (fun z => φ.toTorus (torusQuotient d z))
      simpa only [φ.toTorus_lift] using φ.smooth
    exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hφ⟩
  · intro f hf
    let φ : SmoothPeriodic d := {
      toFun := fun z => f (torusQuotient d z)
      smooth := hf
      periodic := fun k z => congrArg f (torusQuotient_integer d z k) }
    have heq : φ.toTorus = f := by
      funext x
      exact congrArg f ((cellEquiv d).symm_apply_apply x)
    simpa only [heq] using h φ

/-- Smooth periodic tests also determine signed measures, including singular ones. -/
theorem signedMeasure_eq_zero_of_smoothPeriodic {d : ℕ}
    (μ : SignedMeasure (UnitAddTorus (Fin d)))
    (h : ∀ φ : SmoothPeriodic d, (∫ᵛ x, φ.toTorus x ∂•μ) = 0) : μ = 0 := by
  let P := μ.toJordanDecomposition.posPart
  let N := μ.toJordanDecomposition.negPart
  have he : P.toSignedMeasure - N.toSignedMeasure = μ :=
    μ.toSignedMeasure_toJordanDecomposition
  have hPN : P = N := by
    apply measure_eq_of_smoothPeriodic
    intro φ
    have hc := AnalysisBase.Sobolev.TorusDensity.continuous_toTorus φ
    have hp : P.toSignedMeasure.Integrable φ.toTorus := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := P)
    have hn : N.toSignedMeasure.Integrable φ.toTorus := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := N)
    have hh := h φ
    have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
        (ContinuousLinearMap.lsmul ℝ ℝ).flip := by ext; simp
    change VectorMeasure.integral μ φ.toTorus (ContinuousLinearMap.lsmul ℝ ℝ) = 0 at hh
    rw [hflip, ← he, VectorMeasure.integral_sub_vectorMeasure hp hn,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure] at hh
    exact sub_eq_zero.mp hh
  rw [← he]
  simp [hPN]

end AnalysisBase.BoundedVariation
