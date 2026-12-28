/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Spec.Exact

/-!
# Dimension zero

The torus of dimension zero is one point of mass one, so a field is a number and there is no
gradient. The transport equation says that the density is `1`, and the Hamilton–Jacobi equation
then gives the value function. This covers `d = 0` in the three existence theorems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Papers.FerreiraGomesUcer2025.Exact

open StationaryMFGExact

theorem cubeMeasure_zero : cubeMeasure 0 = Measure.dirac (0 : Point 0) := by
  have h : UnitCube 0 = Set.univ := Set.eq_univ_of_forall fun _ i => i.elim0
  rw [cubeMeasure, h, Measure.restrict_univ, volume_pi, Measure.pi_of_empty]
  exact congrArg Measure.dirac (Subsingleton.elim _ _)

theorem isFiniteMeasure_cubeMeasure_zero : IsFiniteMeasure (cubeMeasure 0) := by
  rw [cubeMeasure_zero]
  infer_instance

/-- In dimension zero, "almost every point" means "the only point". -/
theorem ae_cubeMeasure_zero {P : Point 0 → Prop} : (∀ᵐ x ∂cubeMeasure 0, P x) ↔ P 0 := by
  rw [cubeMeasure_zero, ae_dirac_eq]
  exact eventually_pure

theorem memLp_zero_dim (p : ℝ≥0∞) (f : Field 0) : MemLp f p (cubeMeasure 0) := by
  have := isFiniteMeasure_cubeMeasure_zero
  have h : f = fun _ => f 0 := funext fun x => by rw [Subsingleton.elim x 0]
  rw [h]
  exact memLp_const _

theorem sobolev_zero_dim (p : ℝ≥0∞) (u : Field 0) (Du : Gradient 0) :
    HasSobolevGradient p u Du :=
  ⟨memLp_zero_dim p u, fun i => i.elim0, fun _ i => i.elim0⟩

theorem dot_zero_dim (p q : Point 0) : p ⬝ᵥ q = 0 := by
  simp [dotProduct]

/-- The value function in dimension zero, for the density `1`. -/
def zeroDimValue (V : Field 0) (H : Point 0 → Point 0 → ℝ → ℝ) : Field 0 :=
  fun _ => V 0 - H 0 0 1

theorem strongSolution_zero_dim (V : Field 0) (H : Point 0 → Point 0 → ℝ → ℝ)
    (DpH : Point 0 → Point 0 → ℝ → Point 0) :
    IsStrongSolution V H DpH (fun _ => 1) (zeroDimValue V H) 0 := by
  have hval : extendedH H 0 0 1 = ((V 0 - zeroDimValue V H 0 : ℝ) : WithTop ℝ) := by
    simp [extendedH, zeroDimValue]
  refine ⟨memLp_one_iff_integrable.1 (memLp_zero_dim 1 _), sobolev_zero_dim 1 _ _,
    Eventually.of_forall fun _ => zero_le_one, ?_, ?_, ?_, fun φ => ?_⟩
  · rw [show (fun x => flux DpH x ((0 : Gradient 0) x) 1) = fun _ => 0 from
      funext fun _ => Subsingleton.elim _ _]
    exact integrable_zero _ _ _
  · exact ae_cubeMeasure_zero.2 hval.le
  · exact ae_cubeMeasure_zero.2 fun _ => hval
  · simp

theorem weakSolution_zero_dim (V : Field 0) (H : Point 0 → Point 0 → ℝ → ℝ)
    (DpH : Point 0 → Point 0 → ℝ → Point 0) (hmon : HypothesisMonotone H DpH) :
    IsWeakSolution V H DpH (fun _ => 1) (zeroDimValue V H) 0 := by
  refine ⟨memLp_one_iff_integrable.1 (memLp_zero_dim 1 _), sobolev_zero_dim 1 _ _,
    Eventually.of_forall fun _ => zero_le_one, fun μ υ Dυ _ hμ _ =>
      ⟨memLp_one_iff_integrable.1 (memLp_zero_dim 1 _), integral_nonneg fun x => ?_⟩⟩
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain ⟨c, hc, hcμ⟩ := hμ
  have hμ0 : 0 < μ 0 := hc.trans_le (ae_cubeMeasure_zero.1 hcμ)
  have h := ae_cubeMeasure_zero.1 hmon.monotone 0 (μ 0) 0 1 hμ0 one_pos
  rw [dot_zero_dim, add_zero] at h
  change 0 ≤ (-υ 0 - H 0 (Dυ 0) (μ 0) + V 0) * (μ 0 - 1) + μ 0 * (_ ⬝ᵥ _) +
    (μ 0 - 1) * (υ 0 - (V 0 - H 0 0 1))
  rw [dot_zero_dim, Subsingleton.elim (Dυ 0) 0]
  linarith

end Papers.FerreiraGomesUcer2025.Exact
