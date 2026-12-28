/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation

/-!
# Limits of rigid displacements

The rigid displacements on a bounded measurable set form a finite-dimensional, hence closed,
subspace of `L¹`. So an `L¹` limit of rigid displacements is almost everywhere a rigid
displacement.

* `bdKerSkew d`: the skew-adjoint operators, a submodule of `E d →L[ℝ] E d`.
* `bdKer_ae_rigid_of_tendsto`: the closedness statement.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The skew-adjoint operators on `E d`. -/
def bdKerSkew (d : ℕ) : Submodule ℝ (E d →L[ℝ] E d) where
  carrier := {B | ∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫}
  add_mem' := by
    intro A B hA hB x y
    simp only [add_apply, inner_add_left, inner_add_right, hA x y, hB x y]
    ring
  zero_mem' := by intro x y; simp
  smul_mem' := by
    intro c A hA x y
    simp only [smul_apply, inner_smul_left, inner_smul_right, hA x y]
    simp

theorem bdKer_memLp_affine {V : Set (E d)} (hV : MeasurableSet V) (hb : Bornology.IsBounded V)
    (a : E d) (B : E d →L[ℝ] E d) : MemLp (fun x => a + B x) 1 (volume.restrict V) := by
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E d)
  refine MemLp.of_bound (by fun_prop) (‖a‖ + ‖B‖ * R) ?_
  filter_upwards [ae_restrict_mem hV] with x hx
  have h1 : ‖x‖ ≤ R := by simpa using hR hx
  calc ‖a + B x‖ ≤ ‖a‖ + ‖B x‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖B‖ * ‖x‖ := by gcongr; exact B.le_opNorm x
    _ ≤ ‖a‖ + ‖B‖ * R := by gcongr

/-- **Limits of rigid displacements.** An `L¹` limit on a bounded measurable set of rigid
displacements is almost everywhere a rigid displacement. -/
theorem bdKer_ae_rigid_of_tendsto {V : Set (E d)} (hV : MeasurableSet V)
    (hb : Bornology.IsBounded V) {w : ℕ → E d → E d} {u : E d → E d}
    (hw : ∀ n, IsRigidMotion (w n)) (hu : Integrable u (volume.restrict V))
    (hlim : Tendsto (fun n => eLpNorm (fun x => w n x - u x) 1 (volume.restrict V)) atTop
      (𝓝 0)) :
    ∃ r, IsRigidMotion r ∧ u =ᵐ[volume.restrict V] r := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let T : (E d × (E d →L[ℝ] E d)) →ₗ[ℝ] Lp (E d) 1 (volume.restrict V) :=
    { toFun := fun p => (bdKer_memLp_affine hV hb p.1 p.2).toLp _
      map_add' := fun p q => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (bdKer_memLp_affine hV hb (p + q).1 (p + q).2),
          MemLp.coeFn_toLp (bdKer_memLp_affine hV hb p.1 p.2),
          MemLp.coeFn_toLp (bdKer_memLp_affine hV hb q.1 q.2),
          Lp.coeFn_add ((bdKer_memLp_affine hV hb p.1 p.2).toLp _)
            ((bdKer_memLp_affine hV hb q.1 q.2).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4]
        simp only [Pi.add_apply, h2, h3]
        simp only [Prod.fst_add, Prod.snd_add, add_apply]
        abel
      map_smul' := fun c p => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (bdKer_memLp_affine hV hb (c • p).1 (c • p).2),
          MemLp.coeFn_toLp (bdKer_memLp_affine hV hb p.1 p.2),
          Lp.coeFn_smul c ((bdKer_memLp_affine hV hb p.1 p.2).toLp _)] with x h1 h2 h3
        rw [h1]
        simp only [RingHom.id_apply]
        rw [h3]
        simp only [Pi.smul_apply, h2, Prod.smul_fst, Prod.smul_snd, smul_apply, smul_add] }
  set P : Submodule ℝ (E d × (E d →L[ℝ] E d)) := Submodule.prod ⊤ (bdKerSkew d) with hP
  set S : Submodule ℝ (Lp (E d) 1 (volume.restrict V)) := LinearMap.range (T ∘ₗ P.subtype)
    with hS
  have hSclosed : IsClosed (S : Set (Lp (E d) 1 (volume.restrict V))) :=
    Submodule.closed_of_finiteDimensional S
  have hmemu : MemLp u 1 (volume.restrict V) := memLp_one_iff_integrable.2 hu
  have hwm : ∀ n, MemLp (w n) 1 (volume.restrict V) := by
    intro n
    obtain ⟨a, B, -, hr⟩ := hw n
    have : w n = fun x => a + B x := funext hr
    rw [this]
    exact bdKer_memLp_affine hV hb a B
  have hmem : ∀ n, (hwm n).toLp (w n) ∈ S := by
    intro n
    obtain ⟨a, B, hB, hr⟩ := hw n
    refine ⟨⟨(a, B), ⟨trivial, hB⟩⟩, ?_⟩
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (bdKer_memLp_affine hV hb a B), MemLp.coeFn_toLp (hwm n)]
      with x h1 h2
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, T, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [h1, h2, hr]
  have htend : Tendsto (fun n => (hwm n).toLp (w n)) atTop (𝓝 (hmemu.toLp u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hwm n), MemLp.coeFn_toLp hmemu] with x h1 h2
    simp [h1, h2]
  obtain ⟨⟨⟨a, B⟩, ha, hB⟩, hy⟩ := hSclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  refine ⟨fun x => a + B x, ⟨a, B, hB, fun x => rfl⟩, ?_⟩
  have := congrArg (fun f : Lp (E d) 1 (volume.restrict V) => (f : E d → E d)) hy
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, T, LinearMap.coe_mk,
    AddHom.coe_mk] at this
  filter_upwards [MemLp.coeFn_toLp (bdKer_memLp_affine hV hb a B), MemLp.coeFn_toLp hmemu,
    Filter.EventuallyEq.of_eq this] with x h1 h2 h3
  rw [← h2, ← h3, h1]

end AnalysisBase.BoundedVariation
