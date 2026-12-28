/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationRigidLocal

/-!
# From local to global rigidity

A field that is locally almost everywhere a rigid displacement on a connected open set is almost
everywhere one rigid displacement on the whole set.

* `bdKer_rigid_eq_of_eqOn`: two rigid displacements that agree on a nonempty open set agree.
* `bdKer_rigid_of_local`: the gluing, by connectedness and a countable subcover.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

theorem IsRigidMotion.continuous {r : E d → E d} (hr : IsRigidMotion r) : Continuous r := by
  obtain ⟨a, B, -, h⟩ := hr
  rw [show r = fun x => a + B x from funext h]
  fun_prop

/-- Two rigid displacements that agree on a nonempty open set agree everywhere. -/
theorem bdKer_rigid_eq_of_eqOn {r₁ r₂ : E d → E d} (h₁ : IsRigidMotion r₁)
    (h₂ : IsRigidMotion r₂) {W : Set (E d)} (hW : IsOpen W) {y : E d} (hy : y ∈ W)
    (h : EqOn r₁ r₂ W) : r₁ = r₂ := by
  obtain ⟨a₁, B₁, -, e₁⟩ := h₁
  obtain ⟨a₂, B₂, -, e₂⟩ := h₂
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW y hy
  have hy' : a₁ + B₁ y = a₂ + B₂ y := by rw [← e₁, ← e₂]; exact h hy
  funext z
  set v : E d := z - y with hv
  set s : ℝ := δ / (2 * (‖v‖ + 1)) with hs
  have hspos : 0 < s := by positivity
  have hsv : y + s • v ∈ W := by
    apply hδW
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
    calc s * ‖v‖ ≤ s * (‖v‖ + 1) := by gcongr; linarith
      _ = δ / 2 := by rw [hs]; field_simp
      _ < δ := by linarith
  have h2 := h hsv
  rw [e₁, e₂, map_add, map_add, map_smul, map_smul] at h2
  have h3 : B₁ v = B₂ v := by
    have : s • B₁ v = s • B₂ v := by
      have e' : (a₁ + B₁ y) + s • B₁ v = (a₂ + B₂ y) + s • B₂ v := by
        rw [add_assoc, add_assoc]; exact h2
      rw [hy'] at e'
      exact add_left_cancel e'
    exact smul_right_injective _ hspos.ne' this
  have hz : z = y + v := by rw [hv]; abel
  rw [e₁, e₂, hz, map_add, map_add, h3, ← add_assoc, ← add_assoc, hy']

/-- **Gluing.** A field that is almost everywhere a rigid displacement on a ball around each
point of a connected open set is almost everywhere a single rigid displacement there. -/
theorem bdKer_rigid_of_local {Ω : Set (E d)} (hc : IsConnected Ω) {u : E d → E d}
    (hloc : ∀ x ∈ Ω, ∃ R : ℝ, 0 < R ∧ Metric.ball x R ⊆ Ω ∧
      ∃ r : E d → E d, IsRigidMotion r ∧ u =ᵐ[volume.restrict (Metric.ball x R)] r) :
    ∃ r : E d → E d, IsRigidMotion r ∧ u =ᵐ[volume.restrict Ω] r := by
  choose! R hRpos hRsub r hr hae using hloc
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  -- local constancy of the rigid displacement
  have hlc : ∀ x ∈ Ω, ∀ y ∈ Metric.ball x (R x), r y = r x := by
    intro x hx y hy
    have hyΩ : y ∈ Ω := hRsub x hx hy
    have hW : IsOpen (Metric.ball x (R x) ∩ Metric.ball y (R y)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hyW : y ∈ Metric.ball x (R x) ∩ Metric.ball y (R y) :=
      ⟨hy, Metric.mem_ball_self (hRpos y hyΩ)⟩
    have h1 : u =ᵐ[volume.restrict (Metric.ball x (R x) ∩ Metric.ball y (R y))] r x :=
      (hae x hx).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have h2 : u =ᵐ[volume.restrict (Metric.ball x (R x) ∩ Metric.ball y (R y))] r y :=
      (hae y hyΩ).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    exact (bdKer_rigid_eq_of_eqOn (hr y hyΩ) (hr x hx) hW hyW
      (Measure.eqOn_open_of_ae_eq (h2.symm.trans h1) hW (hr y hyΩ).continuous.continuousOn
        (hr x hx).continuous.continuousOn))
  -- the set where `r` is `r x₀` is open and closed in `Ω`
  set A : Set (E d) := {x | x ∈ Ω ∧ r x = r x₀} with hA
  set A' : Set (E d) := {x | x ∈ Ω ∧ r x ≠ r x₀} with hA'
  have hAo : IsOpen A := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨Metric.ball x (R x), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (hRpos x hx.1)⟩
    intro y hy
    exact ⟨hRsub x hx.1 hy, (hlc x hx.1 y hy).trans hx.2⟩
  have hA'o : IsOpen A' := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨Metric.ball x (R x), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (hRpos x hx.1)⟩
    intro y hy
    exact ⟨hRsub x hx.1 hy, by rw [hlc x hx.1 y hy]; exact hx.2⟩
  have hdisj : Disjoint A A' := Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  have hcov : Ω ⊆ A ∪ A' := fun x hx => by
    by_cases h : r x = r x₀
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hΩA : Ω ⊆ A :=
    hc.isPreconnected.subset_left_of_subset_union hAo hA'o hdisj hcov ⟨x₀, hx₀, hx₀, rfl⟩
  refine ⟨r x₀, hr x₀ hx₀, ?_⟩
  -- a countable subcover
  obtain ⟨T, hTΩ, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => Metric.ball x (R x)) (s := Ω) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hRpos x hx)))
  have hall : ∀ᵐ x ∂(volume.restrict (⋃ y ∈ T, Metric.ball y (R y))), u x = r x₀ x := by
    rw [ae_restrict_biUnion_iff _ hTc]
    intro y hy
    have : r y = r x₀ := (hΩA (hTΩ hy)).2
    have h := hae y (hTΩ hy)
    rw [this] at h
    exact h
  exact ae_restrict_of_ae_restrict_of_subset hTcov hall

end AnalysisBase.BoundedVariation
