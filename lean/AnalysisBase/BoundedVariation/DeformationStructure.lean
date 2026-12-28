/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationRepresentation
import AnalysisBase.BoundedVariation.DeformationConverse
import AnalysisBase.BoundedVariation.DeformationRigidGlue
import AnalysisBase.BoundedVariation.DeformationStrictEstimate

/-!
# The structure of bounded deformation on an open set

The representation of the symmetric gradient by measures (Temam, *Mathematical Problems in
Plasticity*, Chapter II, §1).

* `memBD_iff_exists_hasBDDerivative`: a field has bounded deformation on an open set exactly when
  its symmetric gradient is represented by a symmetric family of finite signed measures carried
  by the set.
* `eq_rigid_of_deformationVariation_eq_zero`: on a connected open set, an integrable field with
  zero total deformation agrees almost everywhere with a rigid displacement.
* `bd_smooth_strict_approximation`: every field of bounded deformation on an open set is the
  `L¹` limit of fields smooth on the set whose total deformations converge to its own
  (Anzellotti–Giaquinta; the proof follows Evans–Gariepy, Theorem 5.3, as in
  `smooth_strict_approximation`, with `u ⊙ ∇ζ` in place of `u ∇ζ`; see `DeformationStrictEstimate`).

The forward direction pairs `u` with the symmetric tensor `φ (eᵢ ⊗ eⱼ + eⱼ ⊗ eᵢ)/2`, which bounds
each component functional by the total deformation (`DeformationRepresentation`); the converse
bounds the total deformation by the mass of the family (`DeformationConverse`).

The kernel is found by mollifying: the mollification of `u` is smooth with zero symmetric
gradient on small balls, hence rigid there (`DeformationRigidClassical`, `DeformationRigidWeak`,
`DeformationRigidMollify`); it converges to `u` in `L¹`, and `L¹` limits of rigid displacements
are rigid (`DeformationRigidLimit`, `DeformationRigidLocal`); finally connectedness glues the
local rigid displacements into one (`DeformationRigidGlue`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A field has bounded deformation on an open set exactly when its symmetric gradient is
represented by a symmetric family of finite signed measures carried by the set. -/
theorem memBD_iff_exists_hasBDDerivative {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d} :
    MemBD Ω u ↔ ∃ ε : Fin d → Fin d → SignedMeasure (E d), HasBDDerivative Ω u ε := by
  refine ⟨fun hu => ?_, fun ⟨ε, hε⟩ => memBD_of_hasBDDerivative hε⟩
  choose c hfin hout hc using fun i j => exists_pair_measure hΩ hu i j
  refine ⟨fun i j => if i ≤ j then c i j else c j i, hu.1, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases le_total i j with h | h
    · by_cases hji : j ≤ i
      · rw [le_antisymm h hji]
      · simp [h, hji]
    · by_cases hij : i ≤ j
      · rw [le_antisymm h hij]
      · simp [h, hij]
  · intro i j
    dsimp only
    split_ifs
    · exact hfin i j
    · exact hfin j i
  · intro i j
    dsimp only
    split_ifs
    · exact hout i j
    · exact hout j i
  · intro φ i j
    by_cases h : i ≤ j
    · simp only [h, ite_true]
      exact ⟨(hc i j φ).1, (hc i j φ).2⟩
    · simp only [h, ite_false]
      refine ⟨(hc j i φ).1, ?_⟩
      have := (hc j i φ).2
      unfold bdPairing at this
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring

/-- **The kernel of `ε`.** On a connected open set, an integrable field with zero total
deformation agrees almost everywhere with a rigid displacement. -/
theorem eq_rigid_of_deformationVariation_eq_zero {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {u : E d → E d} (hu : Integrable u (volume.restrict Ω))
    (h0 : deformationVariation Ω u = 0) :
    ∃ r : E d → E d, IsRigidMotion r ∧ u =ᵐ[volume.restrict Ω] r :=
  bdKer_rigid_of_local hc fun _ hx => bdKer_local_rigid hΩ hu h0 hx

/-- **Strict approximation.** Every field of bounded deformation on an open set is the `L¹`
limit of fields smooth on the set whose total deformations converge to its own. -/
theorem bd_smooth_strict_approximation {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : MemBD Ω u) :
    ∃ v : ℕ → E d → E d,
      (∀ n, MemBD Ω (v n) ∧ ContDiffOn ℝ ∞ (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => deformationVariation Ω (v n)) atTop (𝓝 (deformationVariation Ω u)) := by
  have happ (n : ℕ) := DeformationStrict.approximation_estimate hΩ hu
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  choose v hvBD hvs hL1err hvvar using happ
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL1 : Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ => bot_le) hL1err
    simpa using ENNReal.tendsto_ofReal hε
  have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 + 1 / ((n : ℝ) + 1)) * (deformationVariation Ω u).toReal + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (deformationVariation Ω u)) := by
    have hr : Tendsto (fun n : ℕ =>
        (1 + 1 / ((n : ℝ) + 1)) * (deformationVariation Ω u).toReal + 1 / ((n : ℝ) + 1))
        atTop (𝓝 ((1 + (0 : ℝ)) * (deformationVariation Ω u).toReal + 0)) :=
      ((tendsto_const_nhds.add hε).mul_const _).add hε
    simpa only [add_zero, one_mul, ENNReal.ofReal_toReal hu.2.ne] using
      ENNReal.tendsto_ofReal hr
  refine ⟨v, fun n => ⟨hvBD n, hvs n⟩, hL1, ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le
    (deformationVariation_lowerSemicontinuous hΩ (fun n => (hvBD n).1) hu.1 hL1)
    ((limsup_le_limsup (Eventually.of_forall hvvar)).trans_eq hupper.limsup_eq)

end AnalysisBase.BoundedVariation
