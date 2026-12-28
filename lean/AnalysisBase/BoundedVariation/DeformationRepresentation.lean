/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationFunctional

/-! # Measures representing the symmetric gradient of a field of bounded deformation

For `u ∈ BD(Ω)` and a pair `(i, j)` the functional `-bdPairing` on smooth tests supported in `Ω`
is bounded by `|ε(u)|(Ω)` in the supremum norm (`abs_bdPairing_le`). Hahn–Banach extends it to
bounded continuous functions, `exists_signedMeasure_of_functional` represents the extension by a
signed measure, and restriction to `Ω` carries it by `Ω`. This adapts the proof of
`exists_sharp_gradient` in `AnalysisBase.BoundedVariation.DerivativeInterface`.

* `exists_pair_measure`: the signed measure `εᵢⱼ` for one pair `(i, j)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The subspace of bounded smooth functions with compact support inside the domain. -/
def bdTests (d : ℕ) (Ω : Set (E d)) : Submodule ℝ (E d →ᵇ ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩

/-- The pairing of `u` with a test, as a linear functional on `bdTests`, with sign reversed. -/
noncomputable def bdFunctional {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (i j : Fin d) : bdTests d Ω →ₗ[ℝ] ℝ where
  toFun f := -bdPairing Ω u i j f.val
  map_add' f g := by
    have h := bdPairing_add hu f.property.1 f.property.2.1 g.property.1 g.property.2.1 i j
    change -bdPairing Ω u i j (fun y => f.val y + g.val y) = _
    rw [h]; ring
  map_smul' c f := by
    have h := bdPairing_smul (Ω := Ω) (u := u) f.property.1 c i j
    change -bdPairing Ω u i j (fun y => c * f.val y) = _
    rw [h]; simp

/-- A unit test has pairing at most the total deformation. -/
theorem bdPairing_le {Ω : Set (E d)} {u : E d → E d} (hu : MemBD Ω u) (i j : Fin d)
    {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω)
    (hb : ∀ x, |f x| ≤ 1) :
    bdPairing Ω u i j f ≤ (deformationVariation Ω u).toReal := by
  have h := le_iSup (fun Φ : SymUnitTensorField d Ω =>
    ENNReal.ofReal (∫ x in Ω, ∑ k, ∑ l, u x k * coordDeriv (Φ.val k l) l x))
    (bdTensorOf f hf hc hs hb i j)
  rw [pairing_bdTensorOf f hf hc hs hb i j] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp h

theorem abs_bdFunctional_le {Ω : Set (E d)} {u : E d → E d} (hu : MemBD Ω u) (i j : Fin d)
    (f : bdTests d Ω) (hf : ‖f‖ ≤ 1) :
    |bdFunctional hu.1 i j f| ≤ (deformationVariation Ω u).toReal := by
  have hb : ∀ x, |f.val x| ≤ 1 := fun x => by
    have := f.val.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    exact this.trans hf
  rw [abs_le]
  constructor
  · have h := bdPairing_le hu i j (f := f.val) f.property.1 f.property.2.1 f.property.2.2 hb
    change -(deformationVariation Ω u).toReal ≤ -bdPairing Ω u i j f.val
    linarith
  · have h := bdPairing_le hu i j (f := fun y => -f.val y) f.property.1.neg
      f.property.2.1.neg (by simpa only [tsupport_fun_neg] using f.property.2.2)
      (fun x => by simpa using hb x)
    rw [bdPairing_neg f.property.1] at h
    change -bdPairing Ω u i j f.val ≤ _
    exact h

theorem bdFunctional_bound {Ω : Set (E d)} {u : E d → E d} (hu : MemBD Ω u) (i j : Fin d)
    (f : bdTests d Ω) :
    ‖bdFunctional hu.1 i j f‖ ≤ (deformationVariation Ω u).toReal * ‖f‖ := by
  have h := LinearMap.bound_of_ball_bound' (E := bdTests d Ω) (𝕜 := ℝ) (r := 1) one_pos
    (deformationVariation Ω u).toReal (bdFunctional hu.1 i j)
    (fun g hg => by
      have hg' : ‖g‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
      rw [Real.norm_eq_abs]
      exact abs_bdFunctional_le hu i j g hg') f
  simpa only [div_one] using h

/-- **A measure for one component.** If `u` has bounded deformation on an open set `Ω`, then for
each pair `(i, j)` there is a finite signed measure carried by `Ω` with
`∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 = -∫ φ dν` for every smooth test `φ` supported in `Ω`. -/
theorem exists_pair_measure {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d} (hu : MemBD Ω u)
    (i j : Fin d) :
    ∃ ν : SignedMeasure (E d), ν.variation univ < ⊤ ∧ ν.variation Ωᶜ = 0 ∧
      ∀ φ : SmoothTest d Ω, ν.Integrable φ.val ∧
        bdPairing Ω u i j φ.val = -(∫ᵛ x, φ.val x ∂• ν) := by
  let F : bdTests d Ω →L[ℝ] ℝ := LinearMap.mkContinuous (bdFunctional hu.1 i j)
    (deformationVariation Ω u).toReal (bdFunctional_bound hu i j)
  obtain ⟨L, hLF, hn⟩ := exists_extension_norm_eq (bdTests d Ω) F
  have hLC : ‖L‖ ≤ (deformationVariation Ω u).toReal := by
    rw [hn]
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  obtain ⟨D, hD, hrep⟩ := exists_signedMeasure_of_functional L ENNReal.toReal_nonneg hLC
  rw [ENNReal.ofReal_toReal hu.2.ne] at hD
  have hfin : D.variation univ < ⊤ := hD.trans_lt hu.2
  let : IsFiniteMeasure D.variation := ⟨hfin⟩
  have hmass : (D.restrict Ω).variation univ ≤ D.variation univ := by
    rw [VectorMeasure.variation_restrict hΩ.measurableSet, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ Ω)
  refine ⟨D.restrict Ω, hmass.trans_lt hfin, ?_, fun φ => ?_⟩
  · rw [VectorMeasure.variation_restrict hΩ.measurableSet]
    rw [Measure.restrict_apply hΩ.measurableSet.compl]
    simp
  · refine ⟨φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact, ?_⟩
    have hzero : ∀ x, x ∉ Ω → φ.val x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
    rw [VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      hΩ.measurableSet hzero]
    let ψc : CompactlySupportedContinuousMap (E d) ℝ :=
      ⟨⟨φ.val, φ.smooth.continuous⟩, φ.compact⟩
    let ψ : bdTests d Ω := ⟨ψc.toBoundedContinuousFunction, φ.smooth, φ.compact, φ.inside⟩
    have h1 : (∫ᵛ x, φ.val x ∂•D) = L ψ.val := hrep ψ.val φ.compact
    rw [h1, hLF ψ]
    change _ = -(-bdPairing Ω u i j φ.val)
    rw [neg_neg]

end AnalysisBase.BoundedVariation
