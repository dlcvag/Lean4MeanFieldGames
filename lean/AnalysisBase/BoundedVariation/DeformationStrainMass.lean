/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationRepresentation
import AnalysisBase.BoundedVariation.DeformationConverse
import AnalysisBase.BoundedVariation.BoxBVTestExt
import AnalysisBase.BoundedVariation.DeformationTraceBound

/-! # The strain measures are unique and bounded by the total deformation

If `u` has symmetric gradient `ε` on an open set `Ω` (`HasBDDerivative`), the family `ε` is unique
(a finite signed measure carried by `Ω` is determined by its integrals against smooth tests), and
each `|εᵢⱼ|(ℝ^d)` is at most the total deformation `|ε(u)|(Ω)`: the measure produced by
Hahn–Banach in `exists_pair_measure` has mass at most the norm of the functional, which is at
most `deformationVariation Ω u` (`bdPairing_le`).

* `exists_pair_measure_le`: `exists_pair_measure` with the bound on the mass.
* `HasBDDerivative.unique`: the strain family is unique.
* `HasBDDerivative.variation_le`: `|εᵢⱼ|(ℝ^d) ≤ |ε(u)|(Ω)`.
* `HasBDDerivative.strainMass_le`: `∑ᵢⱼ |εᵢⱼ|(ℝ^d) ≤ d² |ε(u)|(Ω)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **A measure for one component, with its mass bounded.** The measure of `exists_pair_measure`
can be taken with mass at most `|ε(u)|(Ω)`. -/
theorem exists_pair_measure_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d} (hu : MemBD Ω u)
    (i j : Fin d) :
    ∃ ν : SignedMeasure (E d), ν.variation univ ≤ deformationVariation Ω u ∧
      ν.variation Ωᶜ = 0 ∧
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
  have : IsFiniteMeasure D.variation := ⟨hfin⟩
  have hmass : (D.restrict Ω).variation univ ≤ D.variation univ := by
    rw [VectorMeasure.variation_restrict hΩ.measurableSet, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ Ω)
  refine ⟨D.restrict Ω, hmass.trans hD, ?_, fun φ => ?_⟩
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

/-- **The strain family is unique.** -/
theorem HasBDDerivative.unique {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    {ε ε' : Fin d → Fin d → SignedMeasure (E d)} (h : HasBDDerivative Ω u ε)
    (h' : HasBDDerivative Ω u ε') : ε = ε' := by
  funext i j
  refine boxBV_signed_eq_of_smooth_tests hΩ (h.2.2.2.1 i j) (h'.2.2.2.1 i j)
    fun ψ hψ hc hs => ?_
  have e1 := (h.2.2.2.2 ⟨ψ, hψ, hc, hs⟩ i j).2
  have e2 := (h'.2.2.2.2 ⟨ψ, hψ, hc, hs⟩ i j).2
  simp only at e1 e2
  linarith

/-- **The mass of each strain measure is at most the total deformation.** -/
theorem HasBDDerivative.variation_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (h : HasBDDerivative Ω u ε) (i j : Fin d) :
    (ε i j).variation univ ≤ deformationVariation Ω u := by
  obtain ⟨ν, hν, hνout, hνc⟩ := exists_pair_measure_le hΩ (memBD_of_hasBDDerivative h) i j
  have : ε i j = ν := by
    refine boxBV_signed_eq_of_smooth_tests hΩ (h.2.2.2.1 i j) hνout fun ψ hψ hc hs => ?_
    have e1 := (h.2.2.2.2 ⟨ψ, hψ, hc, hs⟩ i j).2
    have e2 := (hνc ⟨ψ, hψ, hc, hs⟩).2
    simp only at e1 e2
    unfold bdPairing at e2
    linarith
  rw [this]
  exact hν

/-- **The total mass of the strain is at most `d²` times the total deformation.** -/
theorem HasBDDerivative.strainMass_le {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (h : HasBDDerivative Ω u ε) :
    strainMass ε ≤ (d : ℝ) ^ 2 * (deformationVariation Ω u).toReal := by
  have hfin : deformationVariation Ω u ≠ ⊤ := (memBD_of_hasBDDerivative h).2.ne
  have hij : ∀ i j, ((ε i j).variation univ).toReal ≤ (deformationVariation Ω u).toReal :=
    fun i j => ENNReal.toReal_mono hfin (h.variation_le hΩ i j)
  unfold strainMass
  calc ∑ i, ∑ j, ((ε i j).variation univ).toReal
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, (deformationVariation Ω u).toReal :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
    _ = (d : ℝ) ^ 2 * (deformationVariation Ω u).toReal := by
        simp [Finset.sum_const, sq, mul_assoc]

end AnalysisBase.BoundedVariation
