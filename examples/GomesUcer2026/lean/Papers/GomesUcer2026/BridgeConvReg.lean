/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderRn
import Papers.GomesUcer2026.BridgeEnergy
import Papers.GomesUcer2026.Spec.Definitions

/-!
# `SolutionRegularity ⇒ FourBounds`: the challenge's bounds read on the cylinder

The Challenge-to-Lean direction of `BridgeEnergy.lean`. For the challenge's functions `m`, `Du`,
`ν` on the cube cylinder (arbitrary outside the cell), the proofs' functions are the restrictions
through the section `m ∘ cylSecIco`, `toLp ∘ Du ∘ cylSecIco`, and `τ = signedToTorus d ν`.

* the negative Jordan part of `τ` has the density `max(-ν_ac, 0) ∘ cylSecIco`
  (`negPart_eq_withDensity_of_singularPart_nonneg_signedToCube`, `singularPartNonneg_...`);
* the shifted energy: for a torus point `y'`, the challenge's integral at `y = cubeSecIco y'` is
  the integral of the proofs' energy composed with `Θ`; the Euclidean norm is at most `√d` times
  the supremum norm, so the constant is `max 0 (√d^α K)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation
open AnalysisBase.Sobolev.CylinderGluing (cylinderMeasure_sub_le cylinderMeasure_sub_eq)

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic

variable {d : ℕ}

theorem cubeQ_sub (d : ℕ) (x y : Fin d → ℝ) : cubeQ d (x - y) = cubeQ d x - cubeQ d y := by
  funext i
  simp [cubeQ]

/-- The section of the shifted point is the fractional part. -/
theorem cylSecIco_chalShift (s : ℝ) (y : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    cylSecIco d (z.1 - s, cubeQ d z.2 - cubeQ d y) =
      (z.1 - s, fun i => Int.fract (z.2 i - y i)) := by
  rw [← cubeQ_sub, cylSecIco_apply]
  refine Prod.ext rfl ?_
  change cubeSecIco d (cubeQ d (z.2 - y)) = _
  rw [cubeSecIco_cubeQ]
  rfl

/-- **`SolutionRegularity ⇒ FourBounds`**, for the restrictions through the section. -/
theorem fourBounds_of_chal {T α β : ℝ} (hα : 0 ≤ α) {m : STField d} {Du : STGradient d}
    {ν : SignedMeasure (SpaceTime d)} (hcar : CarriedByCell T ν)
    (hm0 : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z) (h : SolutionRegularity T α β m Du ν) :
    FourBounds T α β (fun w => m (cylSecIco d w))
      (fun w => WithLp.toLp 2 (Du (cylSecIco d w))) (signedToTorus d ν) := by
  obtain ⟨hm, hg, hsing, hneg, K, hK⟩ := h
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  have hm0' : ∀ᵐ w ∂cylinderMeasure d T, 0 ≤ m (cylSecIco d w) :=
    (cylSecIco_ae_iff (T := T) (fun z => 0 ≤ m z)).2 hm0
  refine ⟨(cylSecIco_memLp_iff (T := T) m _).2 hm, ?_, ?_, ?_⟩
  · refine memLp_piLp_iff.2 fun i => ?_
    exact (cylSecIco_memLp_iff (T := T) (fun z => Du z i) _).2 (hg i)
  · have hs : ∀ A : Set (ℝ × (Fin d → ℝ)), MeasurableSet A →
        0 ≤ (signedToCube d (signedToTorus d ν)).singularPart
          (volume : Measure (ℝ × (Fin d → ℝ))) A := by
      rw [hνeq]
      exact hsing
    have hd := negPart_eq_withDensity_of_singularPart_nonneg_signedToCube (T := T)
      (signedToTorus d ν) hτ hs
    rw [hνeq] at hd
    refine ⟨fun w => max (-(ν.rnDeriv volume (cylSecIco d w))) 0,
      Eventually.of_forall fun w => le_max_right _ _, ?_, ?_⟩
    · exact (cylSecIco_memLp_iff (T := T)
        (fun z => max (-(timeDerivAC ν z)) 0) _).2 hneg
    · rw [hd]
      congr 1
      funext w
      beta_reduce
      rcases le_total (-(ν.rnDeriv volume (cylSecIco d w))) 0 with h0 | h0
      · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
      · rw [max_eq_left h0]
  · refine ⟨max 0 (Real.sqrt d ^ α * K), le_max_left _ _, ?_⟩
    intro s hs y'
    obtain ⟨hI, hle⟩ := hK s hs (cubeSecIco d y')
    have hmono : cylinderMeasure d (T - s) ≤ cylinderMeasure d T := cylinderMeasure_sub_le hs.1
    have hΘ : MeasurePreserving (fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - y'))
        (volume.restrict (Ioo s T ×ˢ cubeIco d)) (cylinderMeasure d (T - s)) := by
      have := measurePreserving_chalShift (d := d) T s (cubeSecIco d y')
      rwa [cubeQ_cubeSecIco] at this
    have hgm : MemLp (fun w : ℝ × UnitAddTorus (Fin d) =>
        (WithLp.toLp 2 (Du (cylSecIco d w)) : E d)) (ENNReal.ofReal α) (cylinderMeasure d T) := by
      refine memLp_piLp_iff.2 fun i => ?_
      exact (cylSecIco_memLp_iff (T := T) (fun z => Du z i) _).2 (hg i)
    set L : ℝ × UnitAddTorus (Fin d) → ℝ := fun w =>
      m (cylSecIco d w) * ‖(WithLp.toLp 2 (Du (cylSecIco d (w.1 + s, w.2 + y'))) : E d)‖ ^ α
      with hL
    have hgs : AEStronglyMeasurable (fun w : ℝ × UnitAddTorus (Fin d) =>
        (WithLp.toLp 2 (Du (cylSecIco d (w.1 + s, w.2 + y'))) : E d)) (cylinderMeasure d (T - s)) :=
      aestronglyMeasurable_shifted (f := fun w : ℝ × UnitAddTorus (Fin d) =>
        (WithLp.toLp 2 (Du (cylSecIco d w)) : E d)) hs.1 y' hgm.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable L (cylinderMeasure d (T - s)) := by
      have h1 : AEStronglyMeasurable (fun w : ℝ × UnitAddTorus (Fin d) => m (cylSecIco d w))
          (cylinderMeasure d (T - s)) :=
        (((cylSecIco_memLp_iff (T := T) m _).2 hm).aestronglyMeasurable).mono_measure hmono
      exact h1.mul ((hgs.norm).aemeasurable.pow_const α).aestronglyMeasurable
    -- pointwise comparison on the cell
    have hm0'' : ∀ᵐ z ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)),
        0 ≤ m (cylSecIco d (z.1 - s, cubeQ d z.2 - y')) :=
      hΘ.quasiMeasurePreserving.ae (ae_mono hmono hm0')
    have hdom : ∀ᵐ z ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)),
        L (z.1 - s, cubeQ d z.2 - y') ≤
          Real.sqrt d ^ α * shiftedEnergy α m Du s (cubeSecIco d y') z := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_cubeIco d)),
        hm0''] with z hz hz0
      have e1 : cylSecIco d (z.1 - s, cubeQ d z.2 - y') =
          (z.1 - s, fun i => Int.fract (z.2 i - cubeSecIco d y' i)) := by
        have := cylSecIco_chalShift (d := d) s (cubeSecIco d y') z
        rwa [cubeQ_cubeSecIco] at this
      have e2 : cylSecIco d (z.1 - s + s, cubeQ d z.2 - y' + y') = z := by
        have : (z.1 - s + s, cubeQ d z.2 - y' + y') = cylQ d z := by
          simp [cylQ_apply]
        rw [this]
        exact cylSecIco_cylQ_of_mem (T := T) ⟨⟨by linarith [hz.1.1, hs.1], hz.1.2⟩, hz.2⟩
      have hm1 : 0 ≤ m (z.1 - s, fun i => Int.fract (z.2 i - cubeSecIco d y' i)) := by
        rw [e1] at hz0
        exact hz0
      change m (cylSecIco d (z.1 - s, cubeQ d z.2 - y')) *
        ‖(WithLp.toLp 2 (Du (cylSecIco d (z.1 - s + s, cubeQ d z.2 - y' + y'))) : E d)‖ ^ α ≤ _
      rw [e2, e1]
      unfold shiftedEnergy
      have hn : ‖(WithLp.toLp 2 (Du z) : E d)‖ ^ α ≤ Real.sqrt d ^ α * ‖Du z‖ ^ α := by
        simpa using norm_rpow_le (WithLp.toLp 2 (Du z) : E d) hα
      calc _ ≤ m (z.1 - s, fun i => Int.fract (z.2 i - cubeSecIco d y' i)) *
            (Real.sqrt d ^ α * ‖Du z‖ ^ α) := mul_le_mul_of_nonneg_left hn hm1
        _ = _ := by ring
    have hLΘ : AEStronglyMeasurable (L ∘ fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - y'))
        (volume.restrict (Ioo s T ×ˢ cubeIco d)) := hmeas.comp_measurePreserving hΘ
    have hSE : Integrable (fun z => Real.sqrt d ^ α * shiftedEnergy α m Du s (cubeSecIco d y') z)
        (volume.restrict (Ioo s T ×ˢ cubeIco d)) := hI.const_mul _
    have hnn : ∀ᵐ z ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)),
        ‖L (z.1 - s, cubeQ d z.2 - y')‖ ≤
          Real.sqrt d ^ α * shiftedEnergy α m Du s (cubeSecIco d y') z := by
      filter_upwards [hdom, hm0'', ae_restrict_mem
        (measurableSet_Ioo.prod (measurableSet_cubeIco d))] with z hz hz0 hzm
      rw [Real.norm_of_nonneg]
      · exact hz
      · exact mul_nonneg hz0 (Real.rpow_nonneg (norm_nonneg _) _)
    have hIΘ : Integrable (L ∘ fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - y'))
        (volume.restrict (Ioo s T ×ˢ cubeIco d)) := hSE.mono' hLΘ hnn
    have hIL : Integrable L (cylinderMeasure d (T - s)) := (hΘ.integrable_comp hmeas).1 hIΘ
    refine ⟨hIL, ?_⟩
    have hint : (∫ w, L w ∂cylinderMeasure d (T - s)) =
        ∫ z, (L ∘ fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - y')) z
          ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)) := by
      have := integral_map hΘ.aemeasurable (f := L) (by rw [hΘ.map_eq]; exact hmeas)
      rw [hΘ.map_eq] at this
      exact this
    change (∫ w, L w ∂cylinderMeasure d (T - s)) ≤ _
    rw [hint]
    calc _ ≤ ∫ z, Real.sqrt d ^ α * shiftedEnergy α m Du s (cubeSecIco d y') z
          ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)) := integral_mono_ae hIΘ hSE hdom
      _ = Real.sqrt d ^ α * ∫ z, shiftedEnergy α m Du s (cubeSecIco d y') z
          ∂(volume.restrict (Ioo s T ×ˢ cubeIco d)) := integral_const_mul _ _
      _ ≤ Real.sqrt d ^ α * K :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      _ ≤ _ := le_max_right _ _
end

end Papers.GomesUcer2026
