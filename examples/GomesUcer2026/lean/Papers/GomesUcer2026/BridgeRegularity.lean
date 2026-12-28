/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderDecomp
import Papers.GomesUcer2026.BridgePi
import Papers.GomesUcer2026.BridgeBV
import Papers.GomesUcer2026.CrossShift
import Papers.GomesUcer2026.LimitFour
import Papers.GomesUcer2026.FifthBound
import Papers.GomesUcer2026.Spec.Definitions

/-!
# The regularity conclusions: from `FourBounds` and `FifthBound` to the challenge's

This is piece D5 of `docs/proposals/GU-BRIDGE.md`. On the cylinder `ℝ × 𝕋ᵈ` the proofs state the
four bounds in Jordan form (`FourBounds`: the negative Jordan part of `τ` has an `L^{β'}`
density against the cylinder measure; a shifted energy bound, the shift taken on the torus
forwards) and the fifth bound (`FifthBound`: the positive Jordan part of `-τ + H(·,g,0)` has an
`L^{β'}` density). The challenge states them in Lebesgue form on the cube model
(`SolutionRegularity`, `HJUpperIntegrability`: the singular part of `ν` against `volume` is
nonnegative, the negative part of the density is in `L^{β'}`; the shifted energy bound has the
shift taken modulo one backwards, and the supremum norm).

* `solutionRegularity_of_lean` : `FourBounds T α β m g τ` and `m ≥ 0` give
  `SolutionRegularity T α β (m ∘ cylQ) (g ∘ cylQ) (signedToCube d τ)`, with the same constant.
* `hjUpperIntegrability_of_lean` : `FifthBound` gives `HJUpperIntegrability`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-! ### The time derivative -/

theorem measurableSet_cellCyl (d : ℕ) (T : ℝ) : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
  measurableSet_Ioo.prod (measurableSet_cubeIco d)

/-- The density of the negative part transfers to the cube cylinder: the singular part of
`signedToCube τ` is nonnegative and the negative part of its density is in `L^{β'}`. -/
theorem timeDeriv_of_lean {T β : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {n : ℝ × UnitAddTorus (Fin d) → ℝ} (hn0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ n z)
    (hn : MemLp n (ENNReal.ofReal (bp β)) (cylinderMeasure d T))
    (h : τ.toJordanDecomposition.negPart =
      (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z))) :
    SingularPartNonneg (signedToCube d τ) ∧
      MemLp (fun z => max (-(timeDerivAC (signedToCube d τ) z)) 0)
        (ENNReal.ofReal (betaConj β)) (cylMeasure T d) := by
  have hS := measurableSet_cellCyl d T
  have hh := negPart_signedToCube (T := T) τ h
  set n' : SpaceTime d → ℝ := (Ioo 0 T ×ˢ cubeIco d).indicator (fun z => n (cylQ d z)) with hn'
  have hind : (Ioo 0 T ×ˢ cubeIco d).indicator (fun z => ENNReal.ofReal (n (cylQ d z))) =
      fun z => ENNReal.ofReal (n' z) := by
    funext z
    by_cases hz : z ∈ Ioo 0 T ×ˢ cubeIco d <;> simp [hn', hz]
  rw [hind] at hh
  have hmeas : AEMeasurable n' (volume : Measure (SpaceTime d)) := by
    rw [hn', aemeasurable_indicator_iff hS]
    exact ((cylQ_aestronglyMeasurable_iff (T := T) n).2 hn.aestronglyMeasurable).aemeasurable
  refine ⟨singularPart_nonneg_of_negPart _ _ (hh ▸ withDensity_absolutelyContinuous _ _), ?_⟩
  have hle := neg_rnDeriv_le_of_negPart (signedToCube d τ) volume hmeas hh
  have hg : MemLp (fun z => n (cylQ d z)) (ENNReal.ofReal (bp β)) (cylMeasure T d) :=
    (cylQ_memLp_iff (T := T) n _).2 hn
  have h2 : ∀ᵐ z ∂(cylMeasure T d), 0 ≤ n (cylQ d z) :=
    (cylQ_ae_iff (T := T) (fun w => 0 ≤ n w)).2 hn0
  refine hg.mono' ?_ ?_
  · exact (((SignedMeasure.measurable_rnDeriv _ _).neg.max measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae hle, h2, ae_restrict_mem hS] with z h1z h2z hzS
    have hz : n' z = n (cylQ d z) :=
      indicator_of_mem (show z ∈ Ioo 0 T ×ˢ cubeIco d from hzS) _
    rw [hz] at h1z
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ h2z
    have := le_max_left (n (cylQ d z)) 0
    simp only [timeDerivAC]
    calc -(signedToCube d τ).rnDeriv volume z ≤ max (n (cylQ d z)) 0 := h1z
      _ = n (cylQ d z) := max_eq_left h2z


/-! ### The fifth bound -/

theorem signedToCube_sub (τ σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    signedToCube d (τ - σ) = signedToCube d τ - signedToCube d σ := by
  ext A hA
  rw [signedToCube_apply _ hA, VectorMeasure.sub_apply, VectorMeasure.sub_apply,
    signedToCube_apply _ hA, signedToCube_apply _ hA]

/-- **`FifthBound ⇒ HJUpperIntegrability`.** `Hc` is the challenge's Hamiltonian and `HL` the
proofs' one, `HL w p m = Hc (cylSecIco w) (ofLp p) m`; the gradient is `g ∘ cylQ`. -/
theorem hjUpper_of_lean {T β : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (HL : ℝ × UnitAddTorus (Fin d) → E d → ℝ≥0 → ℝ)
    (hH : ∀ w p (m : ℝ≥0), HL w p m = Hc (cylSecIco d w) (WithLp.ofLp p) (m : ℝ))
    {g : ℝ × UnitAddTorus (Fin d) → E d} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hF : FifthBound T β HL g τ) :
    HJUpperIntegrability T β Hc (fun z i => g (cylQ d z) i) (signedToCube d τ) := by
  obtain ⟨hint, h, h0, hmem, hpos⟩ := hF
  have hS := measurableSet_cellCyl d T
  set F : ℝ × UnitAddTorus (Fin d) → ℝ := fun w => HL w (g w) 0 with hFdef
  have hneg : (τ - (cylinderMeasure d T).withDensityᵥ F).toJordanDecomposition.negPart =
      (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (h z)) := by
    have e : (-τ + (cylinderMeasure d T).withDensityᵥ F) =
        -(τ - (cylinderMeasure d T).withDensityᵥ F) := by abel
    rw [e, SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart] at hpos
    exact hpos
  have hh := negPart_signedToCube (T := T) _ hneg
  rw [signedToCube_sub, signedToCube_withDensityᵥ (T := T) hint] at hh
  set F' : SpaceTime d → ℝ := (Ioo 0 T ×ˢ cubeIco d).indicator (fun z => F (cylQ d z)) with hF'
  set h' : SpaceTime d → ℝ := (Ioo 0 T ×ˢ cubeIco d).indicator (fun z => h (cylQ d z)) with hh'
  have hind : (Ioo 0 T ×ˢ cubeIco d).indicator (fun z => ENNReal.ofReal (h (cylQ d z))) =
      fun z => ENNReal.ofReal (h' z) := by
    funext z
    by_cases hz : z ∈ Ioo 0 T ×ˢ cubeIco d <;> simp [hh', hz]
  rw [hind] at hh
  have hI : Integrable F' (volume : Measure (SpaceTime d)) :=
    (integrable_indicator_iff hS).2
      ((cylQ_measurePreserving d T).integrable_comp_of_integrable hint)
  have hmeas : AEMeasurable h' (volume : Measure (SpaceTime d)) := by
    rw [hh', aemeasurable_indicator_iff hS]
    exact ((cylQ_aestronglyMeasurable_iff (T := T) h).2 hmem.aestronglyMeasurable).aemeasurable
  refine ⟨singularPart_nonneg_of_negPart_sub _ _ hI hh, ?_⟩
  have hle := neg_rnDeriv_add_le_of_negPart_sub (signedToCube d τ) volume hI hmeas hh
  have hg : MemLp (fun z => h (cylQ d z)) (ENNReal.ofReal (bp β)) (cylMeasure T d) :=
    (cylQ_memLp_iff (T := T) h _).2 hmem
  have h2 : ∀ᵐ z ∂(cylMeasure T d), 0 ≤ h (cylQ d z) :=
    (cylQ_ae_iff (T := T) (fun w => 0 ≤ h w)).2 h0
  have hEq : ∀ᵐ z ∂(cylMeasure T d),
      Hc z (fun i => g (cylQ d z) i) 0 = F (cylQ d z) := by
    filter_upwards [ae_restrict_mem hS] with z hzS
    rw [hFdef]
    simp only [hH, cylSecIco_cylQ_of_mem (show z ∈ Ioo 0 T ×ˢ cubeIco d from hzS)]
    simp
  have hFm : AEStronglyMeasurable (fun z => Hc z (fun i => g (cylQ d z) i) 0) (cylMeasure T d) :=
    ((cylQ_aestronglyMeasurable_iff (T := T) F).2 hint.aestronglyMeasurable).congr
      (hEq.mono fun z hz => hz.symm)
  refine hg.mono' ?_ ?_
  · have hm1 : AEMeasurable (fun z => -(timeDerivAC (signedToCube d τ) z) +
        Hc z (fun i => g (cylQ d z) i) 0) (cylMeasure T d) :=
      (((SignedMeasure.measurable_rnDeriv (signedToCube d τ) volume).neg).aemeasurable).add
        hFm.aemeasurable
    exact (hm1.max aemeasurable_const).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae hle, h2, ae_restrict_mem hS, hEq] with z h1z h2z hzS hEz
    have hz : h' z = h (cylQ d z) :=
      indicator_of_mem (show z ∈ Ioo 0 T ×ˢ cubeIco d from hzS) _
    have hz' : F' z = F (cylQ d z) :=
      indicator_of_mem (show z ∈ Ioo 0 T ×ˢ cubeIco d from hzS) _
    rw [hz, hz'] at h1z
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ h2z
    simp only [timeDerivAC]
    rw [hEz]
    calc -(signedToCube d τ).rnDeriv volume z + F (cylQ d z) ≤ max (h (cylQ d z)) 0 := h1z
      _ = h (cylQ d z) := max_eq_left h2z

end

end Papers.GomesUcer2026
