/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderMeasure
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import Papers.GomesUcer2026.BridgeTest
import Papers.GomesUcer2026.Spec.Definitions

/-!
# BV on the cylinder: from the library's notions to the challenge's `IsBVCylinder`

`HasAnisotropicBV` together with `HasTimeTraces` on the torus cylinder give the challenge's
`IsBVCylinder` on the cube model, for the periodic extension of `u`, of the spatial gradient `g`
and of the traces, and the time derivative measure `signedToCube τ` (the pushforward through the
section into `[0,1)^d`, so that `timeDeriv_carried` holds on the half-open cell).
This is the direction the conclusion of the challenge's first theorem needs (piece D4 of
`docs/proposals/GU-BRIDGE.md`). The converse direction is not proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic

variable {d : ℕ}

/-- **`HasAnisotropicBV ∧ HasTimeTraces ⇒ IsBVCylinder`.** The witnesses of the challenge are
the periodic extensions `u ∘ cylQ`, `g ∘ cylQ`, `a ∘ cubeQ`, `b ∘ cubeQ` and the measure
`signedToCube τ`. -/
theorem isBVCylinder_of_lean {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} {a b : UnitAddTorus (Fin d) → ℝ}
    (hBV : HasAnisotropicBV T u g τ) (htr : HasTimeTraces T u a b) :
    IsBVCylinder T (fun z => u (cylQ d z)) (fun z i => g (cylQ d z) i) (signedToCube d τ)
      (fun x => a (cubeQ d x)) (fun x => b (cubeQ d x)) := by
  obtain ⟨hT, hu, hg, hτ, htime, hspace⟩ := hBV
  refine ⟨?_, ?_, ?_, carriedByCell_signedToCube hτ, ?_, ?_, ?_⟩
  · exact (cylQ_integrable_iff (T := T) u).2 hu
  · intro i
    exact (cylQ_integrable_iff (T := T) (fun w => g w i)).2 (hspace i).2.1
  · intro φ i
    have hw := (hspace i).2.2 (chalTest φ)
    have e1 : (∫ z, g (cylQ d z) i * φ.toFun z ∂cylMeasure T d) =
        ∫ w, g w i * (chalTest φ).toCylinder w ∂cylinderMeasure d T := by
      have h := cylQ_integral (T := T) (fun w => g w i * (chalTest φ).toCylinder w)
      simp only [chalTest_toCylinder_cylQ] at h
      exact h
    have e2 : (∫ z, u (cylQ d z) * φ.spaceGradient z i ∂cylMeasure T d) =
        ∫ w, u w * (chalTest φ).spaceDeriv i w ∂cylinderMeasure d T := by
      have h := cylQ_integral (T := T) (fun w => u w * (chalTest φ).spaceDeriv i w)
      simp only [chalTest_spaceDeriv_cylQ] at h
      exact h
    rw [e1, e2]
    exact hw
  · exact (cubeQ_integrable_iff a).2 htr.2.2.1
  · exact (cubeQ_integrable_iff b).2 htr.2.2.2.1
  · intro φ
    obtain ⟨hI, -, -, -, hG⟩ := AnalysisBase.BoundedVariation.time_green hT hu hτ htime htr
      (chalTest φ)
    have eT : (∫ z, u (cylQ d z) * φ.timeDeriv z ∂cylMeasure T d) =
        ∫ w, u w * (chalTest φ).timeDeriv w ∂cylinderMeasure d T := by
      have h := cylQ_integral (T := T) (fun w => u w * (chalTest φ).timeDeriv w)
      simp only [chalTest_timeDeriv_cylQ] at h
      exact h
    have eS : integralSigned (signedToCube d τ) φ.toFun =
        ∫ᵛ w, (chalTest φ).toCylinder w ∂•τ := by
      have hfun : (chalTest φ).toCylinder = fun w => φ.toFun (cylSecIco d w) :=
        funext (chalTest_toCylinder φ)
      rw [integral_signed_eq_jordan τ hI]
      unfold integralSigned signedToCube
      rw [jordan_integral_map τ (measurableEmbedding_cylSecIco d) φ.toFun, hfun]
    have eB : ∀ (s : ℝ) (c : UnitAddTorus (Fin d) → ℝ),
        (∫ x, c (cubeQ d x) * φ.toFun (s, x) ∂cubeMeasure d) =
          ∫ x, c x * (chalTest φ).toCylinder (s, x) ∂torusMeasure d := by
      intro s c
      have h := cubeQ_integral (fun x => c x * (chalTest φ).toCylinder (s, x))
      have hc : ∀ x : Fin d → ℝ, (chalTest φ).toCylinder (s, cubeQ d x) = φ.toFun (s, x) :=
        fun x => chalTest_toCylinder_cylQ φ (s, x)
      simp only [hc] at h
      exact h
    rw [eT, eS, eB T b, eB 0 a]
    linarith

end

end Papers.GomesUcer2026
