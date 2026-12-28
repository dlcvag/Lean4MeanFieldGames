/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Weak.PowerGrowthSpace
import MFG.Systems.PowerGrowthIntegrability
import AnalysisBase.Sobolev.TorusCube
import AnalysisBase.Lp.NonnegCone

/-!
# The product space for power growth

The density and Sobolev classes live on the normalized torus: the space is
`X = L^{β̄} × W^{1,γ̄}` of the torus, with the constraint `K = {m ≥ 0}`. Their three fixed
representatives on the cube are obtained by composing Mathlib's measurable representatives with the
quotient map. All representative identities used for linearity are almost-everywhere identities.
The space, the cone and the representatives are defined in `MFG.Spec.Weak.PowerGrowthSpace`.

* `MFG.Weak.PowerGrowth.X`, `K`: the product space and the closed convex nonnegative cone;
  `reflexive_X`, `convex_K`, `isClosed_K`.
* `densityRep`, `valueRep`, `gradientRep`: the fixed cube representatives, with their integrability,
  periodicity, `Lp` norms and the almost-everywhere linearity identities.
* `hasWeakDeriv_valueRep`: the gradient representative is the weak derivative of the value
  representative on the cube, against smooth integer-periodic tests.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

noncomputable section

section Space
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d}

/-- The product space is reflexive in the form needed by `exists_strong_vi`. -/
theorem reflexive_X (hpow : HypothesisPowerGrowth H DpH) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X hpow)) := by
  exact AnalysisBase.FunctionalAnalysis.reflexive_prod
    (AnalysisBase.Lp.reflexive_lp
      (ENNReal.one_lt_ofReal.mpr (betaBar_gt_one hpow.hβ)) ENNReal.ofReal_ne_top)
    (AnalysisBase.Sobolev.Torus.reflexive
      (ENNReal.one_lt_ofReal.mpr (gammaBar_gt_one hpow.hα hpow.hβ)) ENNReal.ofReal_ne_top)

/-- The nonnegative density constraint is convex. -/
theorem convex_K (hpow : HypothesisPowerGrowth H DpH) : Convex ℝ (K hpow) := by
  exact AnalysisBase.Lp.convex_nonnegCone.linear_preimage (LinearMap.fst ℝ _ _)

/-- The nonnegative density constraint is norm closed. -/
theorem isClosed_K (hpow : HypothesisPowerGrowth H DpH) : IsClosed (K hpow) := by
  exact AnalysisBase.Lp.isClosed_nonnegCone.preimage continuous_fst

/-- The constant density one and value function zero satisfy the constraint. -/
theorem basePoint_mem_K (hpow : HypothesisPowerGrowth H DpH) :
    (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0) ∈ K hpow := by
  filter_upwards [Lp.coeFn_const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) (1 : ℝ)]
    with x hx
  rw [hx]
  exact zero_le_one

/-- The admissible set is nonempty. -/
theorem nonempty_K (hpow : HypothesisPowerGrowth H DpH) : (K hpow).Nonempty :=
  ⟨_, basePoint_mem_K hpow⟩

/-- Transferring the density representative back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (densityRep hpow w) = (w.1 : UnitAddTorus (Fin d) → ℝ) :=
  cubeToTorus_quotient w.1

/-- Transferring the value representative back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    cubeToTorus (valueRep hpow w) =
      (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ) :=
  cubeToTorus_quotient _

/-- Transferring a gradient component back to the torus recovers its chosen function. -/
@[simp] theorem cubeToTorus_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) :
    cubeToTorus (fun x => gradientRep hpow w x i) =
      (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ) :=
  cubeToTorus_quotient _

private theorem measurable_quotient (d : ℕ) :
    Measurable (fun x : Point d => torusQuotient d (WithLp.toLp 2 x)) :=
  Measurable.of_eval (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))

/-- The fixed density representative is globally measurable. -/
theorem measurable_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (densityRep hpow w) :=
  (Lp.stronglyMeasurable w.1).measurable.comp (measurable_quotient d)

/-- The fixed value representative is globally measurable. -/
theorem measurable_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (valueRep hpow w) :=
  (Lp.stronglyMeasurable (AnalysisBase.Sobolev.Torus.value w.2)).measurable.comp
    (measurable_quotient d)

/-- The fixed weak gradient is globally measurable. -/
theorem measurable_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    Measurable (gradientRep hpow w) :=
  Measurable.of_eval fun i =>
    (Lp.stronglyMeasurable (AnalysisBase.Sobolev.Torus.gradient i w.2)).measurable.comp
      (measurable_quotient d)

/-- The fixed density representative has the density exponent on the cube. -/
theorem memLp_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar hpow.β)) (densityRep hpow w) := by
  apply (cubeToTorus_memLp_iff _ _).mp
  simpa using Lp.memLp w.1

/-- The fixed value representative has the Sobolev exponent on the cube. -/
theorem memLp_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (valueRep hpow w) := by
  apply (cubeToTorus_memLp_iff _ _).mp
  simpa using Lp.memLp (AnalysisBase.Sobolev.Torus.value w.2)

/-- Every fixed gradient component has the Sobolev exponent on the cube. -/
theorem memLp_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) (i : Fin d) :
    MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β))
      (fun x => gradientRep hpow w x i) := by
  apply (cubeToTorus_memLp_iff _ _).mp
  simpa using Lp.memLp (AnalysisBase.Sobolev.Torus.gradient i w.2)

/-- Admissible density representatives are nonnegative almost everywhere on the cube. -/
theorem densityRep_nonneg (hpow : HypothesisPowerGrowth H DpH) {w : X hpow}
    (hw : w ∈ K hpow) : ∀ᵐ x ∂cubeMeasure d, 0 ≤ densityRep hpow w x := by
  apply (cubeToTorus_ae_iff (densityRep hpow w) (fun m => 0 ≤ m)).mp
  rw [cubeToTorus_densityRep]
  exact hw

/-- The chosen gradient is the weak derivative of the value representative on the cube, tested
against smooth integer-periodic functions. -/
theorem hasWeakDeriv_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) (i : Fin d) :
    MemLp (fun x => gradientRep hpow w x i) 1 (cubeMeasure d) ∧
    ∀ φ : Point d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
      (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
      (∫ x, gradientRep hpow w x i * φ x ∂cubeMeasure d) =
        -(∫ x, valueRep hpow w x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
          ∂cubeMeasure d) := by
  have hu : Integrable (valueRep hpow w) (cubeMeasure d) :=
    (memLp_valueRep hpow w).integrable (gradientExponentFact hpow).out
  exact (AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff
    (i := i) (g := fun x => gradientRep hpow w x i) hu).mp
    (by simpa using AnalysisBase.Sobolev.Torus.hasWeakDeriv w.2 i)

/-- The Sobolev exponent dominates the dual density exponent. -/
theorem betaBar'_le_gammaBar (hpow : HypothesisPowerGrowth H DpH) :
    betaBar' hpow.β ≤ gammaBar hpow.α hpow.β := by
  rw [gammaBar_eq]
  exact le_mul_of_one_le_left (by linarith [betaBar'_gt_one hpow.hβ]) hpow.hα.le

/-- The density exponent dominates the dual Sobolev exponent. -/
theorem gammaBar_conjExponent_le_betaBar (hpow : HypothesisPowerGrowth H DpH) :
    Real.conjExponent (gammaBar hpow.α hpow.β) ≤ betaBar hpow.β := by
  rw [Real.conjExponent, div_le_iff₀ (sub_pos.mpr (gammaBar_gt_one hpow.hα hpow.hβ))]
  have hprod : gammaBar hpow.α hpow.β * hpow.β = hpow.α * (hpow.β + 1) := by
    dsimp [gammaBar]
    exact div_mul_cancel₀ _ hpow.hβ.ne'
  dsimp [betaBar]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow.hα.le) (by linarith [hpow.hβ] : 0 ≤ hpow.β + 1)]

/-- On the unit cube, the Sobolev exponent embeds into the dual density exponent. -/
theorem memLp_densityDual_of_memLp_gradient (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (gammaBar hpow.α hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) f := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  exact hf.mono_exponent (ENNReal.ofReal_le_ofReal (betaBar'_le_gammaBar hpow))

/-- On the unit cube, the density exponent embeds into the dual Sobolev exponent. -/
theorem memLp_gradientDual_of_memLp_density (hpow : HypothesisPowerGrowth H DpH)
    {f : Field d} (hf : MemLpPer (ENNReal.ofReal (betaBar hpow.β)) f) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) f := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  exact hf.mono_exponent (ENNReal.ofReal_le_ofReal (gammaBar_conjExponent_le_betaBar hpow))

/-- The value representative can be paired with every density class. -/
theorem memLp_valueRep_densityDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) (valueRep hpow w) :=
  memLp_densityDual_of_memLp_gradient hpow (memLp_valueRep hpow w)

/-- The density representative can be paired with every value-function class. -/
theorem memLp_densityRep_gradientDual (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β)))
      (densityRep hpow w) :=
  memLp_gradientDual_of_memLp_density hpow (memLp_densityRep hpow w)

/-- The densityRep is integer-periodic because it factors through the quotient. -/
theorem periodic_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (densityRep hpow w) := by
  intro k x
  exact congrArg (fun y => w.1 y) (torusQuotient_integer d (WithLp.toLp 2 x) k)

/-- The cube and torus extended norms of the densityRep agree at every exponent. -/
theorem eLpNorm_densityRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (densityRep hpow w) p (cubeMeasure d) =
      eLpNorm (w.1 : UnitAddTorus (Fin d) → ℝ) p (torusMeasure d) := by
  simpa only [cubeToTorus_densityRep, cubeMeasure, UnitCube] using
    (cubeToTorus_eLpNorm (densityRep hpow w) p).symm

/-- The valueRep is integer-periodic because it factors through the quotient. -/
theorem periodic_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (valueRep hpow w) := by
  intro k x
  exact congrArg (fun y => AnalysisBase.Sobolev.Torus.value w.2 y)
    (torusQuotient_integer d (WithLp.toLp 2 x) k)

/-- The cube and torus extended norms of the valueRep agree at every exponent. -/
theorem eLpNorm_valueRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (p : ℝ≥0∞) :
    eLpNorm (valueRep hpow w) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.value w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d) := by
  simpa only [cubeToTorus_valueRep, cubeMeasure, UnitCube] using
    (cubeToTorus_eLpNorm (valueRep hpow w) p).symm

/-- The gradient representative is integer-periodic because it factors through the quotient. -/
theorem periodic_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    IsPeriodic (gradientRep hpow w) := by
  intro k x
  funext i
  exact congrArg (fun y => AnalysisBase.Sobolev.Torus.gradient i w.2 y)
    (torusQuotient_integer d (WithLp.toLp 2 x) k)

/-- The cube and torus extended norms of every gradient component agree. -/
theorem eLpNorm_gradientRep (hpow : HypothesisPowerGrowth H DpH) (w : X hpow)
    (i : Fin d) (p : ℝ≥0∞) :
    eLpNorm (fun x => gradientRep hpow w x i) p (cubeMeasure d) =
      eLpNorm (AnalysisBase.Sobolev.Torus.gradient i w.2 : UnitAddTorus (Fin d) → ℝ)
        p (torusMeasure d) := by
  simpa only [cubeToTorus_gradientRep, cubeMeasure, UnitCube] using
    (cubeToTorus_eLpNorm (fun x => gradientRep hpow w x i) p).symm

private theorem ae_quotient {f g : UnitAddTorus (Fin d) → ℝ}
    (h : f =ᵐ[torusMeasure d] g) :
    (fun x => f (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d]
      (fun x => g (torusQuotient d (WithLp.toLp 2 x))) := by
  apply (cubeToTorus_ae_eq_iff _ _).mp
  rwa [cubeToTorus_quotient, cubeToTorus_quotient]

/-- Fixed densityRep representatives commute with add almost everywhere. -/
theorem densityRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x + densityRep hpow z x := by
  unfold densityRep
  simpa only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply] using
    ae_quotient (Lp.coeFn_add (w.1) (z.1))

/-- Fixed densityRep representatives commute with sub almost everywhere. -/
theorem densityRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    densityRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => densityRep hpow w x - densityRep hpow z x := by
  unfold densityRep
  simpa only [Prod.fst_sub, Prod.snd_sub, map_sub, Pi.sub_apply] using
    ae_quotient (Lp.coeFn_sub (w.1) (z.1))

/-- Fixed densityRep representatives commute with smul almost everywhere. -/
theorem densityRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    densityRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • densityRep hpow w x := by
  change (fun x => (c • w.1) (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d] _
  exact ae_quotient (Lp.coeFn_smul c w.1)

/-- Fixed valueRep representatives commute with add almost everywhere. -/
theorem valueRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w + z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x + valueRep hpow z x := by
  unfold valueRep
  simpa only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply] using
    ae_quotient (Lp.coeFn_add (AnalysisBase.Sobolev.Torus.value w.2)
      (AnalysisBase.Sobolev.Torus.value z.2))

/-- Fixed valueRep representatives commute with sub almost everywhere. -/
theorem valueRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRep hpow (w - z) =ᵐ[cubeMeasure d] fun x => valueRep hpow w x - valueRep hpow z x := by
  unfold valueRep
  simpa only [Prod.fst_sub, Prod.snd_sub, map_sub, Pi.sub_apply] using
    ae_quotient (Lp.coeFn_sub (AnalysisBase.Sobolev.Torus.value w.2)
      (AnalysisBase.Sobolev.Torus.value z.2))

/-- Fixed valueRep representatives commute with smul almost everywhere. -/
theorem valueRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    valueRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • valueRep hpow w x := by
  change (fun x => AnalysisBase.Sobolev.Torus.value (c • w.2)
    (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d] _
  simpa only [map_smul, valueRep, Pi.smul_apply] using
    ae_quotient (Lp.coeFn_smul c (AnalysisBase.Sobolev.Torus.value w.2))

/-- Fixed gradient representatives commute with add almost everywhere. -/
theorem gradientRep_add (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w + z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x + gradientRep hpow z x := by
  have hc (i : Fin d) :
      (fun x => gradientRep hpow (w + z) x i) =ᵐ[cubeMeasure d]
        (fun x => (gradientRep hpow w x + gradientRep hpow z x) i) := by
    change (fun x => AnalysisBase.Sobolev.Torus.gradient i (w.2 + z.2)
      (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d] _
    simpa only [map_add, gradientRep, Pi.add_apply] using
      ae_quotient (Lp.coeFn_add (AnalysisBase.Sobolev.Torus.gradient i w.2)
      (AnalysisBase.Sobolev.Torus.gradient i z.2))
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext hx

/-- Fixed gradient representatives commute with sub almost everywhere. -/
theorem gradientRep_sub (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    gradientRep hpow (w - z) =ᵐ[cubeMeasure d]
      fun x => gradientRep hpow w x - gradientRep hpow z x := by
  have hc (i : Fin d) :
      (fun x => gradientRep hpow (w - z) x i) =ᵐ[cubeMeasure d]
        (fun x => (gradientRep hpow w x - gradientRep hpow z x) i) := by
    change (fun x => AnalysisBase.Sobolev.Torus.gradient i (w.2 - z.2)
      (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d] _
    simpa only [map_sub, gradientRep, Pi.sub_apply] using
      ae_quotient (Lp.coeFn_sub (AnalysisBase.Sobolev.Torus.gradient i w.2)
      (AnalysisBase.Sobolev.Torus.gradient i z.2))
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext hx

/-- Fixed gradient representatives commute with smul almost everywhere. -/
theorem gradientRep_smul (hpow : HypothesisPowerGrowth H DpH) (c : ℝ) (w : X hpow) :
    gradientRep hpow (c • w) =ᵐ[cubeMeasure d] fun x => c • gradientRep hpow w x := by
  have hc (i : Fin d) :
      (fun x => gradientRep hpow (c • w) x i) =ᵐ[cubeMeasure d]
        (fun x => (c • gradientRep hpow w x) i) := by
    change (fun x => AnalysisBase.Sobolev.Torus.gradient i (c • w.2)
      (torusQuotient d (WithLp.toLp 2 x))) =ᵐ[cubeMeasure d] _
    simpa only [map_smul, gradientRep, Pi.smul_apply] using
      ae_quotient (Lp.coeFn_smul c (AnalysisBase.Sobolev.Torus.gradient i w.2))
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext hx

/-- Fixed densityRep representatives commute with affine segments almost everywhere. -/
theorem densityRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    densityRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • densityRep hpow w x + t • densityRep hpow z x := by
  filter_upwards [densityRep_add hpow ((1 - t) • w) (t • z),
    densityRep_smul hpow (1 - t) w, densityRep_smul hpow t z] with x ha hw hz
  rw [ha, hw, hz]

/-- Fixed valueRep representatives commute with affine segments almost everywhere. -/
theorem valueRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    valueRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • valueRep hpow w x + t • valueRep hpow z x := by
  filter_upwards [valueRep_add hpow ((1 - t) • w) (t • z),
    valueRep_smul hpow (1 - t) w, valueRep_smul hpow t z] with x ha hw hz
  rw [ha, hw, hz]

/-- Fixed gradientRep representatives commute with affine segments almost everywhere. -/
theorem gradientRep_segment (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) (t : ℝ) :
    gradientRep hpow ((1 - t) • w + t • z) =ᵐ[cubeMeasure d]
      fun x => (1 - t) • gradientRep hpow w x + t • gradientRep hpow z x := by
  filter_upwards [gradientRep_add hpow ((1 - t) • w) (t • z),
    gradientRep_smul hpow (1 - t) w, gradientRep_smul hpow t z] with x ha hw hz
  rw [ha, hw, hz]

/-- The reference pair has density one almost everywhere. -/
theorem densityRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    densityRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 1 := by
  exact ae_quotient (Lp.coeFn_const _ _ (1 : ℝ))

/-- The reference pair has value function zero almost everywhere. -/
theorem valueRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    valueRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0 := by
  unfold valueRep
  simp only [map_zero]
  exact ae_quotient (Lp.coeFn_zero ℝ _ _)

/-- The reference pair has gradient zero almost everywhere. -/
theorem gradientRep_basePoint (hpow : HypothesisPowerGrowth H DpH) :
    gradientRep hpow (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0)
      =ᵐ[cubeMeasure d] fun _ => 0 := by
  have hc (i : Fin d) :
      (fun x => gradientRep hpow
        (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) 1, 0) x i)
          =ᵐ[cubeMeasure d] fun _ => 0 := by
    unfold gradientRep
    simp only [map_zero]
    exact ae_quotient (Lp.coeFn_zero ℝ _ _)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext hx

/-- The density energy of an admissible pair is integrable. -/
theorem integrable_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (fun x => densityRep hpow w x ^ betaBar hpow.β) (cubeMeasure d) := by
  have hp : 0 < betaBar hpow.β := zero_lt_one.trans (betaBar_gt_one hpow.hβ)
  have hI := (memLp_densityRep hpow w).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hI
  apply hI.congr
  filter_upwards [densityRep_nonneg hpow hw] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg hx]

/-- The density energy is exactly the corresponding power of the density norm. -/
theorem integral_densityRep_rpow (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w ∈ K hpow) :
    (∫ x, densityRep hpow w x ^ betaBar hpow.β ∂cubeMeasure d) =
      ‖w.1‖ ^ betaBar hpow.β := by
  have hp : 0 < betaBar hpow.β := zero_lt_one.trans (betaBar_gt_one hpow.hβ)
  have hI : 0 ≤ ∫ x, ‖densityRep hpow w x‖ ^ betaBar hpow.β ∂cubeMeasure d :=
    integral_nonneg fun _ => by positivity
  have heq := (memLp_densityRep hpow w).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at heq
  calc
    (∫ x, densityRep hpow w x ^ betaBar hpow.β ∂cubeMeasure d) =
        ∫ x, ‖densityRep hpow w x‖ ^ betaBar hpow.β ∂cubeMeasure d := by
      apply integral_congr_ae
      filter_upwards [densityRep_nonneg hpow hw] with x hx
      simp only [Real.norm_eq_abs, abs_of_nonneg hx]
    _ = (eLpNorm (densityRep hpow w) (ENNReal.ofReal (betaBar hpow.β))
        (cubeMeasure d)).toReal ^ betaBar hpow.β := by
      rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
        Real.rpow_inv_rpow hI hp.ne']
    _ = ‖w.1‖ ^ betaBar hpow.β := by rw [eLpNorm_densityRep, Lp.norm_def]

end Space
end

end MFG.Weak.PowerGrowth
