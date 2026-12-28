/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.SDEPicardConvergence

/-! # The integral of a deterministic function against the observations

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.4. In the linear filtering
problem the observations are `dZ = G X dt + D dV`, so the integral `∫_0^T f dZ` of a deterministic
`f ∈ L²[0, T]` is `∫_0^T f G X dt + ∫_0^T f D dV`, written out here as
`AnalysisBase.Stochastic.observationIntegral`. Only the class of `f` in `L²[0, T]` enters
(`AnalysisBase.Stochastic.observationIntegral_congr_ae`).

## Main definitions

* `AnalysisBase.Stochastic.observationIntegral`: `ω ↦ ∫_0^T f G X(ω) dt + (∫_0^T f D dV)(ω)`. -/

open MeasureTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The integral `∫_0^T f dZ` against the observations** `dZ = G X dt + D dV` of the linear
filtering problem, for a deterministic integrand `f`: `ω ↦ ∫_0^T f G X(ω) dt + (∫_0^T f D dV)(ω)`,
with the Itô integral taken as an element of `L²(P)`. -/
noncomputable def observationIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X V : ℝ≥0 → Ω → ℝ) (G D : ℝ≥0 → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (f : ℝ≥0 → ℝ) (ω : Ω) : ℝ :=
  ∫ t, f t * G t * X t ω ∂(timeVolume 0 T) + itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω

/-- **`∫_0^T f dZ` depends only on the class of `f`**: if `f = g` almost everywhere on `[0, T]`,
then `∫_0^T f dZ = ∫_0^T g dZ`. -/
theorem observationIntegral_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X V : ℝ≥0 → Ω → ℝ} {G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {f g : ℝ≥0 → ℝ} (hfg : f =ᵐ[timeVolume 0 T] g) :
    observationIntegral X V G D ℱ P T f = observationIntegral X V G D ℱ P T g := by
  have hfgD : (fun t ↦ f t * D t) =ᵐ[timeVolume 0 T] fun t ↦ g t * D t :=
    hfg.mono fun t ht ↦ by simp only [ht]
  have hI : itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) =
      itoIntegral V ℱ P 0 T (fun t _ ↦ g t * D t) :=
    itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 T)
      (ν := P)).ae_eq_comp hfgD)
  funext ω
  unfold observationIntegral
  have hfX : (fun t ↦ f t * G t * X t ω) =ᵐ[timeVolume 0 T] fun t ↦ g t * G t * X t ω :=
    hfg.mono fun t ht ↦ by simp only [ht]
  rw [hI, integral_congr_ae hfX]

end AnalysisBase.Stochastic
