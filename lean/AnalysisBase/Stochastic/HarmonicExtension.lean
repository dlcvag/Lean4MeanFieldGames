/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.StrongMarkovProperty

/-! # The `X`-harmonic extension of a boundary function

Øksendal, *Stochastic Differential Equations*, Example 7.5.6: for an Itô diffusion `X`, an open set
`D` and a bounded measurable function `φ` on `∂D`, the `X`-harmonic extension
`φ̃(x) = E^x[φ(X_{τ_D})]` satisfies `𝒜 φ̃ = 0` in `D`.

**Proof.** By the mean value property (7.2.8), `φ̃(x)` is the integral of `φ̃` over `∂U` for the law
of `X_{τ_U}`, for every open `U` with `x ∈ U` and `closure U ⊆ D`. This is `E^x[φ̃(X_{τ_U})]` as
soon as `φ̃` is measurable for that law. The place of exit from `D` agrees, at almost every path for
a given finite measure on the space of all paths, with a measurable function of the path. Take the
mixture of the laws of the diffusions started at `y`, with `y` distributed as `X_{τ_U}`. Then `φ̃`
agrees almost everywhere with the integral of a measurable function against a kernel, which is
measurable. So the numerator in the definition of `𝒜 φ̃(x)` is `0` for every small `U`.

## Main results

* `AnalysisBase.Stochastic.aestronglyMeasurable_integral_comp_firstExitTime`: `E^y[φ(X_{τ_H})]` is
  a measurable function of `y`, up to a null set, for every finite measure on `ℝⁿ`.
* `AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime`:
  `E^x[φ̃(X_{τ_U})] = φ̃(x)`.
* `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_harmonicExtension`: `𝒜 φ̃ = 0` in `D`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- **The expectation at the place of exit is universally measurable in the starting point**: let
`X y` be Itô diffusions with the same coefficients, `X y` started at `y`, let `H` be a Borel set and
let `φ` be a Borel function. For every finite measure `μ` on `ℝⁿ`, the function
`y ↦ E^y[φ(X_{τ_H})]` is measurable up to a `μ`-null set. -/
theorem aestronglyMeasurable_integral_comp_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : MeasurableSet H) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] :
    AEStronglyMeasurable
      (fun y ↦ ∫ ω, φ (X y (firstExitTime H 0 fun t ↦ X y t ω).untopA ω) ∂P) μ := by
  have hP := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ y, Measurable fun ω r ↦ X y r ω := fun y ↦
    measurable_pi_iff.2 fun r ↦ (hX y).measurable.of_uncurry_left
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ P.map fun ω r ↦ X y r ω, measurable_map_path_of_isItoDiffusion hX⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (P.map fun ω r ↦ X y r ω))⟩
  have hfin : IsFiniteMeasure (μ.bind fun y ↦ P.map fun ω r ↦ X y r ω) :=
    inferInstanceAs (IsFiniteMeasure (κ ∘ₘ μ))
  -- a measurable version `Z` of the place where a path leaves `H`
  obtain ⟨Z, hZ, hZeq⟩ := exists_measurable_comp_firstExitTime_eq hH 0
    (μ.bind fun y ↦ P.map fun ω r ↦ X y r ω)
  have h : StronglyMeasurable fun y ↦ ∫ w, φ (Z w) ∂(κ y) :=
    (hφ.comp hZ).stronglyMeasurable.integral_kernel
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_bind
    (measurable_map_path_of_isItoDiffusion hX).aemeasurable hZeq] with y hy
  have hi : ∫ w, φ (Z w) ∂(κ y) = ∫ ω, φ (Z fun r ↦ X y r ω) ∂P :=
    integral_map (hXm y).aemeasurable (hφ.comp hZ).aestronglyMeasurable
  rw [hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map (hXm y).aemeasurable hy, (hX y).ae_continuous] with ω h hc
  rw [← h hc]

/-- **The mean value property of the harmonic extension** (Øksendal, Example 7.5.6): let `X y` be
the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `D` be open, let `φ` be a
bounded measurable function, and let `φ̃(y) = E^y[φ(X_{τ_D})]` for `y ∈ D`. Let `U` be open with
`closure U ⊆ D`, let `x ∈ U`, and suppose that `τ_D < ∞` almost surely for every `X y`,
`y ∈ D`. Then
`E^x[φ̃(X_{τ_U})]` exists and is `φ̃(x)`. -/
theorem integral_harmonicExtension_comp_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUD : closure U ⊆ D) (hx : x ∈ U) :
    Integrable (fun ω ↦ φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)) P ∧
      ∫ ω, φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω) ∂P = φ' x := by
  have hP := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ y t, Measurable (X y t) := fun y t ↦ (hX y).measurable.of_uncurry_left
  obtain ⟨M, hM⟩ := hφb
  have hτx := hτ x (hUD (subset_closure hx))
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P with hu
  have huM : ∀ y, ‖u y‖ ≤ M := fun y ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω ↦ φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω)) (C := M)
      (ae_of_all _ fun ω ↦ hM _)
    simpa using h
  -- the place of exit from `U`, which is in `∂U`
  have hYm := aemeasurable_comp_firstExitTime (hXm x) (hX x).ae_continuous hU.measurableSet 0
  have hfr : ∀ᵐ ω ∂P, X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω ∈ frontier U := by
    filter_upwards [(hX x).ae_continuous, (hX x).ae_eq_initial, hτx] with ω hc h0 ht
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1
      (ne_top_of_le_ne_top ht (firstExitTime_mono (subset_closure.trans hUD) 0 fun t ↦ X x t ω))
    have h1 : (firstExitTime U 0 fun t ↦ X x t ω).untopA = a := by
      rw [← ha]
      exact WithTop.untopD_coe _ a
    rw [h1]
    exact mem_frontier_of_firstExitTime_eq hc (show X x 0 ω ∈ U by rw [h0]; exact hx) ha.symm
  have hfr' : ∀ᵐ y ∂(P.map fun ω ↦ X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω),
      y ∈ frontier U :=
    (ae_map_iff hYm isClosed_frontier.measurableSet).2 hfr
  -- `φ̃` agrees on `D` with `u`, which is measurable for the law of the place of exit
  have hum := aestronglyMeasurable_integral_comp_firstExitTime hX hD.measurableSet hφ
    (P.map fun ω ↦ X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)
  have hcongr : (fun ω ↦ φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)) =ᵐ[P]
      fun ω ↦ u (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω) :=
    hfr.mono fun ω h ↦ hφ' _ (hUD (frontier_subset_closure h))
  have hi : Integrable (fun ω ↦ u (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)) P :=
    Integrable.of_bound (hum.comp_aemeasurable hYm) M (ae_of_all _ fun ω ↦ huM _)
  refine ⟨hi.congr hcongr.symm, ?_⟩
  have hmean := integral_comp_firstExitTime_eq_integral_frontier (hX x) hX hU.measurableSet
    hD.measurableSet hUD hx hτx hφ ⟨M, hM⟩
  rw [Measure.restrict_eq_self_of_ae_mem hfr', integral_map hYm hum] at hmean
  rw [integral_congr_ae hcongr, hφ' x (hUD (subset_closure hx))]
  exact hmean.symm

/-- **The harmonic extension is in the kernel of the characteristic operator** (Øksendal, Example
7.5.6): let `X y` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `D` be
open, let `φ` be a bounded measurable function, and let `φ̃(y) = E^y[φ(X_{τ_D})]` for `y ∈ D`. If
`τ_D < ∞` almost surely for every `X y`, `y ∈ D`, and `x ∈ D`, then the characteristic operator
is defined for `φ̃` at `x`, and `𝒜 φ̃(x) = 0`. No continuity of `φ̃` is assumed. -/
theorem hasCharacteristicOperatorAt_harmonicExtension {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    HasCharacteristicOperatorAt (X x) P φ' x 0 := by
  -- every small open `U ∋ x` has its closure in `D`
  have hev : ∀ᶠ U in (𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U},
      IsOpen U ∧ x ∈ U ∧ closure U ⊆ D := by
    obtain ⟨K, hK, hKc, hKD⟩ := exists_mem_nhds_isClosed_subset (hD.mem_nhds hx)
    exact eventually_inf_principal.2 (eventually_smallSets.2
      ⟨K, hK, fun U hU hUx ↦ ⟨hUx.1, hUx.2, (closure_minimal hU hKc).trans hKD⟩⟩)
  refine ⟨fun U hU hxU ↦ lintegral_firstExitTime_pos_of_isItoDiffusion (hX x) hU hxU, fun _ ↦ ?_,
    fun _ ↦ hev.mono fun U hU ↦ (integral_harmonicExtension_comp_firstExitTime hX hD hφ hφb
    hφ' hτ hU.1 hU.2.2 hU.2.1).1, fun _ ↦ ?_, fun _ ↦ rfl⟩
  · exact hev.mono fun U hU ↦ (hτ x hx).mono fun ω h ↦ ne_top_of_le_ne_top h
      (firstExitTime_mono (subset_closure.trans hU.2.2) 0 fun t ↦ X x t ω)
  · refine tendsto_const_nhds.congr' (hev.mono fun U hU ↦ ?_)
    have h :=
      (integral_harmonicExtension_comp_firstExitTime hX hD hφ hφb hφ' hτ hU.1 hU.2.2 hU.2.1).2
    simp only [h, sub_self, zero_div]

end AnalysisBase.Stochastic
