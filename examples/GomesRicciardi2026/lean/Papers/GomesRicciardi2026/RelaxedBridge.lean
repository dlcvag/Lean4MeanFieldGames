/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityProblems
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# The challenge's `IsAnisoBV` is the library's `HasBoxBV` (packet P5, step 1)

Record: `docs/proposals/GR-RELAX-1.md`. The challenge states the class
`IsAnisoBV` of the value function with the data `(u, g, τ, u0, uEnd, uLat)`, and the library has
`AnalysisBase.BoundedVariation.HasBoxBV` with the same fields. They differ in two places only:

* the test class: `TestC1 N` (a function with a `ContDiff ℝ 1` proof) against a bare
  `ContDiff ℝ 1` function;
* the pairing with the time measure: `integralSigned τ φ = ∫ φ dτ⁺ - ∫ φ dτ⁻` against Mathlib's
  integral against a vector measure `∫ᵛ φ ∂•τ`. They agree for every continuous `φ` once `τ` is
  carried by the cylinder (`integral_signed_eq_jordan`, which needs `φ` integrable for the total
  variation of `τ`, true for a continuous `φ` since `|τ|` is a finite measure carried by the
  bounded open cylinder).

The measures `cylMeasure`, `boxMeasure`, `lateralMeasure`, `lateralFaceMeasure` of the challenge are
definitionally those of the library (`boxCylinderMeasure`, `AnalysisBase.Domains.boxMeasure`, …),
and `Point N = Fin N → ℝ`, `SpaceTime N = ℝ × Point N`; the bridge checks this by `Iff.rfl`-style
unfolding.

* `integralSigned_eq_integral`: for `τ` carried by the cylinder and `φ` continuous,
  `integralSigned τ φ = ∫ᵛ φ ∂•τ`.
* `isAnisoBV_iff_hasBoxBV`: the two classes coincide, with the same witnesses.
* `IsAnisoBV.gradient_unique`, `IsAnisoBV.timeMeasure_unique`, `IsAnisoBV.initialTrace_unique`,
  `IsAnisoBV.terminalTrace_unique`, `IsAnisoBV.lateralTrace_unique`: the library's uniqueness for
  the challenge's class (so "the traces of `u`" and the value of the relaxed functional do not
  depend on the witnesses).
* `IsAnisoBV.of_contDiff`: a `C¹` function on `ℝ × ℝᴺ` is in the class with its classical data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- The pairing of `τ` with a continuous function: the challenge's `integralSigned` is Mathlib's
integral against a vector measure, when `τ` is carried by the cylinder. -/
theorem integralSigned_eq_integral (τ : SignedMeasure (SpaceTime N))
    (hτ : ∀ A : Set (SpaceTime N), MeasurableSet A → Disjoint A (cylinder a b T) → τ A = 0)
    {φ : SpaceTime N → ℝ} (hφ : Continuous φ) :
    integralSigned τ φ = ∫ᵛ z, φ z ∂•τ := by
  have hvar : τ.variation (AnalysisBase.Domains.boxCylinder a b T)ᶜ = 0 :=
    AnalysisBase.BoundedVariation.boxBV_variation_eq_zero_of_forall τ
      (AnalysisBase.Domains.measurableSet_boxCylinder a b T).compl fun A hA hAS =>
        hτ A hA (disjoint_compl_left.mono_left hAS)
  have hint : Integrable φ τ.variation :=
    AnalysisBase.BoundedVariation.boxBV_integrable_variation_of_continuous a b T hvar hφ
  exact (AnalysisBase.BoundedVariation.integral_signed_eq_jordan τ hint).symm

/-- **The challenge's class is the library's class.** Same witnesses, same fields; the test class
`TestC1` is the `C¹` functions, and `integralSigned` is the vector-measure integral. -/
theorem isAnisoBV_iff_hasBoxBV {u : SpaceTime N → ℝ} {g : SpaceTime N → Point N}
    {τ : SignedMeasure (SpaceTime N)} {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ} :
    IsAnisoBV a b T u g τ u0 uEnd uLat ↔
      AnalysisBase.BoundedVariation.HasBoxBV a b T u g τ u0 uEnd uLat := by
  constructor
  · intro h
    refine ⟨h.integrable_u, h.integrable_g, h.carried, h.integrable_u0, h.integrable_uEnd,
      h.integrable_uLat, ?_, ?_⟩
    · intro φ hφ
      have := h.green_time ⟨φ, hφ⟩
      rw [integralSigned_eq_integral τ h.carried hφ.continuous] at this
      exact this
    · intro φ hφ i
      exact h.green_space ⟨φ, hφ⟩ i
  · intro h
    refine ⟨h.integrable_u, h.integrable_g, h.carried, h.integrable_u0, h.integrable_uEnd,
      h.integrable_uLat, ?_, ?_⟩
    · intro φ
      rw [integralSigned_eq_integral τ h.carried φ.smooth.continuous]
      exact h.green_time φ.toFun φ.smooth
    · intro φ i
      exact h.green_space φ.toFun φ.smooth i

/-- The forward direction of `isAnisoBV_iff_hasBoxBV`. -/
theorem IsAnisoBV.toHasBoxBV {u : SpaceTime N → ℝ} {g : SpaceTime N → Point N}
    {τ : SignedMeasure (SpaceTime N)} {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
    (h : IsAnisoBV a b T u g τ u0 uEnd uLat) :
    AnalysisBase.BoundedVariation.HasBoxBV a b T u g τ u0 uEnd uLat :=
  isAnisoBV_iff_hasBoxBV.1 h

/-- Uniqueness of the spatial gradient (a.e.) for the challenge's class. -/
theorem IsAnisoBV.gradient_unique {u : SpaceTime N → ℝ} {g g' : SpaceTime N → Point N}
    {τ τ' : SignedMeasure (SpaceTime N)} {u0 u0' uEnd uEnd' : Point N → ℝ}
    {uLat uLat' : SpaceTime N → ℝ} (h : IsAnisoBV a b T u g τ u0 uEnd uLat)
    (h' : IsAnisoBV a b T u g' τ' u0' uEnd' uLat') (i : Fin N) :
    (fun z => g z i) =ᵐ[cylMeasure a b T] fun z => g' z i :=
  h.toHasBoxBV.gradient_unique h'.toHasBoxBV i

/-- Uniqueness of the time-derivative measure for the challenge's class. -/
theorem IsAnisoBV.timeMeasure_unique {u : SpaceTime N → ℝ} {g g' : SpaceTime N → Point N}
    {τ τ' : SignedMeasure (SpaceTime N)} {u0 u0' uEnd uEnd' : Point N → ℝ}
    {uLat uLat' : SpaceTime N → ℝ} (h : IsAnisoBV a b T u g τ u0 uEnd uLat)
    (h' : IsAnisoBV a b T u g' τ' u0' uEnd' uLat') : τ = τ' :=
  h.toHasBoxBV.timeMeasure_unique h'.toHasBoxBV

/-- Uniqueness of the initial trace (a.e. in `Ω`), for `T > 0`. -/
theorem IsAnisoBV.initialTrace_unique (hT : 0 < T) {u : SpaceTime N → ℝ}
    {g g' : SpaceTime N → Point N} {τ τ' : SignedMeasure (SpaceTime N)}
    {u0 u0' uEnd uEnd' : Point N → ℝ} {uLat uLat' : SpaceTime N → ℝ}
    (h : IsAnisoBV a b T u g τ u0 uEnd uLat) (h' : IsAnisoBV a b T u g' τ' u0' uEnd' uLat') :
    u0 =ᵐ[boxMeasure a b] u0' :=
  h.toHasBoxBV.initialTrace_unique hT h'.toHasBoxBV

/-- Uniqueness of the terminal trace (a.e. in `Ω`), for `T > 0`. -/
theorem IsAnisoBV.terminalTrace_unique (hT : 0 < T) {u : SpaceTime N → ℝ}
    {g g' : SpaceTime N → Point N} {τ τ' : SignedMeasure (SpaceTime N)}
    {u0 u0' uEnd uEnd' : Point N → ℝ} {uLat uLat' : SpaceTime N → ℝ}
    (h : IsAnisoBV a b T u g τ u0 uEnd uLat) (h' : IsAnisoBV a b T u g' τ' u0' uEnd' uLat') :
    uEnd =ᵐ[boxMeasure a b] uEnd' :=
  h.toHasBoxBV.terminalTrace_unique hT h'.toHasBoxBV

/-- Uniqueness of the lateral trace (a.e. for `dt ⊗ dσ`), for a nondegenerate box. -/
theorem IsAnisoBV.lateralTrace_unique (hab : ∀ i, a i < b i) {u : SpaceTime N → ℝ}
    {g g' : SpaceTime N → Point N} {τ τ' : SignedMeasure (SpaceTime N)}
    {u0 u0' uEnd uEnd' : Point N → ℝ} {uLat uLat' : SpaceTime N → ℝ}
    (h : IsAnisoBV a b T u g τ u0 uEnd uLat) (h' : IsAnisoBV a b T u g' τ' u0' uEnd' uLat') :
    uLat =ᵐ[lateralMeasure a b T] uLat' :=
  h.toHasBoxBV.lateralTrace_unique hab h'.toHasBoxBV

/-- A `C¹` function on `ℝ × ℝᴺ` is in the challenge's class, with its classical gradient, the
time measure `u_t dx dt`, and the values of `u` as traces (`0 ≤ T`, nondegenerate box, `N = n+1`).
-/
theorem IsAnisoBV.of_contDiff {n : ℕ} {a b : Point (n + 1)} (hab : ∀ i, a i < b i)
    (hT : 0 ≤ T) {u : SpaceTime (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) :
    IsAnisoBV a b T u (fun z i => fderiv ℝ u z (0, Pi.single i 1))
      ((cylMeasure a b T).withDensityᵥ fun z => fderiv ℝ u z (1, 0))
      (fun x => u (0, x)) (fun x => u (T, x)) u :=
  isAnisoBV_iff_hasBoxBV.2 (AnalysisBase.BoundedVariation.HasBoxBV.of_contDiff hab hT hu)

end GomesRicciardiChallenge
end
