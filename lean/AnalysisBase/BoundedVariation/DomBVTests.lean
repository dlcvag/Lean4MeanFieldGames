/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBV

/-!
# Wider test classes for `HasDomBV`

The two Green identities of `HasDomBV` are tested against globally `C¹` functions of `ℝ × E`. Here
they are extended to tests that are `C¹` only on a neighbourhood `V` of the closed cylinder
`[0,T] × closure Ω` (an open set `V ⊇ [0,T] × closure Ω`; the value of the test outside `V`
is irrelevant, so it is a function on `ℝ × E` that is `C¹` on `V` and arbitrary elsewhere).

The argument is a cutoff: `χ φ` is globally `C¹` and agrees with `φ` on the compact set
`K = [0,T] × closure Ω`. Every term of the two identities involves `φ` only on `K`, and its
derivative only at points of the open cylinder, which is an open subset of `K`.

* `domBV_exists_C1_extension`: the globally `C¹` extension from a neighbourhood of a compact set.
* `HasDomBV.green_time_of_contDiffOn`, `HasDomBV.green_space_of_contDiffOn`: the identities for
  tests that are `C¹` on a neighbourhood of the closed cylinder.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Extension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **A `C¹` function near a compact set agrees on it with a globally `C¹` function.** If `φ` is
`C¹` on an open set `V` and `K ⊆ V` is compact, there is `ψ` of class `C¹` on all of `X` with
`ψ = φ` on `K`. -/
theorem domBV_exists_C1_extension {V K : Set X} {φ : X → ℝ} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ 1 φ V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ ψ : X → ℝ, ContDiff ℝ 1 ψ ∧ ∀ z ∈ K, ψ z = φ z := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_thickening hK.isClosed (self_subset_thickening hr K)
  have hts : tsupport χ ⊆ cthickening r K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  have hχV : tsupport χ ⊆ V := hts.trans hsub
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  refine ⟨fun z => χ z * φ z, ?_, fun z hz => by simp [(h1 z).1 hz]⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ V
  · exact hχ1.contDiffAt.mul (hφ.contDiffAt (hV.mem_nhds hz))
  · have hev : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχV h)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hev.mono fun y hy => by simp [hy])

end Extension

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- A function `C¹` on a neighbourhood of the closed cylinder has the same derivative as its
globally `C¹` extension at the points of the open cylinder. -/
private theorem fderiv_eq_of_extension (hC : C2Collar Ω δ U)
    {φ ψ : ℝ × E → ℝ} (hψK : ∀ z ∈ Icc (0 : ℝ) T ×ˢ closure Ω, ψ z = φ z)
    {z : ℝ × E} (hz : z ∈ domCylinder Ω T) : fderiv ℝ ψ z = fderiv ℝ φ z := by
  have : ψ =ᶠ[𝓝 z] φ := Filter.eventuallyEq_of_mem
    ((domCylinder_isOpen hC.isOpen_domain).mem_nhds hz)
    (fun y hy => hψK y (domCylinder_subset_Icc Ω T hy))
  exact this.fderiv_eq

/-- **The time Green identity for tests that are `C¹` on a neighbourhood of the closed
cylinder.** -/
theorem green_time_of_contDiffOn (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hT : 0 ≤ T) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {V : Set (ℝ × E)} (hV : IsOpen V)
    (hKV : Icc (0 : ℝ) T ×ˢ closure Ω ⊆ V) {φ : ℝ × E → ℝ} (hφ : ContDiffOn ℝ 1 φ V) :
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T =
      -(∫ᵛ z, φ z ∂•τ) + (∫ x, uEnd x * φ (T, x) ∂μ.restrict Ω)
        - ∫ x, u0 x * φ (0, x) ∂μ.restrict Ω := by
  obtain ⟨ψ, hψ, hψK⟩ := domBV_exists_C1_extension hV hφ
    (isCompact_Icc.prod hbdd.isCompact_closure) hKV
  have e := h.green_time ψ hψ
  have hae : ∀ᵐ z ∂domCylinderMeasure Ω μ T, z ∈ domCylinder Ω T :=
    ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)
  have h1 : ∫ z, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T =
      ∫ z, u z * fderiv ℝ ψ z (1, 0) ∂domCylinderMeasure Ω μ T := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [fderiv_eq_of_extension (T := T) hC hψK hz]
  have h2 : ∫ᵛ z, φ z ∂•τ = ∫ᵛ z, ψ z ∂•τ := by
    refine VectorMeasure.integral_congr_ae ?_
    have : ∀ᵐ z ∂τ.variation, z ∈ domCylinder Ω T := by
      rw [ae_iff]
      exact h.variation_compl_eq_zero hC
    filter_upwards [this] with z hz
    exact (hψK z (domCylinder_subset_Icc Ω T hz)).symm
  have hΩae : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hC.isOpen_domain.measurableSet
  have h3 : ∫ x, uEnd x * φ (T, x) ∂μ.restrict Ω = ∫ x, uEnd x * ψ (T, x) ∂μ.restrict Ω := by
    refine integral_congr_ae ?_
    filter_upwards [hΩae] with x hx
    rw [hψK (T, x) ⟨⟨hT, le_rfl⟩, subset_closure hx⟩]
  have h4 : ∫ x, u0 x * φ (0, x) ∂μ.restrict Ω = ∫ x, u0 x * ψ (0, x) ∂μ.restrict Ω := by
    refine integral_congr_ae ?_
    filter_upwards [hΩae] with x hx
    rw [hψK (0, x) ⟨⟨le_rfl, hT⟩, subset_closure hx⟩]
  rw [h1, h2, h3, h4]
  exact e

/-- **The space Green identity for tests that are `C¹` on a neighbourhood of the closed
cylinder.** -/
theorem green_space_of_contDiffOn (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {V : Set (ℝ × E)} (hV : IsOpen V)
    (hKV : Icc (0 : ℝ) T ×ˢ closure Ω ⊆ V) {φ : ℝ × E → ℝ} (hφ : ContDiffOn ℝ 1 φ V) (v : E) :
    ∫ z, (u z * fderiv ℝ φ z (0, v) + g z v * φ z) ∂domCylinderMeasure Ω μ T =
      ∫ z, uLat z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T := by
  obtain ⟨ψ, hψ, hψK⟩ := domBV_exists_C1_extension hV hφ
    (isCompact_Icc.prod hbdd.isCompact_closure) hKV
  have e := h.green_space ψ hψ v
  have hae : ∀ᵐ z ∂domCylinderMeasure Ω μ T, z ∈ domCylinder Ω T :=
    ae_restrict_mem (measurableSet_domCylinder hC.isOpen_domain)
  have h1 : ∫ z, (u z * fderiv ℝ φ z (0, v) + g z v * φ z) ∂domCylinderMeasure Ω μ T =
      ∫ z, (u z * fderiv ℝ ψ z (0, v) + g z v * ψ z) ∂domCylinderMeasure Ω μ T := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [fderiv_eq_of_extension (T := T) hC hψK hz,
      hψK z (domCylinder_subset_Icc Ω T hz)]
  have h2 : ∫ z, uLat z * φ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T =
      ∫ z, uLat z * ψ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T := by
    refine integral_congr_ae ?_
    filter_upwards [domLateral_ae_mem (μ := μ) (T := T) hC hbdd] with z hz
    rw [hψK z ⟨hz.1, frontier_subset_closure hz.2⟩]
  rw [h1, h2]
  exact e

end HasDomBV

end

end AnalysisBase.BoundedVariation
