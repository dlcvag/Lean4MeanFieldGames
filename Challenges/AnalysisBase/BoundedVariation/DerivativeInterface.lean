/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# The BV derivative interface

The equivalence of the test-field definition of BV with the existence of a finite vector-measure
derivative, its uniqueness and exact mass, invariance under almost-everywhere equality, and the
Lebesgue decomposition of signed derivatives and of each coordinate of a BV derivative. Sources:
Evans–Gariepy, revised edition, Definition 5.1 (p. 194), Theorem 5.1 (pp. 194–195), §5.1
notation and remarks (pp. 196–197), and Theorem 1.31 (p. 52).
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- On open sets, finite variational BV is equivalent to a finite vector derivative. -/
theorem memBV_iff_gradient {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (u : E d → ℝ) :
    MemBV Ω u ↔ ∃ D : VectorMeasure (E d) (E d), HasBVGradient Ω u D := by
  sorry

/-- The distributional derivative bounds the isotropic variational supremum. -/
theorem variation_le_gradient_mass {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) :
    variation Ω u ≤ D.variation univ := by
  sorry

/-- A finite representing derivative implies bounded variation. -/
theorem memBV_of_hasBVGradient {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) : MemBV Ω u := by
  sorry

/-- The zero-extended derivative is unique and its Euclidean mass is the variation. -/
theorem gradient_unique_mass {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D D' : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (hD' : HasBVGradient Ω u D') :
    D = D' ∧ D.variation univ = variation Ω u := by
  sorry

/-- A finite distributional BV gradient extended by zero outside the domain is unique. -/
theorem gradient_unique {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D D' : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (hD' : HasBVGradient Ω u D') : D = D' := by
  sorry

/-- The variational supremum depends only on the almost-everywhere class on the domain. -/
theorem variation_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) : variation Ω u = variation Ω v := by
  sorry

/-- BV membership depends only on the almost-everywhere class on the domain. -/
theorem memBV_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) : MemBV Ω u ↔ MemBV Ω v := by
  sorry

/-- The same vector measure differentiates any two almost-everywhere equal representatives. -/
theorem hasBVGradient_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    {D : VectorMeasure (E d) (E d)} (huv : u =ᵐ[volume.restrict Ω] v) :
    HasBVGradient Ω u D ↔ HasBVGradient Ω v D := by
  sorry

/-- Canonical Lebesgue decomposition of a finite signed time-derivative measure. -/
theorem signedMeasure_decomposition {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ] :
    Integrable (μ.rnDeriv ρ) ρ ∧
      μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (μ.singularPart ρ).variation ⟂ₘ ρ ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation =
        ρ.withDensity (fun x => ‖μ.rnDeriv ρ x‖ₑ) := by
  sorry

/-- A signed-measure density and singular part are uniquely determined. -/
theorem signedMeasure_decomposition_unique {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
    {f : α → ℝ} {ν : SignedMeasure α} (hf : Integrable f ρ)
    (hν : ν.variation ⟂ₘ ρ) (hμ : μ = ρ.withDensityᵥ f + ν) :
    f =ᵐ[ρ] μ.rnDeriv ρ ∧ ν = μ.singularPart ρ := by
  sorry

/-- Both Lebesgue components retain the null sets of the original total variation. -/
theorem signedMeasure_decomposition_null {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
    {s : Set α} (hμ : μ.variation s = 0) :
    (μ.singularPart ρ).variation s = 0 ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation s = 0 := by
  sorry

/-- Each coordinate of the BV gradient has a canonical density and a singular part,
both still extended by zero outside the domain. Coordinate zero is the time component. -/
theorem HasBVGradient.coord_decomposition {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)} (hD : HasBVGradient Ω u D)
    (i : Fin d) :
    let μ : SignedMeasure (E d) := D.mapRange
      (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous
    let ρ : Measure (E d) := volume.restrict Ω
    Integrable (μ.rnDeriv ρ) ρ ∧
      μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (μ.singularPart ρ).variation ⟂ₘ ρ ∧
      (μ.singularPart ρ).variation Ωᶜ = 0 ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation Ωᶜ = 0 := by
  sorry

end AnalysisBase.BoundedVariation
