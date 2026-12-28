/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# The cylinder Sobolev graph: closedness, duality and uniqueness

Closedness, completeness and reflexivity of the weak-derivative graph adapt the closed-graph
argument of Brezis, Proposition 9.1, p. 264, to the periodic cylinder with the maximum graph
norm. Separability of the dual adapts Brezis, Proposition 3.25 and Corollary 3.27, pp. 73–74.
Uniqueness of weak derivatives adapts the test-separation argument of Brezis, §9.1, p. 263,
footnote 2, and Corollary 4.24, p. 110, to periodic C¹ tests vanishing at both time faces.
The definitions are those of `Spec/Sobolev/Cylinder`.
-/

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.Cylinder

/-- Weak derivative equations persist under convergence in the graph norm. -/
theorem weakGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakGraph d T p : Set (Jet d T p)) := by
  sorry

/-- The weak derivative graph is a Banach space for every `1 ≤ p ≤ ∞`. -/
instance sobolevGraph_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (SobolevGraph d T p) := by
  sorry

/-- The weak derivative graph is reflexive at the usual open range of exponents. -/
theorem sobolevGraph_reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SobolevGraph d T p)) := by
  sorry

/-- The Sobolev graph has separable strong dual for `1 < p < ∞`. -/
theorem sobolevGraph_separableDual (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p)) := by
  sorry

/-- An integrable function on the cylinder that integrates to zero against all interior-time `C¹`
periodic test functions vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_c1PeriodicTest_interiorTime
    {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (h_int : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      ∫ z, f z * φ.toCylinder z ∂cylinderMeasure d T = 0) :
    f =ᵐ[cylinderMeasure d T] 0 := by
  sorry

/-- Weak time derivatives on the cylinder are unique almost everywhere. -/
theorem HasWeakTimeDeriv.unique {d : ℕ} {T : ℝ} {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakTimeDeriv (d := d) (T := T) f g₁)
    (h₂ : HasWeakTimeDeriv (d := d) (T := T) f g₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ := by
  sorry

/-- Weak spatial derivatives on the cylinder are unique almost everywhere. -/
theorem HasWeakSpaceDeriv.unique {d : ℕ} {T : ℝ} {i : Fin d}
    {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakSpaceDeriv (d := d) (T := T) i f g₁)
    (h₂ : HasWeakSpaceDeriv (d := d) (T := T) i f g₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ := by
  sorry

/-- The value projection `valueMap : SobolevGraph d T p →L[ℝ] CylinderLp d T p` is injective:
a Sobolev jet is uniquely determined by its value coordinate. -/
theorem valueMap_injective (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (valueMap d T p) := by
  sorry

end AnalysisBase.Sobolev.Cylinder
