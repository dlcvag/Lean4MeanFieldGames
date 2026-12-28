/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVTraces

/-!
# Recognition of `HasBoxBV` from its interior structure

The way back from the periodic notions to the box passes through the *interior* structure of a
function on the box cylinder: `u, g ∈ L¹`, the spatial weak derivative against tests with compact
support in the open cylinder, and the time identity with traces. This file proves that this is
enough for `HasBoxBV`: the lateral trace is then **constructed** as the Sobolev trace of the slices
(`cylTrace`), and the lateral Green identity is `cylTrace_green`.

* `hasBoxBV_of_interior`: interior structure, time Green identity with traces `⟹ HasBoxBV` (for
  some lateral trace).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

set_option linter.unusedSectionVars false

local instance boxBVBack_isAddHaarMeasure_volume_prod (N : ℕ) :
    (volume : Measure (ℝ × (Fin N → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- **Recognition of `HasBoxBV` from its interior structure.** If `u, g ∈ L¹(Q_T)`, the spatial
weak derivative of `u` is `g` against tests with compact support in the open cylinder, the signed
measure `τ` is carried by the open cylinder, and the time identity holds with the `L¹(Ω)` traces
`u0`, `uEnd` against all `C¹` tests, then `u` is `HasBoxBV` for the lateral trace `cylTrace`. -/
theorem hasBoxBV_of_interior (hlt : ∀ i, a i < b i)
    {u : ℝ × (Fin (n + 1) → ℝ) → ℝ} {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {u0 uEnd : (Fin (n + 1) → ℝ) → ℝ}
    (hu : Integrable u (boxCylinderMeasure a b T))
    (hg : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T))
    (hτ : ∀ A : Set (ℝ × (Fin (n + 1) → ℝ)), MeasurableSet A → Disjoint A (boxCylinder a b T) →
      τ A = 0)
    (hu0 : Integrable u0 (boxMeasure a b)) (huEnd : Integrable uEnd (boxMeasure a b))
    (hspace : ∀ i, HasWeakDerivOn (volume : Measure (ℝ × (Fin (n + 1) → ℝ)))
      (boxCylinder a b T) (spatialDir i) u (fun z => g z i))
    (htime : ∀ φ : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ →
      ∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T =
        -(∫ᵛ z, φ z ∂•τ) + (∫ x, uEnd x * φ (T, x) ∂boxMeasure a b)
          - ∫ x, u0 x * φ (0, x) ∂boxMeasure a b) :
    ∃ uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ, HasBoxBV a b T u g τ u0 uEnd uLat := by
  have hu1 : MemLp u 1 (boxCylinderMeasure a b T) := memLp_one_iff_integrable.2 hu
  have hg1 : ∀ i, MemLp (fun z => g z i) 1 (boxCylinderMeasure a b T) :=
    fun i => memLp_one_iff_integrable.2 (hg i)
  haveI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let w : BoxCylW1p a b T 1 :=
    ⟨(hu1.toLp u, fun i => (hg1 i).toLp _), (mem_cylSpatialGraph_iff _).2 fun i =>
      (hspace i).congr_ae (MemLp.coeFn_toLp hu1).symm (MemLp.coeFn_toLp (hg1 i)).symm⟩
  have hwu : ⇑(cylValue w) =ᵐ[boxCylinderMeasure a b T] u := MemLp.coeFn_toLp hu1
  have hwg : ∀ i, ⇑(cylGradient i w) =ᵐ[boxCylinderMeasure a b T] fun z => g z i :=
    fun i => MemLp.coeFn_toLp (hg1 i)
  refine ⟨⇑(cylTrace hlt T ENNReal.one_ne_top w), hu, hg, hτ, hu0, huEnd,
    (Lp.memLp _).integrable Fact.out, htime, fun φ hφ i => ?_⟩
  have key := cylTrace_green hlt ENNReal.one_ne_top w hφ i
  have e1 : ∫ z, cylValue w z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
      ∫ z, u z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T :=
    integral_congr_ae (hwu.mono fun z hz => by simp [hz])
  have e2 : ∫ z, cylGradient i w z * φ z ∂boxCylinderMeasure a b T =
      ∫ z, g z i * φ z ∂boxCylinderMeasure a b T :=
    integral_congr_ae ((hwg i).mono fun z hz => by simp [hz])
  have i1 : Integrable (fun z => u z * fderiv ℝ φ z (0, Pi.single i 1))
      (boxCylinderMeasure a b T) :=
    boxBV_integrable_mul_continuous a b T hu
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have i2 := boxBV_integrable_mul_continuous a b T (hg i) hφ.continuous
  rw [integral_add i1 i2, ← e1, ← e2]
  exact key

end

end AnalysisBase.BoundedVariation
