/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LipschitzLevelSets
import AnalysisBase.Interface.GeometricMeasure.LipschitzNull

/-!
# The derivative of a left inverse of a locally Lipschitz map

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.3(ii) (p. 107): for locally Lipschitz `f, g : ℝ^n → ℝ^n` and
`Y := {x | g (f x) = x}`, `Dg(f x) Df(x) = I` for `ℒⁿ`-a.e. `x ∈ Y`, both derivatives existing.

The proof is the book's: by Rademacher `Df` exists a.e. and `Dg` exists off a null set `Z`, whose
image `g(Z)` is null because `g` is locally Lipschitz; at the remaining points of `Y` the chain
rule applies, and `g ∘ f - id` vanishes on `Y`, so its derivative is `0` a.e. there by
Theorem 3.3(i).
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Set TopologicalSpace
open scoped NNReal

/-- A locally Lipschitz map `ℝⁿ → ℝᵐ`, `n ≤ m`, sends Lebesgue null sets to null sets. -/
theorem volume_image_eq_zero_of_locallyLipschitz {n m : ℕ} (hnm : n ≤ m)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : LocallyLipschitz g)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0) : volume (g '' N) = 0 := by
  choose K t ht hlip using hg
  obtain ⟨T, hTc, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := t) ht
  have hsub : g '' N ⊆ ⋃ x ∈ T, g '' (N ∩ t x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ y : y ∈ ⋃ x ∈ T, t x)
    exact mem_iUnion₂.mpr ⟨x, hx, y, ⟨hy, hyx⟩, rfl⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).mpr fun x _ => ?_)
  exact volume_image_eq_zero_of_lipschitzOnWith hnm ((hlip x).mono inter_subset_right)
    (measure_mono_null inter_subset_left hN)

/-- **Derivative of a left inverse** (Evans–Gariepy, Theorem 3.3(ii), p. 107). -/
theorem ae_fderiv_comp_eq_id_of_locallyLipschitz {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂volume.restrict {x | g (f x) = x},
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g (f x) ∧
        (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hY : MeasurableSet {x | g (f x) = x} :=
    (isClosed_eq (hg.continuous.comp hf.continuous) continuous_id).measurableSet
  have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ f x :=
    Lp.ae_differentiableAt_of_locallyLipschitz hf
  have h2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      g (f x) = x → DifferentiableAt ℝ g (f x) := by
    have hZ : volume (g '' {y | ¬ DifferentiableAt ℝ g y}) = 0 :=
      volume_image_eq_zero_of_locallyLipschitz le_rfl hg
        (ae_iff.mp (Lp.ae_differentiableAt_of_locallyLipschitz hg))
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hZ
    simp only [mem_ofPred_eq, not_imp] at hx
    exact ⟨f x, hx.2, hx.1⟩
  have h3 : ∀ᵐ x ∂volume.restrict {x | g (f x) = x},
      HasFDerivAt (fun x => g (f x) - x) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := by
    have hF : LocallyLipschitz (fun x => g (f x) - x) :=
      (hg.comp hf).sub LipschitzWith.id.locallyLipschitz
    have := Lp.ae_hasFDerivAt_zero_of_locallyLipschitz hF
    have hset : {x | g (f x) - x = 0} = {x | g (f x) = x} := by
      ext x; simp [sub_eq_zero]
    rwa [hset] at this
  have h1' := ae_restrict_of_ae (s := {x | g (f x) = x}) h1
  have h2' := (ae_restrict_iff' hY).mpr h2
  filter_upwards [ae_restrict_mem hY, h1', h2', h3] with x hxY hx1 hx2 hx3
  refine ⟨hx1, hx2, ?_⟩
  have hc : HasFDerivAt (fun x => g (f x) - x)
      ((fderiv ℝ g (f x)).comp (fderiv ℝ f x) - ContinuousLinearMap.id ℝ _) x :=
    (hx2.hasFDerivAt.comp x hx1.hasFDerivAt).sub (hasFDerivAt_id x)
  have := hc.unique hx3
  exact sub_eq_zero.mp this

end AnalysisBase.GeometricMeasure
