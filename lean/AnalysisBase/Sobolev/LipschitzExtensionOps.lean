/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Sobolev.LipschitzExtensionAux

/-!
# Elementary operators on `W^{1,p}` with their effect on values

Each statement packages a bounded linear operator on Sobolev spaces together with the almost
everywhere description of its value, which is all the gluing argument for the extension operator
needs:

* `exists_compAffineL`: composition with an affine isometry equivalence.
* `exists_localizeL`: localization by a smooth compactly supported cut-off.
* `exists_smulL`: multiplication by a smooth compactly supported function.
* `exists_epigraphExtensionL`: reflection extension from the region above a Lipschitz graph.
-/

open MeasureTheory TopologicalSpace Filter Module
open scoped ContDiff ENNReal NNReal Topology Gradient

namespace AnalysisBase.Sobolev

section Ops

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Composition with an affine isometry equivalence `e`, from `W^{1,p}(V)` to `W^{1,p}(U)` when
`U = e ⁻¹' V`. -/
theorem exists_compAffineL (e : E ≃ᵃⁱ[ℝ] F) {U : Opens E} {V : Opens F}
    (hUV : (U : Set E) = e ⁻¹' (V : Set F)) :
    ∃ T : W1p volume V p →L[ℝ] W1p volume U p, ∀ w : W1p volume V p,
      ∀ᵐ x ∂(volume.restrict (U : Set E)),
        TauCeti.W1p.value (T w) x = TauCeti.W1p.value w (e x) :=
  ⟨w1p_compMeasurePreservingL (Φ := ⇑e) (measurePreserving_affineIsometryEquiv e) hUV
      (locallyLipschitzOn_affineIsometryEquiv e _) (M := 1)
      (fun x _ => norm_fderiv_affineIsometryEquiv_le e x),
    fun w => w1p_value_compMeasurePreservingL_ae (Φ := ⇑e)
      (measurePreserving_affineIsometryEquiv e) hUV
      (locallyLipschitzOn_affineIsometryEquiv e _) (M := 1)
      (fun x _ => norm_fderiv_affineIsometryEquiv_le e x) w⟩

/-- Localization `W^{1,p}(U) → W^{1,p}(Ω)` by a smooth compactly supported cut-off `ψ`: the value
is `ψ w` on `U` and `0` elsewhere. -/
theorem exists_localizeL {U Ω : Opens E} (hU : U ≤ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) :
    ∃ T : W1p volume U p →L[ℝ] W1p volume Ω p, ∀ w : W1p volume U p,
      ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
        TauCeti.W1p.value (T w) x =
          (U : Set E).indicator (fun x => ψ x • TauCeti.W1p.value w x) x := by
  obtain ⟨M, hM0, hM1, hM2⟩ := exists_bound_of_contDiff_hasCompactSupport hψ hψc
  exact ⟨w1p_localizeL hU ψ hψ hM0 (fun x _ => hM1 x) (fun x _ => hM2 x) hs,
    fun w => w1p_value_localizeL_ae hU hψ hM0 (fun x _ => hM1 x) (fun x _ => hM2 x) hs w⟩

/-- Multiplication by a smooth compactly supported function. -/
theorem exists_smulL {Ω : Opens E} {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume Ω p, ∀ w : W1p volume Ω p,
      ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
        TauCeti.W1p.value (T w) x = η x • TauCeti.W1p.value w x := by
  obtain ⟨M, hM0, hM1, hM2⟩ := exists_bound_of_contDiff_hasCompactSupport hη hηc
  refine ⟨TauCeti.W1p.contDiffSMulL η hη hM0 (fun x _ => hM1 x) (fun x _ => hM2 x), fun w => ?_⟩
  rw [TauCeti.W1p.contDiffSMulL_apply hη hM0 (fun x _ => hM1 x) (fun x _ => hM2 x) w]
  exact TauCeti.W1p.value_contDiffSMul_ae hη hM0 (fun x _ => hM1 x) (fun x _ => hM2 x) w

/-- Restriction `Lᵖ(V) → Lᵖ(U)` for open sets `U ⊆ V`, as a continuous linear map. -/
theorem exists_restrictLpL {U V : Opens E} (hUV : U ≤ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ R : Lp ℝ p (volume.restrict (V : Set E)) →L[ℝ] Lp ℝ p (volume.restrict (U : Set E)),
      ∀ g, ∀ᵐ y ∂(volume.restrict (U : Set E)), R g y = g y := by
  have hsub : (U : Set E) ⊆ (V : Set E) := SetLike.coe_subset_coe.2 hUV
  have hle : volume.restrict (U : Set E) ≤ volume.restrict (V : Set E) :=
    Measure.restrict_mono hsub le_rfl
  have hmem : ∀ g : Lp ℝ p (volume.restrict (V : Set E)),
      MemLp g p (volume.restrict (U : Set E)) := fun g => (Lp.memLp g).mono_measure hle
  have hadd : ∀ f g : Lp ℝ p (volume.restrict (V : Set E)),
      (hmem (f + g)).toLp (f + g) = (hmem f).toLp f + (hmem g).toLp g := by
    intro f g
    apply Lp.ext
    filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g),
      (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact h5
  have hsmul : ∀ (c : ℝ) (f : Lp ℝ p (volume.restrict (V : Set E))),
      (hmem (c • f)).toLp (c • f) = c • (hmem f).toLp f := by
    intro c f
    apply Lp.ext
    filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp f),
      (hmem f).coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c f)]
      with y h1 h2 h3 h5
    rw [h1, h2, Pi.smul_apply, h3]
    exact h5
  refine ⟨LinearMap.mkContinuous
    { toFun := fun g => (hmem g).toLp g
      map_add' := hadd
      map_smul' := fun c f => hsmul c f } 1 (fun g => ?_), fun g => ?_⟩
  · rw [one_mul]
    change ‖(hmem g).toLp g‖ ≤ ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ hle)
  · filter_upwards [(hmem g).coeFn_toLp] with y hy
    exact hy

/-- Reflection extension from the region above a Lipschitz graph to the whole of `ℝ × E`. -/
theorem exists_epigraphExtensionL {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∃ T : W1p volume (normalEpigraph φ) p →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p,
      ∀ w : W1p volume (normalEpigraph φ) p,
        ∀ᵐ z ∂(volume.restrict ((normalEpigraph φ : Opens (WithLp 2 (ℝ × E))) :
            Set (WithLp 2 (ℝ × E)))),
          TauCeti.W1p.value (T w) z = TauCeti.W1p.value w z := by
  refine ⟨w1p_normalEpigraphExtensionL hφ, fun w => ?_⟩
  have h := w1p_value_restrictL_ae (le_top : normalEpigraph φ ≤ ⊤)
    (w1p_normalEpigraphExtensionL hφ w)
  rw [w1p_restrictL_normalEpigraphExtensionL hφ w] at h
  exact h.symm

end Ops

end AnalysisBase.Sobolev
