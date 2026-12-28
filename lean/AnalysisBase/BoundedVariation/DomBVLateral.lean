/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVSlices
import AnalysisBase.BoundedVariation.DomBVLinear
import AnalysisBase.Sobolev.ConvexTraceOperator

/-!
# The lateral trace of the BV class on a domain cylinder is the trace of the slices

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat`, `Ω` bounded convex with a `C²` collar, the lateral
witness is, for almost every `t ∈ (0,T)`, the Sobolev trace `trace μ Ω u(t,·) g(t,·)` of the slice
(`HasDomBV.ae_uLat_eq_trace`), and it is bounded in `L¹(dt ⊗ σ)` by `K` times the `L¹` norms of `u`
and `g`, with `K` depending on `Ω` only (`HasDomBV.lateral_L1_le`).

Box counterparts. `HasBoxBV.uLat_ae_eq_cylTrace_one` (`BoxBVTraces`) identifies `uLat` with the
trace `cylTrace` of the Bochner element `(u, g) ∈ L¹(0,T; W^{1,1}(Ω))`, and
`HasBoxBV.lateral_L1_le`, `HasBoxBV.lateral_L1_sub_le` (`BoxBVLateralBound`) are the `L¹` bounds.
What changed: there is no Bochner space `L¹(0,T; W^{1,1}(Ω))` or operator `cylTrace` on a domain;
the statement is made slice by slice, with the trace `trace` of `Sobolev/ConvexTraceOperator`, whose
characterisation `trace_ae_eq_of_green` by the Green identity replaces the face-by-face
`HasBoxBV.lateralTrace_unique`. The trace inequality used is
`exists_eLpNorm_trace_le_of_memW1pOn` integrated in `t`.

* `HasDomBV.ae_uLat_eq_trace`: `uLat(t,·) = trace u(t,·) g(t,·)` `σ`-a.e., for a.e. `t`.
* `HasDomBV.lateral_L1_le`, `HasDomBV.lateral_L1_sub_le`: the `L¹` bounds.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.OpenWeak
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- **The lateral witness is the Sobolev trace of the slices.** For `Ω` convex, bounded and
nonempty with a `C²` collar, for almost every `t ∈ (0,T)` the function `uLat(t,·)` is the trace of
the `W^{1,1}(Ω)` function `u(t,·)` with gradient `g(t,·)`, `σ`-almost everywhere. Mirrors
`HasBoxBV.uLat_ae_eq_cylTrace_one`. -/
theorem ae_uLat_eq_trace (hC : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (fun x => uLat (t, x)) =ᵐ[collarSurfaceMeasure Ω μ]
        trace μ Ω (fun x => u (t, x)) (fun x => g (t, x)) := by
  filter_upwards [h.ae_memW1pOn_slice hC hbdd, h.slice_green_ae_all hC hbdd] with t hW ht
  obtain ⟨-, -, hl, hall⟩ := ht
  exact trace_ae_eq_of_green hC hconv hbdd hne hW hl hall

/-- **The `L¹` trace inequality for the BV class on a domain cylinder.** There is a constant `K`,
depending only on `Ω` and `μ`, such that the lateral witness of every `HasDomBV` function is
bounded in `L¹(dt ⊗ σ)` by `K (‖u‖_{L¹(Q)} + ‖g‖_{L¹(Q)})`, `‖g z‖` the operator norm. Mirrors
`HasBoxBV.lateral_L1_le`. -/
theorem lateral_L1_le (hC : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (u : ℝ × E → ℝ) (g : ℝ × E → E →L[ℝ] ℝ)
      (τ : SignedMeasure (ℝ × E)) (u0 uEnd : E → ℝ) (uLat : ℝ × E → ℝ),
      HasDomBV Ω μ T u g τ u0 uEnd uLat →
      ∫ z, |uLat z| ∂domLateralMeasure Ω μ T ≤
        K * ((∫ z, |u z| ∂domCylinderMeasure Ω μ T) + ∫ z, ‖g z‖ ∂domCylinderMeasure Ω μ T) := by
  obtain ⟨C, hCt, hCle⟩ := exists_eLpNorm_trace_le_of_memW1pOn (μ := μ) hC hconv hbdd hne
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun T u g τ u0 uEnd uLat h => ?_⟩
  have hσ := isFiniteMeasure_collarSurfaceMeasure (μ := μ) hC hbdd
  set σ := collarSurfaceMeasure Ω μ with hσdef
  set A : ℝ → ℝ := fun t => ∫ x in Ω, |u (t, x)| ∂μ with hA
  set B : ℝ → ℝ := fun t => ∫ x in Ω, ‖g (t, x)‖ ∂μ with hB
  set L : ℝ → ℝ := fun t => ∫ x, |uLat (t, x)| ∂σ with hL
  have hQ := domCylinderMeasure_eq_prod (Ω := Ω) (μ := μ) (T := T)
  have hLat : domLateralMeasure Ω μ T = (volume.restrict (Ioo (0 : ℝ) T)).prod σ := rfl
  have iu : Integrable (fun z => |u z|)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (μ.restrict Ω)) := by
    rw [← hQ]; exact h.integrable_u.abs
  have ig : Integrable (fun z => ‖g z‖)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (μ.restrict Ω)) := by
    rw [← hQ]; exact h.integrable_g_clm.norm
  have il : Integrable (fun z => |uLat z|) ((volume.restrict (Ioo (0 : ℝ) T)).prod σ) := by
    rw [← hLat]; exact h.integrable_uLat.abs
  have hAi : Integrable A (volume.restrict (Ioo (0 : ℝ) T)) := iu.integral_prod_left
  have hBi : Integrable B (volume.restrict (Ioo (0 : ℝ) T)) := ig.integral_prod_left
  have hLi : Integrable L (volume.restrict (Ioo (0 : ℝ) T)) := il.integral_prod_left
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), L t ≤ C.toReal * (A t + B t) := by
    filter_upwards [h.ae_memW1pOn_slice hC hbdd, h.ae_uLat_eq_trace hC hconv hbdd hne,
      h.ae_integrable_slice_u, h.ae_integrable_slice_g, h.ae_integrable_slice_uLat hC hbdd]
      with t hW htr hu hg hl
    have e1 : ENNReal.ofReal (L t) = eLpNorm (fun x => uLat (t, x)) 1 σ := by
      rw [eLpNorm_one_eq_lintegral_enorm hl.1, ← ofReal_integral_norm_eq_lintegral_enorm hl]
      simp only [hL, Real.norm_eq_abs]
      rfl
    have e2 : ENNReal.ofReal (A t) = eLpNorm (fun x => u (t, x)) 1 (μ.restrict Ω) := by
      rw [eLpNorm_one_eq_lintegral_enorm hu.1, ← ofReal_integral_norm_eq_lintegral_enorm hu]
      simp only [hA, Real.norm_eq_abs]
    have e3 : ENNReal.ofReal (B t) = eLpNorm (fun x => g (t, x)) 1 (μ.restrict Ω) := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.1, ← ofReal_integral_norm_eq_lintegral_enorm hg]
    have hA0 : 0 ≤ A t := integral_nonneg fun x => abs_nonneg _
    have hB0 : 0 ≤ B t := integral_nonneg fun x => norm_nonneg _
    have h1 := hCle (fun x => u (t, x)) (fun x => g (t, x)) hW
    rw [← eLpNorm_congr_ae htr, ← e1, ← e2, ← e3, ← ENNReal.ofReal_add hA0 hB0] at h1
    have h2 : ENNReal.ofReal (L t) ≤ C * ENNReal.ofReal (A t + B t) := h1
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top) h2
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hA0 hB0)] at h3
  have i1 : ∫ z, |uLat z| ∂domLateralMeasure Ω μ T = ∫ t in Ioo (0 : ℝ) T, L t := by
    rw [hLat, integral_prod _ il]
  have i2 : ∫ z, |u z| ∂domCylinderMeasure Ω μ T = ∫ t in Ioo (0 : ℝ) T, A t := by
    rw [hQ, integral_prod _ iu]
  have i3 : ∫ z, ‖g z‖ ∂domCylinderMeasure Ω μ T = ∫ t in Ioo (0 : ℝ) T, B t := by
    rw [hQ, integral_prod _ ig]
  rw [i1, i2, i3, ← integral_add hAi hBi, ← integral_const_mul]
  exact integral_mono_ae hLi ((hAi.add hBi).const_mul _) hpt

/-- **Convergence of the lateral traces.** For two `HasDomBV` functions, the `L¹` distance of the
lateral traces is bounded by `K` times the `L¹` distances of the functions and of the gradients.
Mirrors `HasBoxBV.lateral_L1_sub_le`. -/
theorem lateral_L1_sub_le (hC : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (u v : ℝ × E → ℝ) (g k : ℝ × E → E →L[ℝ] ℝ)
      (τ σ : SignedMeasure (ℝ × E)) (u0 uEnd v0 vEnd : E → ℝ) (uLat vLat : ℝ × E → ℝ),
      HasDomBV Ω μ T u g τ u0 uEnd uLat → HasDomBV Ω μ T v k σ v0 vEnd vLat →
      ∫ z, |uLat z - vLat z| ∂domLateralMeasure Ω μ T ≤
        K * ((∫ z, |u z - v z| ∂domCylinderMeasure Ω μ T) +
          ∫ z, ‖g z - k z‖ ∂domCylinderMeasure Ω μ T) := by
  obtain ⟨K, hK, hKle⟩ := lateral_L1_le (μ := μ) hC hconv hbdd hne
  exact ⟨K, hK, fun T u v g k τ σ u0 uEnd v0 vEnd uLat vLat h₁ h₂ =>
    hKle T _ _ _ _ _ _ (h₁.sub hC hbdd h₂)⟩

end HasDomBV

end

end AnalysisBase.BoundedVariation
