/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStraussGagliardo
import AnalysisBase.BoundedVariation.DeformationStraussStrain
import AnalysisBase.BoundedVariation.DeformationStraussMollify

/-!
# Strauss's inequality for compactly supported fields of bounded deformation

For `N = n + 1`, every field `u : ℝ^N → ℝ^N` of bounded deformation with bounded support satisfies
`‖u‖_{L^{N/(N-1)}} ≤ C |ε(u)|(ℝ^N)`, with `L^∞` when `N = 1`.

The proof mollifies `u` with kernels whose radii shrink to zero. Each mollification is `C^∞` with
compact support, so the `C¹` inequality of `DeformationStraussGagliardo` applies; the strains
`⟪D w v, v⟫` are bounded by the total deformation (`lintegral_strain_le`), which does not grow
under mollification (`deformationVariation_mollify_le`). The limit is taken by lower
semicontinuity of the `L^p` norm along almost everywhere convergence.

* `StraussWhole.bd_strauss_of_smooth`: a bound for smooth compactly supported fields extends to
  all compactly supported fields of bounded deformation.
* `StraussWhole.bd_strauss_whole`: the main result.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation.StraussWhole

open StraussBasis StraussGagliardo

variable {d : ℕ}

/-- A bound `‖w‖_p ≤ C |ε(w)|(ℝ^d)` for `C^∞` fields with compact support passes to every field
of bounded deformation with bounded support. -/
theorem bd_strauss_of_smooth {p C : ℝ≥0∞}
    (h : ∀ w : E d → E d, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm w p volume ≤ C * deformationVariation univ w)
    {u : E d → E d} (hu : MemBD univ u) (hb : Bornology.IsBounded (Function.support u)) :
    eLpNorm u p volume ≤ C * deformationVariation univ u := by
  have hint : Integrable u volume := by simpa [Measure.restrict_univ] using hu.1
  have hcu : HasCompactSupport u := hb.isCompact_closure
  let φ : ℕ → ContDiffBump (0 : E d) := fun k =>
    ⟨((k : ℝ) + 1)⁻¹ / 2, ((k : ℝ) + 1)⁻¹, by positivity, by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith⟩
  let w : ℕ → E d → E d := fun k =>
    ((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hsm : ∀ k, ContDiff ℝ ∞ (w k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := (⊤ : ℕ∞))) hint.locallyIntegrable
  have hcs : ∀ k, HasCompactSupport (w k) := fun k =>
    (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcu
  have hbound : ∀ k, eLpNorm (w k) p volume ≤ C * deformationVariation univ u := fun k =>
    (h _ (hsm k) (hcs k)).trans
      (mul_le_mul' le_rfl (deformationVariation_mollify_le hint (φ k)))
  have hφ_rOut : Tendsto (fun k : ℕ => (φ k).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_ratio : ∀ᶠ k : ℕ in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
    Eventually.of_forall fun k => by
      change ((k : ℝ) + 1)⁻¹ ≤ 2 * (((k : ℝ) + 1)⁻¹ / 2)
      ring_nf
      exact le_rfl
  have hae : ∀ᵐ x ∂(volume : Measure (E d)), Tendsto (fun k => w k x) atTop (𝓝 (u x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_rOut hφ_ratio
      hint.locallyIntegrable
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
    (fun k => (hsm k).continuous.aestronglyMeasurable) hint.aestronglyMeasurable hae

/-- **Strauss's inequality for compactly supported fields of bounded deformation.** In dimension
`n + 1`, `‖u‖_{L^{(n+1)/n}} ≤ C |ε(u)|(ℝ^{n+1})`, with `(n+1)/n = ∞` for `n = 0`. -/
theorem bd_strauss_whole (n : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E (n + 1) → E (n + 1), MemBD univ u →
      Bornology.IsBounded (Function.support u) →
      eLpNorm u ((n + 1 : ℝ≥0∞) / n) volume ≤ C * deformationVariation univ u := by
  rcases n with _ | m
  · let e : E 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    refine ⟨‖e‖ₑ ^ 2, ENNReal.pow_lt_top enorm_lt_top, fun u hu hb => ?_⟩
    have hp : (((0 : ℕ) : ℝ≥0∞) + 1) / ((0 : ℕ) : ℝ≥0∞) = ⊤ := by simp
    rw [hp]
    refine bd_strauss_of_smooth (fun w hw hc => ?_) hu hb
    exact (strauss_c1_one w (hw.of_le (by exact_mod_cast le_top)) hc).trans
      (lintegral_strain_le hw hc e)
  · have hN : 2 ≤ m + 1 + 1 := by omega
    obtain ⟨C, hC, hCb⟩ := strauss_c1 (m + 1 + 1) hN
    have hc : (∑ k : Fin (2 * (m + 1 + 1) - 1), ‖straussVec (m + 1 + 1) k‖ₑ ^ 2) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun k _ => ENNReal.pow_lt_top enorm_lt_top
    refine ⟨C * ∑ k : Fin (2 * (m + 1 + 1) - 1), ‖straussVec (m + 1 + 1) k‖ₑ ^ 2,
        ENNReal.mul_lt_top hC hc, fun u hu hb => ?_⟩
    have hp : (((m + 1 + 1 : ℕ) : ℝ≥0∞)) / (((m + 1 + 1 : ℕ) : ℝ≥0∞) - 1) =
        (((m + 1 : ℕ) : ℝ≥0∞) + 1) / ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_succ (m + 1), ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    rw [← hp]
    refine bd_strauss_of_smooth (fun w hw hcw => ?_) hu hb
    calc eLpNorm w _ volume
        ≤ C * ∑ k : Fin (2 * (m + 1 + 1) - 1), ∫⁻ x, ‖⟪fderiv ℝ w x (straussVec (m + 1 + 1) k),
            straussVec (m + 1 + 1) k⟫‖ₑ :=
          hCb w (hw.of_le (by exact_mod_cast le_top)) hcw
      _ ≤ C * ∑ k : Fin (2 * (m + 1 + 1) - 1), ‖straussVec (m + 1 + 1) k‖ₑ ^ 2 *
          deformationVariation univ w :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => lintegral_strain_le hw hcw _)
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end AnalysisBase.BoundedVariation.StraussWhole
