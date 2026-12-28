/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyCore
import AnalysisBase.Sobolev.LipschitzMollify

/-!
# Global `C¹` approximation with the time derivative (packet P15, `lem81`, 2246-2248)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

Simon's compactness theorem of the library (`simon_Lp_compact_approx`) asks for functions that are
`C¹` on `ℝ × ℝᴺ`; the recovery sequence of the paper is `C¹` on the closed cylinder only.
`exists_global_c1_approx_all`: an element `v` of `C¹(Q̄_T)` is approximated by a `C¹` function on
`ℝ × ℝᴺ` uniformly on `Q̄_T`, with the spatial gradient in `L^r(Q_T)` and the time derivative in
`L¹(Q_T)` (McShane extension of the Lipschitz function `v`, then mollification: the derivatives of
the mollifications are bounded and converge almost everywhere, by `exists_lipschitz_mollifiers`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped NNReal

namespace GomesRicciardiChallenge

section ApproxAll

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- **Global `C¹` approximation** (see the file header): uniformly on `Q̄_T`, the spatial gradient
in `L^r(Q_T)`, the time derivative in `L¹(Q_T)`. -/
theorem exists_global_c1_approx_all (hT : 0 < T) (hab : ∀ i, a i < b i) (v : C1Cyl a b T)
    {r : ℝ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : SpaceTime N → ℝ, ContDiff ℝ 1 ζ ∧
      (∀ z ∈ closedCylinder a b T, |ζ z - v.val z| ≤ ε) ∧
      (∀ i : Fin N, Integrable (fun z => |fderiv ℝ ζ z (0, Pi.single i 1) - v.grad z i| ^ r)
        (cylMeasure a b T) ∧ ∫ z, |fderiv ℝ ζ z (0, Pi.single i 1) - v.grad z i| ^ r
          ∂(cylMeasure a b T) ≤ ε) ∧
      (Integrable (fun z => |fderiv ℝ ζ z (1, 0) - v.dt z|) (cylMeasure a b T) ∧
        ∫ z, |fderiv ℝ ζ z (1, 0) - v.dt z| ∂(cylMeasure a b T) ≤ ε) := by
  classical
  obtain ⟨K, hK⟩ := v.lipschitzOn hT hab
  obtain ⟨g, hg, hgeq⟩ := hK.extend_real
  set δ : ℕ → ℝ := fun k => ε / (((K : ℝ) + 1) * ((k : ℝ) + 1)) with hδ
  have hδpos : ∀ k, 0 < δ k := fun k => by simp only [hδ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => ε / ((K : ℝ) + 1) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / ((K : ℝ) + 1))
    refine this.congr fun k => ?_
    simp only [hδ]; field_simp
  have : (volume : Measure (SpaceTime N)).IsAddHaarMeasure := by
    change (volume.prod volume : Measure (ℝ × Point N)).IsAddHaarMeasure
    infer_instance
  obtain ⟨G, hGd, hGu, hGb, hGl⟩ :=
    AnalysisBase.Sobolev.exists_lipschitz_mollifiers (volume : Measure (SpaceTime N)) hg δ hδpos
      hδ0
  set μ := cylMeasure a b T with hμ
  -- the derivative in a direction `e` of norm `≤ 1` converges in `L^s`
  have hdir : ∀ e : SpaceTime N, ‖e‖ ≤ 1 → ∀ s : ℝ, 0 < s →
      (∀ k, Integrable (fun z => |fderiv ℝ (G k) z e - v.der z e| ^ s) μ) ∧
      Tendsto (fun k => ∫ z, |fderiv ℝ (G k) z e - v.der z e| ^ s ∂μ) atTop (𝓝 0) := by
    intro e hen s hs0
    have hgrad : ∀ z ∈ cylinder a b T, fderiv ℝ g z e = v.der z e := by
      intro z hz
      have hz' : z ∈ interior (closedCylinder a b T) := by
        rw [interior_closedCylinder]; exact hz
      have heq : g =ᶠ[𝓝 z] v.val := by
        filter_upwards [mem_interior_iff_mem_nhds.1 hz'] with y hy using (hgeq hy).symm
      rw [heq.fderiv_eq, v.fderiv_val hz]
    have hae : ∀ᵐ z ∂μ, Tendsto (fun k => |fderiv ℝ (G k) z e - v.der z e| ^ s) atTop (𝓝 0) := by
      filter_upwards [(Measure.absolutelyContinuous_of_le (Measure.restrict_le_self)).ae_le
        (hGl e), ae_restrict_mem (measurableSet_cylinder a b T)] with z h1 hz
      rw [← hgrad z hz]
      have h2 := ((tendsto_sub_nhds_zero_iff.2 h1).abs).rpow_const (Or.inr hs0.le)
      simpa [Real.zero_rpow hs0.ne'] using h2
    have hmeas : ∀ k, AEStronglyMeasurable (fun z => |fderiv ℝ (G k) z e - v.der z e| ^ s) μ := by
      intro k
      have h1 : Measurable (fun z => fderiv ℝ (G k) z e) :=
        ((hGd k).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.measurable
      have h2 : AEStronglyMeasurable (fun z => v.der z e) μ :=
        v.aestronglyMeasurable_der_apply e
      exact ((h1.aemeasurable.sub h2.aemeasurable).norm.pow_const s).aestronglyMeasurable.congr
        (Eventually.of_forall fun z => by simp [Real.norm_eq_abs])
    have hbound : ∀ k, ∀ᵐ z ∂μ, ‖|fderiv ℝ (G k) z e - v.der z e| ^ s‖ ≤ (2 * (K : ℝ)) ^ s := by
      intro k
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hs0.le
      have h1 := hGb k z e
      have h2 := abs_fderiv_le hg z e
      rw [← hgrad z hz]
      have h3 : (K : ℝ) * ‖e‖ ≤ K := by
        calc (K : ℝ) * ‖e‖ ≤ K * 1 := mul_le_mul_of_nonneg_left hen K.coe_nonneg
          _ = K := mul_one _
      calc |fderiv ℝ (G k) z e - fderiv ℝ g z e|
          ≤ |fderiv ℝ (G k) z e| + |fderiv ℝ g z e| := abs_sub _ _
        _ ≤ 2 * K := by linarith
    refine ⟨fun k => Integrable.mono' (integrable_const ((2 * (K : ℝ)) ^ s)) (hmeas k)
      (hbound k), ?_⟩
    have := tendsto_integral_of_dominated_convergence (fun _ => (2 * (K : ℝ)) ^ s) hmeas
      (integrable_const _) hbound hae
    simpa using this
  have hspace : ∀ i : Fin N, (∀ k, Integrable (fun z => |fderiv ℝ (G k) z (0, Pi.single i 1) -
      v.grad z i| ^ r) μ) ∧ Tendsto (fun k => ∫ z, |fderiv ℝ (G k) z (0, Pi.single i 1) -
      v.grad z i| ^ r ∂μ) atTop (𝓝 0) := by
    intro i
    have hen : ‖((0 : ℝ), (Pi.single i 1 : Point N))‖ ≤ 1 := by
      simp only [Prod.norm_def, norm_zero]
      exact max_le zero_le_one (by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
        by_cases h : k = i <;> simp [h])
    exact hdir _ hen r (by linarith)
  have htime : (∀ k, Integrable (fun z => |fderiv ℝ (G k) z (1, 0) - v.dt z| ^ (1 : ℝ)) μ) ∧
      Tendsto (fun k => ∫ z, |fderiv ℝ (G k) z (1, 0) - v.dt z| ^ (1 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hen : ‖((1 : ℝ), (0 : Point N))‖ ≤ 1 := by simp [Prod.norm_def]
    exact hdir _ hen 1 one_pos
  have hall : ∀ᶠ k in atTop, (∀ i : Fin N, (∫ z, |fderiv ℝ (G k) z (0, Pi.single i 1) -
      v.grad z i| ^ r ∂μ) < ε) ∧ (∫ z, |fderiv ℝ (G k) z (1, 0) - v.dt z| ^ (1 : ℝ) ∂μ) < ε :=
    (Filter.eventually_all.2 fun i => (hspace i).2.eventually (gt_mem_nhds hε)).and
      (htime.2.eventually (gt_mem_nhds hε))
  obtain ⟨k, hk, hkt⟩ := hall.exists
  refine ⟨G k, hGd k, fun z hz => ?_, fun i => ⟨(hspace i).1 k, (hk i).le⟩, ?_⟩
  · have h1 := hGu k z
    rw [← (hgeq hz)] at h1
    have h2 : (K : ℝ) * δ k ≤ ε := by
      simp only [hδ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h3 : 0 ≤ ε * (((K : ℝ) + 1) * ((k : ℝ) + 1) - K) :=
        mul_nonneg hε.le (by nlinarith [K.coe_nonneg, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      nlinarith [h3]
    exact h1.trans h2
  · simp only [Real.rpow_one] at htime hkt
    exact ⟨htime.1 k, hkt.le⟩

end ApproxAll

end GomesRicciardiChallenge
end
