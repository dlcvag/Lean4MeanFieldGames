/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalTraces
import Papers.GomesUcer2026.CrossShift
import AnalysisBase.BoundedVariation.CylinderBVMaxLower

/-!
# The maximum of two subsolutions

Gomes and Üçer, Lemma `max-of-subsolutions`, first statement (`main.tex` 3204-3255): if
`u₁, u₂ ∈ 𝒮(m)` then `max(u₁, u₂) ∈ 𝒮(m)`.

The paper applies the corollary `cor:bv-chain` (a Vol'pert chain rule) to obtain, for the maximum,
`ũ_t^s = h (u₁)_t^s + (1-h)(u₂)_t^s` and `(ũ_t^ac, Dũ) ∈ {((u₁)_t^ac, Du₁), ((u₂)_t^ac, Du₂)}`
almost everywhere. The proof below uses instead the library's
`HasAnisotropicBV.max_ge` (`CylinderBVMaxLower`), which gives the time measure `τ̃` of the maximum
with `τ̃ ≥ b dz`, `b = a₁` on `{u₂ < u₁}` and `a₂` elsewhere (`a_i` the density of the
absolutely continuous part of `τ_i`), and the gradient `Dũ = Du₁` on `{u₂ < u₁}`, `Du₂` elsewhere.
From these the bounds `FourBounds`, `FifthBound`, `τ̃^s ≥ 0` and the Hamilton-Jacobi inequality
follow by the comparisons of Jordan parts of `CylinderBVMaxOrder`.

* `max_mem_subsolutionClass`: the statement. It has the hypothesis `m ≥ 0` almost everywhere,
  which the paper states in the standing assumptions (`m ∈ L^β(Q; ℝ⁺₀)`) but which the definition of
  `SubsolutionClassCyl` does not carry: it is needed for the shifted bound of `FourBounds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Max

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- **`max-of-subsolutions`, first statement.** The maximum of two elements of `𝒮(m)` is in
`𝒮(m)`, for `m ≥ 0`. -/
theorem max_mem_subsolutionClass {m : Q d → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {u₁ u₂ : Q d → ℝ}
    (h₁ : u₁ ∈ SubsolutionClassCyl D m) (h₂ : u₂ ∈ SubsolutionClassCyl D m) :
    (fun z => max (u₁ z) (u₂ z)) ∈ SubsolutionClassCyl D m := by
  classical
  obtain ⟨gr₁, τ₁, a₁, bT₁, hBV₁, htr₁, hF4₁, hF5₁, hsing₁, hj₁, hterm₁⟩ := h₁
  obtain ⟨gr₂, τ₂, a₂, bT₂, hBV₂, htr₂, hF4₂, hF5₂, hsing₂, hj₂, hterm₂⟩ := h₂
  set μ := cylinderMeasure d T with hμ
  have hu₁ : Integrable u₁ μ := hBV₁.2.1
  have hu₂ : Integrable u₂ μ := hBV₂.2.1
  obtain ⟨τm, hBV, hle⟩ := HasAnisotropicBV.max_ge hBV₁ hBV₂ hsing₁ hsing₂
  set r₁ := τ₁.rnDeriv μ with hr₁_def
  set r₂ := τ₂.rnDeriv μ with hr₂_def
  have hr₁ : Integrable r₁ μ := SignedMeasure.integrable_rnDeriv τ₁ μ
  have hr₂ : Integrable r₂ μ := SignedMeasure.integrable_rnDeriv τ₂ μ
  set bd := maxDensity u₁ u₂ r₁ r₂ with hbd_def
  have hbd : Integrable bd μ := integrable_maxDensity hu₁ hu₂ hr₁ hr₂
  obtain ⟨hsingm, hrn⟩ := singularPart_nonneg_and_le_rnDeriv τm hbd hle
  set grm := maxGrad u₁ u₂ gr₁ gr₂ with hgrm
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) :=
    ENNReal.one_le_ofReal.mpr (bp_gt_one D.hβ).le
  refine ⟨grm, τm, fun x => max (a₁ x) (a₂ x), fun x => max (bT₁ x) (bT₂ x), hBV,
    HasTimeTraces.sup htr₁ htr₂, ?_, ?_, hsingm, ?_, ?_⟩
  · -- the four bounds
    obtain ⟨hm₁, hg₁, ⟨n₁, hn₁0, hn₁mem, hn₁eq⟩, C₁, hC₁0, hC₁⟩ := hF4₁
    obtain ⟨-, hg₂, ⟨n₂, hn₂0, hn₂mem, hn₂eq⟩, C₂, hC₂0, hC₂⟩ := hF4₂
    have hgm : AEStronglyMeasurable grm μ :=
      aestronglyMeasurable_maxGrad hu₁.aemeasurable hu₂.aemeasurable hg₁.aestronglyMeasurable
        hg₂.aestronglyMeasurable
    refine ⟨hm₁, ?_, ?_, C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
    · refine MemLp.mono (hg₁.norm.add hg₂.norm) hgm (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply, norm_norm]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rcases maxGrad_eq_or (u₁ := u₁) (u₂ := u₂) gr₁ gr₂ z with h | h
      · rw [hgrm, h]; exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [hgrm, h]; exact le_add_of_nonneg_left (norm_nonneg _)
    · -- the negative part of the time measure
      have in₁ : Integrable n₁ μ := hn₁mem.integrable hq1
      have in₂ : Integrable n₂ μ := hn₂mem.integrable hq1
      have hle₁ := withDensityᵥ_neg_le_of_negPart_eq τ₁ in₁ hn₁0 hn₁eq
      have hle₂ := withDensityᵥ_neg_le_of_negPart_eq τ₂ in₂ hn₂0 hn₂eq
      have hrn₁ := (singularPart_nonneg_and_le_rnDeriv τ₁ in₁.neg hle₁).2
      have hrn₂ := (singularPart_nonneg_and_le_rnDeriv τ₂ in₂.neg hle₂).2
      have hnn : (fun z => -(n₁ z + n₂ z)) ≤ᵐ[μ] bd := by
        filter_upwards [hrn₁, hrn₂, hn₁0, hn₂0] with z h1 h2 h3 h4
        rw [hbd_def]
        unfold maxDensity
        split_ifs
        · simp only [Pi.neg_apply] at h1
          linarith
        · simp only [Pi.neg_apply] at h2
          linarith
      have hsum : Integrable (fun z => n₁ z + n₂ z) μ := in₁.add in₂
      have hi : Integrable (fun z => -(n₁ z + n₂ z)) μ := hsum.neg
      have hmono := withDensityᵥ_mono (μ := μ) hi hbd hnn
      have hdom : -τm ≤ μ.withDensityᵥ (fun z => n₁ z + n₂ z) := by
        intro A hA
        have h1 := hmono A hA
        have h2 := hle A hA
        rw [withDensityᵥ_apply hi hA, integral_neg] at h1
        rw [withDensityᵥ_apply hsum hA, neg_apply]
        linarith
      obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1 (-τm)
        (fun z => n₁ z + n₂ z) (hn₁mem.add hn₂mem)
        (by filter_upwards [hn₁0, hn₂0] with z a b; exact add_nonneg a b) hdom
      refine ⟨h, hh.mono fun z hz => hz.1, hmem, ?_⟩
      rw [← JordanDecomposition.neg_posPart, ← SignedMeasure.toJordanDecomposition_neg]
      exact hpos
    · -- the shifted bound
      intro s hs y
      have hs0 : 0 ≤ s := hs.1
      obtain ⟨i₁, b₁⟩ := hC₁ s hs y
      obtain ⟨i₂, b₂⟩ := hC₂ s hs y
      have hα0 : 0 < α := by linarith [D.hα]
      set μs := cylinderMeasure d (T - s) with hμs
      have hμle : μs ≤ μ := by
        rw [hμs, hμ, cylinderMeasure_eq_restrict, cylinderMeasure_eq_restrict]
        exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl)
          le_rfl
      have hmae : ∀ᵐ z ∂μs, 0 ≤ m z :=
        (Measure.absolutelyContinuous_of_le hμle).ae_le hm0
      have hgms := aestronglyMeasurable_shifted hs0 y hgm
      have hmm : AEStronglyMeasurable m μs := hm₁.aestronglyMeasurable.mono_measure hμle
      have hmeas : AEStronglyMeasurable
          (fun z : Q d => m z * ‖grm (z.1 + s, z.2 + y)‖ ^ α) μs :=
        hmm.mul (hgms.norm.aemeasurable.pow_const α).aestronglyMeasurable
      have hpt : ∀ z : Q d, ‖grm (z.1 + s, z.2 + y)‖ ^ α ≤
          ‖gr₁ (z.1 + s, z.2 + y)‖ ^ α + ‖gr₂ (z.1 + s, z.2 + y)‖ ^ α := fun z => by
        rcases maxGrad_eq_or (u₁ := u₁) (u₂ := u₂) gr₁ gr₂ (z.1 + s, z.2 + y) with h | h
        · rw [hgrm, h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [hgrm, h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      have hbound : ∀ᵐ z ∂μs, ‖m z * ‖grm (z.1 + s, z.2 + y)‖ ^ α‖ ≤
          m z * ‖gr₁ (z.1 + s, z.2 + y)‖ ^ α + m z * ‖gr₂ (z.1 + s, z.2 + y)‖ ^ α := by
        filter_upwards [hmae] with z hz
        rw [norm_mul, Real.norm_of_nonneg hz, Real.norm_of_nonneg (Real.rpow_nonneg
          (norm_nonneg _) _), ← mul_add]
        exact mul_le_mul_of_nonneg_left (hpt z) hz
      have hint : Integrable (fun z : Q d => m z * ‖grm (z.1 + s, z.2 + y)‖ ^ α) μs :=
        (i₁.add i₂).mono' hmeas hbound
      refine ⟨hint, ?_⟩
      calc ∫ z, m z * ‖grm (z.1 + s, z.2 + y)‖ ^ α ∂μs
          ≤ ∫ z, (m z * ‖gr₁ (z.1 + s, z.2 + y)‖ ^ α + m z * ‖gr₂ (z.1 + s, z.2 + y)‖ ^ α) ∂μs :=
            integral_mono_ae hint (i₁.add i₂) (by
              filter_upwards [hmae] with z hz
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (hpt z) hz)
        _ = (∫ z, m z * ‖gr₁ (z.1 + s, z.2 + y)‖ ^ α ∂μs) +
              ∫ z, m z * ‖gr₂ (z.1 + s, z.2 + y)‖ ^ α ∂μs := integral_add i₁ i₂
        _ ≤ C₁ + C₂ := add_le_add b₁ b₂
  · -- the fifth bound
    obtain ⟨hH₁, h₁', hh₁0, hh₁mem, hh₁eq⟩ := hF5₁
    obtain ⟨hH₂, h₂', hh₂0, hh₂mem, hh₂eq⟩ := hF5₂
    have hHm : (fun z => D.H z (grm z) 0) = maxDensity u₁ u₂ (fun z => D.H z (gr₁ z) 0)
        (fun z => D.H z (gr₂ z) 0) := by
      funext z
      unfold maxDensity
      rw [hgrm]
      unfold maxGrad
      split_ifs <;> rfl
    have hHmi : Integrable (fun z => D.H z (grm z) 0) μ := by
      rw [hHm]; exact integrable_maxDensity hu₁ hu₂ hH₁ hH₂
    refine ⟨hHmi, ?_⟩
    have ih₁ : Integrable h₁' μ := hh₁mem.integrable hq1
    have ih₂ : Integrable h₂' μ := hh₂mem.integrable hq1
    have hrnfifth : ∀ {τ : SignedMeasure (Q d)} {gr : Q d → E d} {h' : Q d → ℝ}
        (hH : Integrable (fun z => D.H z (gr z) 0) μ) (ih : Integrable h' μ)
        (hh0 : ∀ᵐ z ∂μ, 0 ≤ h' z)
        (hheq : (-τ + μ.withDensityᵥ (fun z => D.H z (gr z) 0)).toJordanDecomposition.posPart =
          μ.withDensity (fun z => ENNReal.ofReal (h' z))),
        (fun z => D.H z (gr z) 0 - h' z) ≤ᵐ[μ] τ.rnDeriv μ := by
      intro τ gr h' hH ih hh0 hheq
      have hl := le_withDensityᵥ_of_posPart_eq (-τ + μ.withDensityᵥ (fun z => D.H z (gr z) 0))
        ih hh0 hheq
      have hsub : Integrable (fun z => D.H z (gr z) 0 - h' z) μ := hH.sub ih
      have hle' : μ.withDensityᵥ (fun z => D.H z (gr z) 0 - h' z) ≤ τ := by
        intro A hA
        have := hl A hA
        rw [add_apply, neg_apply, withDensityᵥ_apply hH hA, withDensityᵥ_apply ih hA] at this
        rw [withDensityᵥ_apply hsub hA, integral_sub hH.integrableOn ih.integrableOn]
        linarith
      exact (singularPart_nonneg_and_le_rnDeriv τ hsub hle').2
    have hrn₁ := hrnfifth hH₁ ih₁ hh₁0 hh₁eq
    have hrn₂ := hrnfifth hH₂ ih₂ hh₂0 hh₂eq
    have hae : (fun z => D.H z (grm z) 0 - (h₁' z + h₂' z)) ≤ᵐ[μ] bd := by
      filter_upwards [hrn₁, hrn₂, hh₁0, hh₂0] with z h1 h2 h3 h4
      rw [hbd_def]
      unfold maxDensity
      rw [hgrm]
      unfold maxGrad
      split_ifs
      · linarith
      · linarith
    have hsum2 : Integrable (fun z => h₁' z + h₂' z) μ := ih₁.add ih₂
    have hsub2 : Integrable (fun z => D.H z (grm z) 0 - (h₁' z + h₂' z)) μ :=
      hHmi.sub hsum2
    have hmono := withDensityᵥ_mono (μ := μ) hsub2 hbd hae
    have hdom : -τm + μ.withDensityᵥ (fun z => D.H z (grm z) 0) ≤
        μ.withDensityᵥ (fun z => h₁' z + h₂' z) := by
      intro A hA
      have h1 := hmono A hA
      have h2 := hle A hA
      rw [withDensityᵥ_apply hsub2 hA,
        integral_sub hHmi.integrableOn hsum2.integrableOn] at h1
      rw [add_apply, neg_apply, withDensityᵥ_apply hHmi hA, withDensityᵥ_apply hsum2 hA]
      linarith
    obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1
      (-τm + μ.withDensityᵥ (fun z => D.H z (grm z) 0)) (fun z => h₁' z + h₂' z)
      (hh₁mem.add hh₂mem)
      (by filter_upwards [hh₁0, hh₂0] with z a b; exact add_nonneg a b) hdom
    exact ⟨h, hh.mono fun z hz => hz.1, hmem, hpos⟩
  · -- the Hamilton-Jacobi inequality
    filter_upwards [hrn, hj₁, hj₂] with z hz h1 h2
    by_cases hc : u₂ z < u₁ z
    · have e1 : bd z = r₁ z := by simp [hbd_def, maxDensity, hc]
      have e2 : grm z = gr₁ z := by simp [hgrm, maxGrad, hc]
      rw [e2]; rw [e1] at hz; linarith
    · have e1 : bd z = r₂ z := by simp [hbd_def, maxDensity, hc]
      have e2 : grm z = gr₂ z := by simp [hgrm, maxGrad, hc]
      rw [e2]; rw [e1] at hz; linarith
  · filter_upwards [hterm₁, hterm₂] with x h1 h2
    exact max_le h1 h2

end Max

end

end Papers.GomesUcer2026
