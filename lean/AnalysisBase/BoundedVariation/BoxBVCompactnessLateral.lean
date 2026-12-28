/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactness
import AnalysisBase.BoundedVariation.BoxBVPullbackCutoff
import AnalysisBase.BoundedVariation.BoxBVPullbackMeasure
import AnalysisBase.BoundedVariation.BoxBVTestExt
import AnalysisBase.BoundedVariation.BoxBVPeriodicExt

/-!
# Compactness on the box: the limit measure does not charge the lateral boundary

The weak-star limit `σ` of the time measures of a `HasBoxBV` sequence lives on the *closed*
cylinder (`exists_subseq_boxMeasure_limit`), and the identification `boxBV_time_limit` only says
`∫ φ dσ = -∫∫ v ∂ₜφ` for `C¹` tests vanishing at the two time faces. This file proves that `σ` does
not charge the lateral boundary `(0,T) × ∂Ω`.

The argument is the Lebesgue argument of `GR-BV-3`: test with `ψ (1 - χₖ)`, `ψ` smooth with compact
support in `(0,T) × ℝᴺ`, `χₖ` the cutoffs of `exists_cutoff`, which are `1` on a sub-box and `0`
near `∂Ω`. The time derivative of the test is `∂ₜψ (1 - χₖ)`, which stays bounded while it tends to
`0` on the open cylinder, so the identification gives `∫ ψ 1_{y ∉ Ω} dσ = 0`, for every such `ψ`.
A finite signed measure carried by the open set `(0,T) × ℝᴺ` that annihilates every smooth test
with compact support there is zero (`boxBV_signed_eq_of_smooth_tests`).

* `boxBV_time_limit_lateral`: `σ.variation ((0,T) × (ℝᴺ ∖ Ω)) = 0`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- **The limit measure does not charge the lateral boundary.** If `σ` is a finite signed measure
carried by the closed cylinder and `∫ φ dσ = -∫∫ v ∂ₜφ` for every `C¹` test `φ` vanishing at both
time faces, then `σ` does not charge `(0,T) × (ℝᴺ ∖ Ω)`, hence (being carried by the closed
cylinder) not the lateral boundary `(0,T) × ∂Ω`. -/
theorem boxBV_time_limit_lateral {σ : SignedMeasure (ℝ × (Fin N → ℝ))}
    (hσ : σ.variation (closedBoxCylinder a b T)ᶜ = 0) {v : ℝ × (Fin N → ℝ) → ℝ}
    (hv : Integrable v (boxCylinderMeasure a b T))
    (hid : ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) →
      (∀ x, φ (T, x) = 0) →
      ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T) :
    σ.variation (Ioo 0 T ×ˢ (boxOpen a b)ᶜ) = 0 := by
  classical
  set E : Set (ℝ × (Fin N → ℝ)) := Ioo 0 T ×ˢ (boxOpen a b)ᶜ with hEdef
  have hE : MeasurableSet E := measurableSet_Ioo.prod (measurableSet_boxOpen a b).compl
  have hvar : σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hσ0 : (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart)
      (closedBoxCylinder a b T)ᶜ = 0 := by rw [← hvar]; exact hσ
  rw [Measure.add_apply, add_eq_zero] at hσ0
  -- the cutoffs
  have hex : ∀ k : ℕ, ∃ χ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, (∀ i, a i + 1 / ((k : ℝ) + 1) ≤ y i ∧ y i ≤ b i - 1 / ((k : ℝ) + 1)) → χ y = 1) ∧
      ∃ K : Set (Fin N → ℝ), IsCompact K ∧ K ⊆ boxOpen a b ∧ ∀ y, y ∉ K → χ y = 0 :=
    fun k => exists_cutoff (a := a) (b := b) _ (by positivity)
  choose χ hχd hχr hχ1 hχK using hex
  have hχc : ∀ k, Continuous (χ k) := fun k => (hχd k).continuous
  have hχd1 : ∀ k, ContDiff ℝ 1 (χ k) := fun k =>
    (hχd k).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hlim : ∀ y ∈ boxOpen a b, Tendsto (fun k => χ k y) atTop (𝓝 1) := by
    intro y hy
    have hev : ∀ᶠ k : ℕ in atTop, ∀ i, a i + 1 / ((k : ℝ) + 1) ≤ y i ∧
        y i ≤ b i - 1 / ((k : ℝ) + 1) := by
      rw [Filter.eventually_all]
      intro i
      have hy' := (mem_boxOpen a b).1 hy i
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have e1 := h0.eventually (gt_mem_nhds (sub_pos.2 hy'.1))
      have e2 := h0.eventually (gt_mem_nhds (sub_pos.2 hy'.2))
      filter_upwards [e1, e2] with k hk1 hk2
      exact ⟨by linarith, by linarith⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    exact (hχ1 k y hk).symm
  have hχ0 : ∀ k y, y ∉ boxOpen a b → χ k y = 0 := fun k y hy => by
    obtain ⟨K, -, hKΩ, hKv⟩ := hχK k
    exact hKv y fun hyK => hy (hKΩ hyK)
  -- the key identity for one test
  have key : ∀ ψ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (univ : Set (Fin N → ℝ)) →
      (∫ z in E, ψ z ∂σ.toJordanDecomposition.posPart) -
        ∫ z in E, ψ z ∂σ.toJordanDecomposition.negPart = 0 := by
    intro ψ hψ hcs hts
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hψc : Continuous ψ := hψ1.continuous
    have hvanish : ∀ z : ℝ × (Fin N → ℝ), z.1 ∉ Ioo 0 T → ψ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hts h).1
    set f : ℕ → ℝ × (Fin N → ℝ) → ℝ := fun k z => ψ z * (1 - χ k z.2) with hf
    have hfd : ∀ k, ContDiff ℝ 1 (f k) := fun k =>
      hψ1.mul (contDiff_const.sub ((hχd1 k).comp contDiff_snd))
    have hft : ∀ k z, fderiv ℝ (f k) z (1, 0) = fderiv ℝ ψ z (1, 0) * (1 - χ k z.2) := fun k z => by
      have h1 := hasDerivAt_line_aux ((hfd k).differentiable one_ne_zero z) (1, 0)
      have h2 := (hasDerivAt_line_aux (hψ1.differentiable one_ne_zero z) (1, 0)).mul_const
        (1 - χ k z.2)
      have : (fun r : ℝ => f k (z + r • ((1 : ℝ), (0 : Fin N → ℝ)))) =
          fun r => ψ (z + r • ((1 : ℝ), (0 : Fin N → ℝ))) * (1 - χ k z.2) := by
        funext r; simp [hf]
      rw [this] at h1
      exact h1.unique h2
    have hf0 : ∀ k x, f k (0, x) = 0 := fun k x => by
      simp [hf, hvanish (0, x) (by simp)]
    have hfT : ∀ k x, f k (T, x) = 0 := fun k x => by
      simp [hf, hvanish (T, x) (by simp)]
    -- bounds for ψ and its time derivative
    obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hcs
    have hψt : Continuous fun z => fderiv ℝ ψ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcst : HasCompactSupport fun z => fderiv ℝ ψ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
      (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (ℝ × (Fin N → ℝ)) →L[ℝ] ℝ => L (1, 0))
        (by simp)
    obtain ⟨M', hM'⟩ := hψt.bounded_above_of_compact_support hcst
    have hbdf : ∀ k z, ‖f k z‖ ≤ M := fun k z => by
      have h1 := (hχr k z.2).1
      have h2 := (hχr k z.2).2
      calc ‖f k z‖ = ‖ψ z‖ * |1 - χ k z.2| := by
            simp only [hf, norm_mul]; rw [Real.norm_eq_abs (1 - χ k z.2)]
        _ ≤ M * 1 := by
            refine mul_le_mul (hM z) ?_ (abs_nonneg _) ((norm_nonneg _).trans (hM z))
            rw [abs_of_nonneg (by linarith)]; linarith
        _ = M := mul_one _
    -- the Jordan parts
    have hlimσ : ∀ ν : Measure (ℝ × (Fin N → ℝ)), [IsFiniteMeasure ν] →
        ν (closedBoxCylinder a b T)ᶜ = 0 →
        Tendsto (fun k => ∫ z, f k z ∂ν) atTop (𝓝 (∫ z in E, ψ z ∂ν)) := by
      intro ν _ hν
      rw [← integral_indicator hE]
      refine tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun k => (hfd k).continuous.aestronglyMeasurable) (integrable_const M)
        (fun k => Eventually.of_forall fun z => hbdf k z) ?_
      have hae : ∀ᵐ z ∂ν, z ∈ closedBoxCylinder a b T := by
        rw [ae_iff]; exact hν
      filter_upwards [hae] with z hz
      by_cases hy : z.2 ∈ boxOpen a b
      · have hzE : z ∉ E := fun h => h.2 hy
        rw [indicator_of_notMem hzE]
        have : Tendsto (fun k => 1 - χ k z.2) atTop (𝓝 0) := by
          simpa using (hlim z.2 hy).const_sub 1
        simpa [hf] using this.const_mul (ψ z)
      · have h0 : ∀ k, f k z = ψ z := fun k => by simp [hf, hχ0 k z.2 hy]
        simp only [h0]
        by_cases ht : z.1 ∈ Ioo 0 T
        · rw [indicator_of_mem (show z ∈ E from ⟨ht, hy⟩)]
          exact tendsto_const_nhds
        · rw [indicator_of_notMem (show z ∉ E from fun h => ht h.1), hvanish z ht]
          exact tendsto_const_nhds
    have hint : ∀ k, Integrable (f k) σ.variation := fun k =>
      Integrable.of_bound (hfd k).continuous.aestronglyMeasurable M
        (Eventually.of_forall fun z => hbdf k z)
    have hL : Tendsto (fun k => ∫ᵛ z, f k z ∂•σ) atTop
        (𝓝 ((∫ z in E, ψ z ∂σ.toJordanDecomposition.posPart) -
          ∫ z in E, ψ z ∂σ.toJordanDecomposition.negPart)) := by
      have := (hlimσ _ hσ0.1).sub (hlimσ _ hσ0.2)
      refine this.congr fun k => ?_
      rw [integral_signed_eq_jordan σ (hint k)]
    have hR : Tendsto (fun k => ∫ᵛ z, f k z ∂•σ) atTop (𝓝 0) := by
      have h1 : ∀ k, ∫ᵛ z, f k z ∂•σ =
          -∫ z, (v z * fderiv ℝ ψ z (1, 0)) * (1 - χ k z.2) ∂boxCylinderMeasure a b T :=
        fun k => by
          rw [hid (f k) (hfd k) (hf0 k) (hfT k)]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [hft k z]; ring
      simp_rw [h1]
      have hF : Integrable (fun z => v z * fderiv ℝ ψ z (1, 0)) (boxCylinderMeasure a b T) :=
        boxBV_integrable_mul_continuous a b T hv hψt
      have hd : Tendsto (fun k => ∫ z, (v z * fderiv ℝ ψ z (1, 0)) * (1 - χ k z.2)
          ∂boxCylinderMeasure a b T) atTop (𝓝 0) := by
        have := tendsto_integral_of_dominated_convergence (μ := boxCylinderMeasure a b T)
          (fun z => ‖v z * fderiv ℝ ψ z (1, 0)‖)
          (F := fun k z => (v z * fderiv ℝ ψ z (1, 0)) * (1 - χ k z.2))
          (f := fun _ => (0 : ℝ))
          (fun k => hF.1.mul ((contDiff_const.sub ((hχd1 k).comp contDiff_snd)).continuous
              |>.aestronglyMeasurable)) hF.norm
          (fun k => Eventually.of_forall fun z => by
            rw [norm_mul]
            calc ‖v z * fderiv ℝ ψ z (1, 0)‖ * ‖1 - χ k z.2‖ ≤ ‖v z * fderiv ℝ ψ z (1, 0)‖ * 1 := by
                  gcongr
                  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχr k z.2).2])]
                  linarith [(hχr k z.2).1]
              _ = _ := mul_one _)
          (by
            filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz
            have : Tendsto (fun k => 1 - χ k z.2) atTop (𝓝 0) := by
              simpa using (hlim z.2 hz.2).const_sub 1
            simpa using this.const_mul (v z * fderiv ℝ ψ z (1, 0)))
        simpa using this
      simpa using hd.neg
    exact tendsto_nhds_unique hL hR
  -- the restricted signed measure
  set lam : SignedMeasure (ℝ × (Fin N → ℝ)) :=
    diffSigned (σ.toJordanDecomposition.posPart.restrict E)
      (σ.toJordanDecomposition.negPart.restrict E) with hlam
  have hlamA : ∀ A : Set (ℝ × (Fin N → ℝ)), MeasurableSet A →
      lam A = (σ.toJordanDecomposition.posPart (A ∩ E)).toReal -
        (σ.toJordanDecomposition.negPart (A ∩ E)).toReal := fun A hA => by
    rw [hlam]; unfold diffSigned
    rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def,
      Measure.restrict_apply hA, Measure.restrict_apply hA]
  have hU : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Fin N → ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hlam0 : lam = 0 := by
    refine boxBV_signed_eq_of_smooth_tests hU ?_ ?_ fun ψ hψ hcs hts => ?_
    · refine boxBV_variation_eq_zero_of_forall lam (hU.measurableSet.compl) fun A hA hAS => ?_
      rw [hlamA A hA]
      have : A ∩ E = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hAS hz.1 ⟨hz.2.1, mem_univ _⟩
      simp [this]
    · simp
    · have hψc : Continuous ψ := hψ.continuous
      have hi : ∀ ν : Measure (ℝ × (Fin N → ℝ)), [IsFiniteMeasure ν] → Integrable ψ ν :=
        fun ν _ => hψc.integrable_of_hasCompactSupport hcs
      rw [hlam, integral_diffSigned (hi _) (hi _), key ψ hψ hcs hts]
      simp
  refine boxBV_variation_eq_zero_of_forall σ hE fun A hA hAE => ?_
  have h1 := hlamA A hA
  rw [hlam0, inter_eq_left.2 hAE] at h1
  have h2 : σ A = (σ.toJordanDecomposition.posPart A).toReal -
      (σ.toJordanDecomposition.negPart A).toReal := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def]
  rw [h2, ← h1]
  rfl

end

end AnalysisBase.BoundedVariation
