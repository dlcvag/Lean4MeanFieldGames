/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.ConvexTraceOperator

/-!
# The Green identity for `W^{1,1}` functions on a convex `C²` domain

Let `Ω` be a nonempty bounded convex domain with a `C²` collar, `σ = collarSurfaceMeasure Ω μ`,
`ν = outerNormal Ω`, and `u ∈ W^{1,1}(Ω)` with weak derivative `g` and trace
`trace μ Ω u g` (see `ConvexTraceOperator`).

* `green_identity`: for `φ : E → ℝ` of class `C¹` and `v : E`,
  `∫_Ω (u D_vφ + (g · v) φ) dμ = ∫ (tr u) φ ⟪ν, v⟫ dσ`.
* `trace_ae_eq_of_green`: the boundary term is characterized by this identity: if `τ ∈ L¹(σ)`
  satisfies it (for all `C¹` `φ` and all `v`) in place of the trace, then `τ = tr u` `σ`-a.e.

The identity holds for `C¹` approximants by the Gauss–Green formula `gaussGreen` applied to
`wₙ φ`, and passes to the limit since `φ` and `Dφ` are bounded on the compact set `closure Ω`.
The characterization uses the fundamental lemma of the calculus of variations on `σ`, applied to
`(τ - tr u) ν_i`, and `∑ νᵢ² = ‖ν‖² = 1` on the frontier.
-/

open MeasureTheory Set Filter Topology Metric

open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- The outer normal is a measurable function. -/
theorem measurable_outerNormal (Ω : Set E) : Measurable (outerNormal Ω) :=
  ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
    (measurable_fderiv ℝ (signedDist Ω))).neg

/-- Product of an `L¹(σ)` function with a continuous function and a normal component is
integrable. -/
theorem integrable_mul_continuous_normal (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {f φ : E → ℝ} (hf : Integrable f (collarSurfaceMeasure Ω μ)) (hφ : Continuous φ) (v : E) :
    Integrable (fun x => f x * φ x * inner ℝ (outerNormal Ω x) v) (collarSurfaceMeasure Ω μ) := by
  obtain ⟨B, hB⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  have hfr := ae_mem_frontier (μ := μ) h hbdd
  have h1 : Integrable (fun x => f x * φ x) (collarSurfaceMeasure Ω μ) :=
    hf.mul_bdd hφ.aestronglyMeasurable (c := B) (by
      filter_upwards [hfr] with x hx
      exact hB x (frontier_subset_closure hx))
  refine h1.mul_bdd (c := ‖v‖) ?_ ?_
  · exact ((measurable_outerNormal Ω).inner measurable_const).aestronglyMeasurable
  · filter_upwards [hfr] with x hx
    have := norm_outerNormal_eq_one h hx
    calc ‖inner ℝ (outerNormal Ω x) v‖ ≤ ‖outerNormal Ω x‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ := by rw [this, one_mul]

/-- From a real inequality `‖A‖ ≤ k₁ ‖a‖ + k₂ ‖b‖` to extended norms. -/
theorem enorm_le_of_le_mul_add {α β γ : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] {A : α} {a : β} {b : γ} {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (h : ‖A‖ ≤ k₁ * ‖a‖ + k₂ * ‖b‖) :
    ‖A‖ₑ ≤ ENNReal.ofReal k₁ * ‖a‖ₑ + ENNReal.ofReal k₂ * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖A‖ ≤ ENNReal.ofReal (k₁ * ‖a‖ + k₂ * ‖b‖) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hk₁ (norm_nonneg _)) (mul_nonneg hk₂ (norm_nonneg _)),
        ENNReal.ofReal_mul hk₁, ENNReal.ofReal_mul hk₂]

/-- Integral bound from a pointwise two-term bound. -/
theorem lintegral_enorm_le_of_le {α β γ δ' : Type*} {m : MeasurableSpace α} {ν : Measure α}
    [NormedAddCommGroup γ] [NormedAddCommGroup β] [NormedAddCommGroup δ'] {A : α → γ}
    {a : α → β} {b : α → δ'} {K₁ K₂ : ℝ≥0∞} (hK₁ : K₁ ≠ ⊤) (hK₂ : K₂ ≠ ⊤)
    (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (h : ∀ᵐ x ∂ν, ‖A x‖ₑ ≤ K₁ * ‖a x‖ₑ + K₂ * ‖b x‖ₑ) :
    ∫⁻ x, ‖A x‖ₑ ∂ν ≤ K₁ * eLpNorm a 1 ν + K₂ * eLpNorm b 1 ν := by
  calc ∫⁻ x, ‖A x‖ₑ ∂ν ≤ ∫⁻ x, (K₁ * ‖a x‖ₑ + K₂ * ‖b x‖ₑ) ∂ν := lintegral_mono_ae h
    _ = K₁ * ∫⁻ x, ‖a x‖ₑ ∂ν + K₂ * ∫⁻ x, ‖b x‖ₑ ∂ν := by
      rw [lintegral_add_left' (ha.enorm.const_mul K₁), lintegral_const_mul' _ _ hK₁,
        lintegral_const_mul' _ _ hK₂]
    _ = _ := by rw [eLpNorm_one_eq_lintegral_enorm ha, eLpNorm_one_eq_lintegral_enorm hb]

/-- **Green identity for `W^{1,1}` functions.**  For `u ∈ W^{1,1}(Ω)` with weak derivative `g`,
`φ` of class `C¹` on `E` and a direction `v`,
`∫_Ω (u D_vφ + (g · v) φ) dμ = ∫ (tr u) φ ⟪ν, v⟫ dσ`. -/
theorem green_identity (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) :
    ∫ x in Ω, (u x * fderiv ℝ φ x v + g x v * φ x) ∂μ =
      ∫ x, trace μ Ω u g x * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ) := by
  have hΩ := h.isOpen_domain
  obtain ⟨w, hw⟩ := exists_isC1Approx hconv hΩ hbdd hu
  set σ := collarSurfaceMeasure Ω μ with hσ
  set τ := trace μ Ω u g with hτdef
  have hτ : MemLp τ 1 σ := trace_memLp h hconv hbdd hne hu
  have hτ1 : Integrable τ σ := memLp_one_iff_integrable.1 hτ
  have hφc : Continuous φ := hφ.continuous
  have hDφ : Continuous fun x => fderiv ℝ φ x := hφ.continuous_fderiv one_ne_zero
  obtain ⟨B1, hB1⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨B2, hB2⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hDφ.continuousOn
  -- the identity for the approximants
  have hGG : ∀ n, ∫ x in Ω, (w n x * fderiv ℝ φ x v + fderiv ℝ (w n) x v * φ x) ∂μ =
      ∫ x, w n x * φ x * inner ℝ (outerNormal Ω x) v ∂σ := by
    intro n
    have hG := gaussGreen (μ := μ) h hbdd ((hw.contDiff n).mul hφ) v
    have e1 : ∀ x, fderiv ℝ (fun y => w n y * φ y) x v =
        w n x * fderiv ℝ φ x v + fderiv ℝ (w n) x v * φ x := fun x => by
      rw [fderiv_fun_mul ((hw.contDiff n).differentiable one_ne_zero x)
        (hφ.differentiable one_ne_zero x)]
      simp
      ring
    simp_rw [e1] at hG
    rw [hG]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [outerNormal]
  -- convergence of the interior terms
  have hL : Tendsto (fun n => ∫ x in Ω, (w n x * fderiv ℝ φ x v + fderiv ℝ (w n) x v * φ x) ∂μ)
      atTop (𝓝 (∫ x in Ω, (u x * fderiv ℝ φ x v + g x v * φ x) ∂μ)) := by
    refine tendsto_integral_of_L1 (μ := μ.restrict Ω)
      (fun x => u x * fderiv ℝ φ x v + g x v * φ x) ?_ (Eventually.of_forall fun n => ?_) ?_
    · exact (hu.1.aestronglyMeasurable.mul
        (hDφ.clm_apply continuous_const).aestronglyMeasurable).add
        ((memLp_apply_of_memLp hu.2.1 v).aestronglyMeasurable.mul hφc.aestronglyMeasurable)
    · exact integrableOn_of_continuous hbdd (((hw.contDiff n).continuous.mul
        (hDφ.clm_apply continuous_const)).add
        (((hw.contDiff n).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).mul hφc))
    · set K₁ := ENNReal.ofReal (|B2| * ‖v‖) with hK₁
      set K₂ := ENNReal.ofReal (|B1| * ‖v‖) with hK₂
      have hup : ∀ n, ∫⁻ x, ‖(w n x * fderiv ℝ φ x v + fderiv ℝ (w n) x v * φ x) -
          (u x * fderiv ℝ φ x v + g x v * φ x)‖ₑ ∂(μ.restrict Ω) ≤
          K₁ * eLpNorm (fun x => w n x - u x) 1 (μ.restrict Ω) +
            K₂ * eLpNorm (fun x => fderiv ℝ (w n) x - g x) 1 (μ.restrict Ω) := by
        intro n
        refine lintegral_enorm_le_of_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
          ((hw.contDiff n).continuous.aestronglyMeasurable.sub hu.1.aestronglyMeasurable)
          (((hw.contDiff n).continuous_fderiv one_ne_zero).aestronglyMeasurable.sub
            hu.2.1.aestronglyMeasurable) ?_
        filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun x hx => hx)]
          with x hx
        refine enorm_le_of_le_mul_add (by positivity) (by positivity) ?_
        have b1 : ‖φ x‖ ≤ |B1| := (hB1 x (subset_closure hx)).trans (le_abs_self _)
        have b2 : ‖fderiv ℝ φ x‖ ≤ |B2| := (hB2 x (subset_closure hx)).trans (le_abs_self _)
        have c1 : ‖fderiv ℝ φ x v‖ ≤ |B2| * ‖v‖ :=
          ((fderiv ℝ φ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))
        have c2 : ‖(fderiv ℝ (w n) x - g x) v‖ ≤ ‖fderiv ℝ (w n) x - g x‖ * ‖v‖ :=
          (fderiv ℝ (w n) x - g x).le_opNorm v
        have e : (w n x * fderiv ℝ φ x v + fderiv ℝ (w n) x v * φ x) -
            (u x * fderiv ℝ φ x v + g x v * φ x) =
            (w n x - u x) * fderiv ℝ φ x v + (fderiv ℝ (w n) x - g x) v * φ x := by
          simp only [sub_apply]; ring
        rw [e]
        calc ‖(w n x - u x) * fderiv ℝ φ x v + (fderiv ℝ (w n) x - g x) v * φ x‖
            ≤ ‖(w n x - u x) * fderiv ℝ φ x v‖ + ‖(fderiv ℝ (w n) x - g x) v * φ x‖ :=
              norm_add_le _ _
          _ = ‖w n x - u x‖ * ‖fderiv ℝ φ x v‖ + ‖(fderiv ℝ (w n) x - g x) v‖ * ‖φ x‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ ‖w n x - u x‖ * (|B2| * ‖v‖) +
              (‖fderiv ℝ (w n) x - g x‖ * ‖v‖) * |B1| := by
              gcongr
          _ = |B2| * ‖v‖ * ‖w n x - u x‖ + |B1| * ‖v‖ * ‖fderiv ℝ (w n) x - g x‖ := by ring
      have hlim : Tendsto (fun n => K₁ * eLpNorm (fun x => w n x - u x) 1 (μ.restrict Ω) +
          K₂ * eLpNorm (fun x => fderiv ℝ (w n) x - g x) 1 (μ.restrict Ω)) atTop (𝓝 0) := by
        have := (ENNReal.Tendsto.const_mul (a := K₁) hw.tendsto_fun
          (Or.inr ENNReal.ofReal_ne_top)).add
          (ENNReal.Tendsto.const_mul (a := K₂) hw.tendsto_deriv (Or.inr ENNReal.ofReal_ne_top))
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) hup
  -- convergence of the boundary terms
  have hR : Tendsto (fun n => ∫ x, w n x * φ x * inner ℝ (outerNormal Ω x) v ∂σ) atTop
      (𝓝 (∫ x, τ x * φ x * inner ℝ (outerNormal Ω x) v ∂σ)) := by
    have : IsFiniteMeasure σ := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
    refine tendsto_integral_of_L1 (μ := σ) (fun x => τ x * φ x * inner ℝ (outerNormal Ω x) v)
      ?_ (Eventually.of_forall fun n => ?_) ?_
    · exact (hτ.aestronglyMeasurable.mul hφc.aestronglyMeasurable).mul
        ((measurable_outerNormal Ω).inner measurable_const).aestronglyMeasurable
    · exact integrable_mul_continuous_normal (μ := μ) h hbdd
        (integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd (hw.contDiff n).continuous)
        hφc v
    · set K := ENNReal.ofReal (|B1| * ‖v‖) with hK
      have hup : ∀ n, ∫⁻ x, ‖w n x * φ x * inner ℝ (outerNormal Ω x) v -
          τ x * φ x * inner ℝ (outerNormal Ω x) v‖ₑ ∂σ ≤
          K * eLpNorm (fun x => w n x - τ x) 1 σ := by
        intro n
        have hm : AEStronglyMeasurable (fun x => w n x - τ x) σ :=
          (hw.contDiff n).continuous.aestronglyMeasurable.sub hτ.aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_enorm hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_frontier (μ := μ) h hbdd] with x hx
        have b1 : ‖φ x‖ ≤ |B1| := (hB1 x (frontier_subset_closure hx)).trans (le_abs_self _)
        have hν := norm_outerNormal_eq_one h hx
        have c : ‖inner ℝ (outerNormal Ω x) v‖ ≤ ‖v‖ := by
          calc ‖inner ℝ (outerNormal Ω x) v‖ ≤ ‖outerNormal Ω x‖ * ‖v‖ := norm_inner_le_norm _ _
            _ = ‖v‖ := by rw [hν, one_mul]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : w n x * φ x * inner ℝ (outerNormal Ω x) v -
            τ x * φ x * inner ℝ (outerNormal Ω x) v =
            (w n x - τ x) * φ x * inner ℝ (outerNormal Ω x) v := by ring
        rw [e, norm_mul, norm_mul]
        calc ‖w n x - τ x‖ * ‖φ x‖ * ‖inner ℝ (outerNormal Ω x) v‖
            ≤ ‖w n x - τ x‖ * |B1| * ‖v‖ := by gcongr
          _ = |B1| * ‖v‖ * ‖w n x - τ x‖ := by ring
      have hlim : Tendsto (fun n => K * eLpNorm (fun x => w n x - τ x) 1 σ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := K) (tendsto_trace h hconv hbdd hne hu hw)
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) hup
  exact tendsto_nhds_unique (hL.congr hGG) hR

/-- **Characterization of the boundary term.**  If `τ' ∈ L¹(σ)` satisfies the Green identity
(for all `C¹` functions `φ` and all directions `v`) in place of the trace, then `τ'` is the trace
`σ`-a.e. -/
theorem trace_ae_eq_of_green (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) {τ' : E → ℝ}
    (hτ' : Integrable τ' (collarSurfaceMeasure Ω μ))
    (hid : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ v : E,
      ∫ x in Ω, (u x * fderiv ℝ φ x v + g x v * φ x) ∂μ =
        ∫ x, τ' x * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ)) :
    τ' =ᵐ[collarSurfaceMeasure Ω μ] trace μ Ω u g := by
  set σ := collarSurfaceMeasure Ω μ with hσ
  set τ := trace μ Ω u g with hτdef
  have hτ1 : Integrable τ σ := memLp_one_iff_integrable.1 (trace_memLp h hconv hbdd hne hu)
  set b := stdOrthonormalBasis ℝ E with hb
  have hcomp : ∀ i, ∀ᵐ x ∂σ, (τ' x - τ x) * inner ℝ (outerNormal Ω x) (b i) = 0 := by
    intro i
    have hint : Integrable (fun x => (τ' x - τ x) * inner ℝ (outerNormal Ω x) (b i)) σ := by
      have := integrable_mul_continuous_normal (μ := μ) h hbdd (hτ'.sub hτ1)
        (continuous_const (y := (1 : ℝ))) (b i)
      simpa using this
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := σ) hint.locallyIntegrable ?_
    intro ψ hψ hψc
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have i1 := integrable_mul_continuous_normal (μ := μ) h hbdd hτ' hψ1.continuous (b i)
    have i2 := integrable_mul_continuous_normal (μ := μ) h hbdd hτ1 hψ1.continuous (b i)
    have e : ∀ x, ψ x • ((τ' x - τ x) * inner ℝ (outerNormal Ω x) (b i)) =
        τ' x * ψ x * inner ℝ (outerNormal Ω x) (b i) -
          τ x * ψ x * inner ℝ (outerNormal Ω x) (b i) := fun x => by
      simp only [smul_eq_mul]; ring
    simp_rw [e]
    rw [integral_sub i1 i2, ← hid ψ hψ1 (b i), green_identity h hconv hbdd hne hu hψ1 (b i),
      sub_self]
  have hall : ∀ᵐ x ∂σ, ∀ i, (τ' x - τ x) * inner ℝ (outerNormal Ω x) (b i) = 0 :=
    ae_all_iff.2 hcomp
  filter_upwards [hall, ae_mem_frontier (μ := μ) h hbdd] with x hx hxf
  have hν := norm_outerNormal_eq_one h hxf
  have hsum := b.sum_sq_norm_inner_right (outerNormal Ω x)
  have h1 : ∑ i, (inner ℝ (b i) (outerNormal Ω x)) ^ 2 = 1 := by
    simpa [hν, Real.norm_eq_abs, sq_abs] using hsum
  have : τ' x - τ x = 0 := by
    calc τ' x - τ x = (τ' x - τ x) * ∑ i, (inner ℝ (b i) (outerNormal Ω x)) ^ 2 := by
          rw [h1, mul_one]
      _ = ∑ i, ((τ' x - τ x) * inner ℝ (outerNormal Ω x) (b i)) *
            inner ℝ (b i) (outerNormal Ω x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm (b i)]
          ring
      _ = 0 := by simp [hx]
  linarith

end

end AnalysisBase.Sobolev.OpenWeak
