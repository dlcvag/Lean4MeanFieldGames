/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullbackTest
import AnalysisBase.BoundedVariation.BoxBVDefs

/-!
# Pull back to the box: from compactly supported tests to all `C¹` tests

The time Green identity of `HasBoxBV` is tested against every `C¹` function of `ℝ × ℝᴺ`, with no
condition at the lateral boundary. For a function whose time measure is carried by the *open*
cylinder, the identity for all `C¹` tests follows from the identity for tests whose space support
is a compact subset of the open box: multiply a test by a smooth cutoff in space equal to `1` on a
sub-box and let the sub-box exhaust the box. Only the time derivative is involved, so the
cutoff costs nothing, and the three terms converge by dominated convergence (`u`, `u0`, `uEnd`
are integrable, `τ` is finite and carried by the open cylinder).

* `exists_cutoff`: smooth cutoffs in space.
* `timeGreen_of_compact`: the extension from compactly supported tests to all `C¹` tests.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- **Smooth cutoffs in the open box.** For `δ > 0` there is a smooth `χ : ℝᴺ → [0,1]`, equal to
`1` on the sub-box `∏ [aᵢ + δ, bᵢ - δ]` and with compact support in the open box. -/
theorem exists_cutoff (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, (∀ i, a i + δ ≤ y i ∧ y i ≤ b i - δ) → χ y = 1) ∧
      ∃ K : Set (Fin N → ℝ), IsCompact K ∧ K ⊆ boxOpen a b ∧ ∀ y, y ∉ K → χ y = 0 := by
  set U : Set (Fin N → ℝ) := Set.pi univ fun i => Ioo (a i + δ / 2) (b i - δ / 2) with hU
  set t : Set (Fin N → ℝ) := Set.pi univ fun i => Icc (a i + δ) (b i - δ) with ht
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have htc : IsClosed t := isClosed_set_pi fun _ _ => isClosed_Icc
  have htU : t ⊆ U := fun y hy i _ => by
    have := hy i (mem_univ i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨f, hf, hrange, hs, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    (s := Uᶜ) (t := t) hUo.isClosed_compl htc (disjoint_compl_left_iff.2 htU)
  refine ⟨f, hf, fun y => hrange ⟨y, rfl⟩, fun y hy => (h1 y).1 fun i _ => hy i, ?_⟩
  refine ⟨Set.pi univ fun i => Icc (a i + δ / 2) (b i - δ / 2),
    isCompact_univ_pi fun _ => isCompact_Icc, fun y hy => ?_, fun y hy => ?_⟩
  · rw [mem_boxOpen]
    intro i
    have := hy i (mem_univ i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine (hs y).1 fun hyU => hy fun i _ => ?_
    have := hyU i (mem_univ i)
    exact ⟨this.1.le, this.2.le⟩

/-- **Dominated convergence for cutoffs.** -/
theorem tendsto_integral_mul_cutoff {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → ℝ}
    (hF : Integrable F ν) {χ : ℕ → X → ℝ} (hm : ∀ k, AEStronglyMeasurable (χ k) ν)
    (hb : ∀ k x, |χ k x| ≤ 1) (hl : ∀ᵐ x ∂ν, Tendsto (fun k => χ k x) atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x, F x * χ k x ∂ν) atTop (𝓝 (∫ x, F x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun k => hF.1.mul (hm k)) hF.norm (fun k => Eventually.of_forall fun x => ?_) ?_
  · rw [norm_mul]
    calc ‖F x‖ * ‖χ k x‖ ≤ ‖F x‖ * 1 := by
          gcongr; rw [Real.norm_eq_abs]; exact hb k x
      _ = ‖F x‖ := mul_one _
  · filter_upwards [hl] with x hx
    simpa using hx.const_mul (F x)

/-- The product of an integrable function with a continuous one is integrable on the box. -/
theorem integrable_boxMeasure_mul_continuous (a b : Fin N → ℝ) {f ψ : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (boxMeasure a b)) (hψ : Continuous ψ) :
    Integrable (fun x => f x * ψ x) (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hψ.continuousOn
  refine hf.mul_bdd hψ.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
  exact hC x (boxOpen_subset_Icc a b hx)

/-- **The time Green identity from compactly supported tests to all `C¹` tests.** If `τ` is
carried by the open cylinder, `u ∈ L¹(Q_T)`, `u0, uEnd ∈ L¹(Ω)`, and the time identity holds for
every `C¹` test `ψ` which vanishes outside `ℝ × K`, `K` a compact subset of the open box, then it
holds for every `C¹` test. -/
theorem timeGreen_of_compact (hlt : ∀ i, a i < b i)
    {u : ℝ × (Fin N → ℝ) → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
    {u0 uEnd : (Fin N → ℝ) → ℝ}
    (hu : Integrable u (boxCylinderMeasure a b T))
    (hτ : τ.variation (boxCylinder a b T)ᶜ = 0)
    (hu0 : Integrable u0 (boxMeasure a b)) (huEnd : Integrable uEnd (boxMeasure a b))
    (hK : ∀ ψ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 ψ → ∀ K : Set (Fin N → ℝ), IsCompact K →
      K ⊆ boxOpen a b → (∀ t y, y ∉ K → ψ (t, y) = 0) →
      ∫ z, u z * fderiv ℝ ψ z (1, 0) ∂boxCylinderMeasure a b T =
        -(∫ᵛ z, ψ z ∂•τ) + (∫ x, uEnd x * ψ (T, x) ∂boxMeasure a b)
          - ∫ x, u0 x * ψ (0, x) ∂boxMeasure a b)
    (φ : ℝ × (Fin N → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) :
    ∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T =
      -(∫ᵛ z, φ z ∂•τ) + (∫ x, uEnd x * φ (T, x) ∂boxMeasure a b)
        - ∫ x, u0 x * φ (0, x) ∂boxMeasure a b := by
  classical
  -- the cutoffs
  have hex : ∀ k : ℕ, ∃ χ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, (∀ i, a i + 1 / ((k : ℝ) + 1) ≤ y i ∧ y i ≤ b i - 1 / ((k : ℝ) + 1)) → χ y = 1) ∧
      ∃ K : Set (Fin N → ℝ), IsCompact K ∧ K ⊆ boxOpen a b ∧ ∀ y, y ∉ K → χ y = 0 :=
    fun k => exists_cutoff (a := a) (b := b) _ (by positivity)
  choose χ hχd hχr hχ1 hχK using hex
  have hχc : ∀ k, Continuous (χ k) := fun k => (hχd k).continuous
  -- the cut test
  set φk : ℕ → ℝ × (Fin N → ℝ) → ℝ := fun k z => φ z * χ k z.2 with hφk
  have hφkd : ∀ k, ContDiff ℝ 1 (φk k) := fun k =>
    hφ.mul (((hχd k).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).comp contDiff_snd)
  have hφkt : ∀ k z, fderiv ℝ (φk k) z (1, 0) = fderiv ℝ φ z (1, 0) * χ k z.2 := fun k z => by
    have h1 := hasDerivAt_line_aux ((hφkd k).differentiable one_ne_zero z) (1, 0)
    have h2 := (hasDerivAt_line_aux (hφ.differentiable one_ne_zero z) (1, 0)).mul_const
      (χ k z.2)
    have : (fun r : ℝ => φk k (z + r • ((1 : ℝ), (0 : Fin N → ℝ)))) =
        fun r => φ (z + r • ((1 : ℝ), (0 : Fin N → ℝ))) * χ k z.2 := by
      funext r; simp [hφk]
    rw [this] at h1
    exact h1.unique h2
  have hid : ∀ k, ∫ z, u z * fderiv ℝ (φk k) z (1, 0) ∂boxCylinderMeasure a b T =
      -(∫ᵛ z, φk k z ∂•τ) + (∫ x, uEnd x * φk k (T, x) ∂boxMeasure a b)
        - ∫ x, u0 x * φk k (0, x) ∂boxMeasure a b := fun k => by
    obtain ⟨K, hKc, hKΩ, hKv⟩ := hχK k
    exact hK (φk k) (hφkd k) K hKc hKΩ fun t y hy => by simp [hφk, hKv y hy]
  -- pointwise convergence of the cutoffs on the open box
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
  have hmeasχ : ∀ k, Measurable fun z : ℝ × (Fin N → ℝ) => χ k z.2 := fun k =>
    (hχc k).measurable.comp measurable_snd
  have hae_cyl : ∀ᵐ z ∂boxCylinderMeasure a b T, z.2 ∈ boxOpen a b := by
    filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz using hz.2
  -- the three terms
  have hbdd : ∀ k y, |χ k y| ≤ 1 := fun k y => by
    rw [abs_of_nonneg (hχr k y).1]; exact (hχr k y).2
  have T1 : Tendsto (fun k => ∫ z, u z * fderiv ℝ (φk k) z (1, 0) ∂boxCylinderMeasure a b T)
      atTop (𝓝 (∫ z, u z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T)) := by
    have hF := boxBV_integrable_mul_continuous a b T hu
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
        : Continuous fun z => fderiv ℝ φ z ((1 : ℝ), (0 : Fin N → ℝ)))
    have := tendsto_integral_mul_cutoff hF (χ := fun k z => χ k z.2)
      (fun k => (hmeasχ k).aestronglyMeasurable) (fun k z => hbdd k _)
      (hae_cyl.mono fun z hz => hlim _ hz)
    refine this.congr fun k => integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hφkt]; ring
  have T3 : ∀ (s : ℝ) (f : (Fin N → ℝ) → ℝ), Integrable f (boxMeasure a b) →
      Tendsto (fun k => ∫ x, f x * φk k (s, x) ∂boxMeasure a b) atTop
        (𝓝 (∫ x, f x * φ (s, x) ∂boxMeasure a b)) := by
    intro s f hf
    have hF := integrable_boxMeasure_mul_continuous a b hf
      (hφ.continuous.comp (Continuous.prodMk_right s))
    have := tendsto_integral_mul_cutoff hF (χ := fun k x => χ k x)
      (fun k => (hχc k).aestronglyMeasurable) hbdd
      (by
        filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx using hlim x hx)
    refine this.congr fun k => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hφk, Function.comp_apply]; ring
  have T2 : Tendsto (fun k => ∫ᵛ z, φk k z ∂•τ) atTop (𝓝 (∫ᵛ z, φ z ∂•τ)) := by
    have hvar : τ.variation =
        τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
      rw [← SignedMeasure.totalVariation_eq_variation]; rfl
    have hIφ : Integrable φ τ.variation :=
      boxBV_integrable_variation_of_continuous a b T hτ hφ.continuous
    have hI := hIφ
    rw [hvar] at hI
    have hint : ∀ k, Integrable (φk k) τ.variation := fun k =>
      boxBV_integrable_variation_of_continuous a b T hτ (hφkd k).continuous
    have e : ∀ f : ℝ × (Fin N → ℝ) → ℝ, Integrable f τ.variation →
        ∫ᵛ z, f z ∂•τ = (∫ z, f z ∂τ.toJordanDecomposition.posPart) -
          ∫ z, f z ∂τ.toJordanDecomposition.negPart := fun f hf =>
      integral_signed_eq_jordan τ hf
    rw [e φ hIφ]
    simp_rw [e _ (hint _)]
    have h0 : (τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart)
        (boxCylinder a b T)ᶜ = 0 := by rw [← hvar]; exact hτ
    rw [Measure.add_apply, add_eq_zero] at h0
    have conv : ∀ ν : Measure (ℝ × (Fin N → ℝ)), ν (boxCylinder a b T)ᶜ = 0 →
        Integrable φ ν → Tendsto (fun k => ∫ z, φk k z ∂ν) atTop (𝓝 (∫ z, φ z ∂ν)) :=
      fun ν hν hφν => by
        have hae : ∀ᵐ z ∂ν, z.2 ∈ boxOpen a b := by
          have : ∀ᵐ z ∂ν, z ∈ boxCylinder a b T := by rw [ae_iff]; exact hν
          exact this.mono fun z hz => hz.2
        exact tendsto_integral_mul_cutoff hφν (χ := fun k z => χ k z.2)
          (fun k => (hmeasχ k).aestronglyMeasurable) (fun k z => hbdd k _)
          (hae.mono fun z hz => hlim _ hz)
    exact (conv _ h0.1 hI.left_of_add_measure).sub (conv _ h0.2 hI.right_of_add_measure)
  have T4 := ((T2.neg).add (T3 T uEnd huEnd)).sub (T3 0 u0 hu0)
  exact tendsto_nhds_unique ((tendsto_congr hid).1 T1) T4

end

end AnalysisBase.BoundedVariation
