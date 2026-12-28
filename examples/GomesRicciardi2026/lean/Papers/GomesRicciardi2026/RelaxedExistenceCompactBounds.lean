/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceSeq
import Papers.GomesRicciardi2026.RelaxationLateral
import AnalysisBase.BoundedVariation.BoxBVCompactnessDefect

/-!
# Hypotheses of the compactness theorem for the minimizing sequence (packet P9, paper 1933–1942)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

For `C¹` pairs `v` with `v(T) = u_T` and `𝓘(v) ≤ E` this file proves the hypotheses of
`hasBoxBV_compactness_defect`:

* `variation_toReal_withDensityᵥ`: the total variation of `ρ μ` is `∫ |ρ|`;
* `memLp_grad_toLp`, `eLpNorm_grad_toLp_le`: `∇v ∈ L^r` with norm `≤ K^{1/r}` from `∫|∇v|^r ≤ K`;
* `tau_lower_bound`: the negative part of the time measure `v_t dz` is uniformly small near the
  time faces (`v_t ≥ -C - α` with `α` bounded in `L^{q'}`; Hölder), the hypothesis of the
  one-sided rows of `hasBoxBV_compactness_defect`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Bounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The total variation of `ρ μ` is `∫ |ρ| dμ`. -/
theorem variation_toReal_withDensityᵥ {ρ : α → ℝ} (hρ : Integrable ρ μ) :
    (((μ.withDensityᵥ ρ).variation univ).toReal) = ∫ x, |ρ x| ∂μ := by
  rw [Measure.variation_withDensityᵥ hρ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_norm_eq_lintegral_enorm hρ,
    ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]
  simp [Real.norm_eq_abs]

end Bounds

section Smooth

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- The Euclidean norm of the coordinate vector is `vnorm`. -/
theorem norm_toLp_eq_vnorm {N : ℕ} (p : Point N) :
    ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin N))‖ = vnorm p := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

theorem aestronglyMeasurable_toLp_grad (v : C1Cyl a b T) :
    AEStronglyMeasurable (fun z => (WithLp.toLp 2 (v.grad z) : EuclideanSpace ℝ (Fin (n + 1))))
      (cylMeasure a b T) := by
  have hg : ∀ i, AEStronglyMeasurable (fun z => v.grad z i) (cylMeasure a b T) := fun i =>
    (AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      (v.continuousOn_grad_Icc i)).aestronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.2 fun i => (hg i).aemeasurable).aestronglyMeasurable

/-- `∇v ∈ L^r` (as a Euclidean-valued function) for a `C¹` pair. -/
theorem memLp_grad_toLp (v : C1Cyl a b T) (r : ℝ) :
    MemLp (fun z => (WithLp.toLp 2 (v.grad z) : EuclideanSpace ℝ (Fin (n + 1))))
      (ENNReal.ofReal r) (cylMeasure a b T) := by
  refine MemLp.of_bound (aestronglyMeasurable_toLp_grad v) (Real.sqrt ((n + 1 : ℕ) *
    (‖v‖ * ‖v‖))) ?_
  exact Eventually.of_forall fun z => by
    rw [norm_toLp_eq_vnorm]; exact v.vnorm_grad_le z

/-- `‖∇v‖_{L^r} ≤ K^{1/r}` from `∫ |∇v|^r ≤ K`. -/
theorem eLpNorm_grad_toLp_le {r K : ℝ} (hr : 1 < r) (v : C1Cyl a b T)
    (hK : (∫ z, vnorm (v.grad z) ^ r ∂(cylMeasure a b T)) ≤ K) :
    eLpNorm (fun z => (WithLp.toLp 2 (v.grad z) : EuclideanSpace ℝ (Fin (n + 1))))
      (ENNReal.ofReal r) (cylMeasure a b T) ≤ ENNReal.ofReal (K ^ r⁻¹) := by
  have hr0 : 0 < r := by linarith
  rw [(memLp_grad_toLp v r).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun z => ?_) ?_
    (inv_nonneg.2 hr0.le))
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · simpa only [norm_toLp_eq_vnorm] using hK

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- **The negative part of the time measure is uniformly small near `t = T`.** If
`-v_t + H(x,∇v) ≤ S` with `‖S‖_{L^{q'}} ≤ K₁`, then `v_t ≥ -C - |S|`, so for every measurable
`A ⊆ (T-δ, ∞) × ℝᴺ` one has `(v_t dz)(A) ≥ -(C δ|Ω| + K₁ (δ|Ω|)^{1/q})`; this is the
hypothesis of the one-sided rows of `hasBoxBV_compactness_defect` (GR-BV-4, section 4). -/
theorem tau_lower_bound {K1 : ℝ} (hK1 : 0 ≤ K1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : C1Cyl a b T) (S : SpaceTime (n + 1) → ℝ),
      MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) →
      (eLpNorm S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal ≤ K1 →
      (∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) →
      ∀ A : Set (SpaceTime (n + 1)), MeasurableSet A →
        A ⊆ Ioi (T - δ) ×ˢ (univ : Set (Point (n + 1))) →
        -ε ≤ ((cylMeasure a b T).withDensityᵥ v.dt) A := by
  classical
  have hq' := one_lt_conjExp hp.q_gt
  have hC := hp.C_pos
  set e : ℝ := 1 - 1 / conjExp q with he
  have he0 : 0 < e := by
    have : 1 / conjExp q < 1 := by rw [div_lt_one (by linarith)]; exact hq'
    linarith
  set w : ℝ := (boxMeasure a b).real univ with hw
  have hw0 : 0 ≤ w := measureReal_nonneg
  set G : ℝ → ℝ := fun δ => C * (δ * w) + K1 * (δ * w) ^ e with hG
  have hGlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt G 0 := by
      refine ContinuousAt.add (by fun_prop) (ContinuousAt.mul continuousAt_const ?_)
      exact (Real.continuous_rpow_const he0.le).continuousAt.comp (by fun_prop : Continuous
        fun δ : ℝ => δ * w).continuousAt
    have h0 : G 0 = 0 := by simp [hG, Real.zero_rpow he0.ne']
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at this
  obtain ⟨δ, hδ, hδ0⟩ := ((hGlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun v S hS hSK hAS A hA hAsub => ?_⟩
  set μ := cylMeasure a b T with hμ
  have hdt : Integrable v.dt μ :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc
  rw [withDensityᵥ_apply hdt hA]
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (conjExp q) := ENNReal.one_le_ofReal.mpr hq'.le
  have hSi : Integrable S μ := hS.integrable hq1
  -- pointwise lower bound
  have hpt : ∀ᵐ z ∂μ, -C + -|S z| ≤ v.dt z := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have h1 := hAS z hz
    have h2 := (hp.H_growth z.2 hz.2 (v.grad z)).1
    have h3 : 0 ≤ C⁻¹ * vnorm (v.grad z) ^ r :=
      mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have := le_abs_self (S z)
    linarith
  have hSnegAbs : Integrable (fun z => -|S z|) μ := hSi.abs.neg
  have hint1 : ∫ z in A, (-C + -|S z|) ∂μ ≤ ∫ z in A, v.dt z ∂μ :=
    setIntegral_mono_ae (((integrable_const (-C)).add hSnegAbs).integrableOn)
      hdt.integrableOn (show (fun z => -C + -|S z|) ≤ᵐ[μ] v.dt from hpt)
  -- the measure of `A`
  have hAmeas : μ.real A ≤ δ * w := by
    have hsub : A ∩ cylinder a b T ⊆ Ioo (T - δ) T ×ˢ boxOpen a b := by
      rintro z ⟨hzA, hz1, hz2⟩
      exact ⟨⟨(hAsub hzA).1, hz1.2⟩, hz2⟩
    have h1 : μ A ≤ volume (Ioo (T - δ) T ×ˢ boxOpen a b) := by
      rw [hμ, Measure.restrict_apply hA]
      exact measure_mono hsub
    have h2 : volume (Ioo (T - δ) T ×ˢ boxOpen a b) = ENNReal.ofReal δ * boxMeasure a b univ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Measure.restrict_apply_univ]
      congr 2
      · ring_nf
    have hfin : volume (Ioo (T - δ) T ×ˢ boxOpen a b) ≠ ⊤ := by
      rw [h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have := ENNReal.toReal_mono hfin h1
    rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0.le] at this
    exact this
  -- Hölder on `A`
  have hholder : ∫ z in A, |S z| ∂μ ≤ K1 * (δ * w) ^ e := by
    have hSA : MemLp S (ENNReal.ofReal (conjExp q)) (μ.restrict A) := hS.restrict A
    have h1 := integral_abs_le_eLpNorm hq'.le hSA
    have h2 : (eLpNorm S (ENNReal.ofReal (conjExp q)) (μ.restrict A)).toReal ≤ K1 :=
      le_trans (ENNReal.toReal_mono hS.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)) hSK
    have h3 : ((μ.restrict A).real univ) ^ e ≤ (δ * w) ^ e := by
      refine Real.rpow_le_rpow measureReal_nonneg ?_ he0.le
      simpa [Measure.real, Measure.restrict_apply_univ] using hAmeas
    refine h1.trans ?_
    exact mul_le_mul h2 h3 (Real.rpow_nonneg measureReal_nonneg _) hK1
  have hI : ∫ z in A, (-C + -|S z|) ∂μ = -(C * μ.real A) - ∫ z in A, |S z| ∂μ := by
    have h1 : IntegrableOn (fun _ : SpaceTime (n + 1) => -C) A μ :=
      (integrable_const _).integrableOn
    have h2 : IntegrableOn (fun z => -|S z|) A μ := hSnegAbs.integrableOn
    rw [integral_add h1 h2]
    simp only [integral_neg, setIntegral_const, smul_eq_mul]
    ring
  have hCA : C * μ.real A ≤ C * (δ * w) := mul_le_mul_of_nonneg_left hAmeas hC.le
  have hGδ : G δ < ε := hδ
  have : G δ = C * (δ * w) + K1 * (δ * w) ^ e := rfl
  linarith

end Smooth

end GomesRicciardiChallenge
end
