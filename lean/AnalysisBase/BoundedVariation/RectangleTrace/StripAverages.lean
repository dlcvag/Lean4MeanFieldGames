/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.RectangleDerivative
import AnalysisBase.BoundedVariation.RectangleCutoff
import AnalysisBase.BoundedVariation.RectangleCoordinates
import AnalysisBase.BoundedVariation.RectangleTestDuality

/-!
# Strip averages

First part of `AnalysisBase.BoundedVariation.RectangleTrace`: the coordinate bridge, the strip
averages `stripAvgLeft` and `stripAvgRight`, their `L¹` convergence, and the reflection to the right
side. The helpers used by the later parts are public.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open RectangleCutoff RectangleCoordinates RectangleTestDuality

noncomputable section

/-! ### Coordinate bridge -/

private def planeCLE' : E 2 ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private def planeMeasEquiv' : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- A BV function on an open rectangle, transported to the plane, is integrable on the rectangle. -/
theorem integrableOn_of_memBV_rect {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1))) :
    IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume := by
  have hΩ : MeasurableSet (Ioo a b ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hmp : MeasurePreserving planeCLE' (volume.restrict (planeCLE' ⁻¹' (Ioo a b ×ˢ Ioo c d)))
      (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
    have h0 : MeasurePreserving planeCLE' volume volume := by
      change MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) volume volume
      exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    exact h0.restrict_preimage hΩ
  rw [IntegrableOn, ← hmp.integrable_comp_emb planeMeasEquiv'.measurableEmbedding]
  exact hf.1

/-! ### Left and right strip-average `L¹` convergence -/

/-- Average of `f` over the strip `Ioo a (a + h)` in the first coordinate, as a function of the
second. -/
def stripAvgLeft (f : ℝ × ℝ → ℝ) (a h : ℝ) : ℝ → ℝ :=
  fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x)

/-- The left strip average of an integrable function is integrable in the second coordinate. -/
theorem integrableOn_stripAvgLeft {a b c d h : ℝ} (hh : 0 < h) (hhb : a + h ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume) :
    IntegrableOn (stripAvgLeft f a h) (Ioo c d) volume := by
  have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
    prod_mono (Ioo_subset_Ioo_right hhb) subset_rfl
  have hf' : Integrable f ((volume.restrict (Ioo a (a + h))).prod (volume.restrict (Ioo c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf.mono_set hsub
  exact hf'.integral_prod_right.const_mul h⁻¹

private theorem integral_stripAvgLeft_mul {a b c d h : ℝ} (hh : 0 < h) (hhb : a + h ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {C : ℝ} (hψb : ∀ x, |ψ x| ≤ C) :
    (∫ x in Ioo c d, stripAvgLeft f a h x * ψ x) =
      ∫ z in Ioo a b ×ˢ Ioo c d,
        f z * (h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 * ψ z.2) := by
  have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
    prod_mono (Ioo_subset_Ioo_right hhb) subset_rfl
  have hmul_int : IntegrableOn (fun z : ℝ × ℝ => f z * ψ z.2) (Ioo a (a + h) ×ˢ Ioo c d) volume :=
    integrableOn_mul_bdd (hf.mono_set hsub) (hψ.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hψb z.2)
  have h1 : (∫ x in Ioo c d, stripAvgLeft f a h x * ψ x) =
      h⁻¹ * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ψ z.2 := by
    have heq : (fun x => stripAvgLeft f a h x * ψ x) =
        fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x) * ψ x := by
      ext x
      simp [stripAvgLeft, integral_mul_const, mul_assoc]
    rw [heq, integral_const_mul]
    congr 1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmul_int
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_symm (fun z => f z * ψ z.2) hmul_int).symm
  rw [h1, ← integral_const_mul]
  have h2 : (∫ z in Ioo a (a + h) ×ˢ Ioo c d, h⁻¹ * (f z * ψ z.2)) =
      ∫ z in Ioo a b ×ˢ Ioo c d,
        (Ioo a (a + h) ×ˢ Ioo c d).indicator (fun w => h⁻¹ * (f w * ψ w.2)) z := by
    rw [setIntegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
      inter_eq_self_of_subset_right hsub]
  rw [h2]
  refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz => ?_
  by_cases hz1 : z.1 ∈ Ioo a (a + h)
  · have hz_in : z ∈ Ioo a (a + h) ×ˢ Ioo c d := ⟨hz1, hz.2⟩
    simp [hz1, hz_in]; ring
  · have hz_out : z ∉ Ioo a (a + h) ×ˢ Ioo c d := fun h => hz1 h.1
    simp [hz1, hz_out]

private theorem stripAvgLeft_diff_l1_le {a b c d h₁ h₂ : ℝ} (hcd : c < d)
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) (hh₂ : a + h₂ < b)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ_t ζ) :
    (∫ x in Ioo c d, |stripAvgLeft f a h₁ x - stripAvgLeft f a h₂ x|) ≤
      μ_t.variation.real (Ioo a (a + h₂) ×ˢ Ioo c d) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hS : MeasurableSet (Ioo a (a + h₂) ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hi1 : IntegrableOn (stripAvgLeft f a h₁) (Ioo c d) volume :=
    integrableOn_stripAvgLeft hh₁ (by linarith) hf
  have hi2 : IntegrableOn (stripAvgLeft f a h₂) (Ioo c d) volume :=
    integrableOn_stripAvgLeft (by linarith) hh₂.le hf
  refine integral_abs_le_of_c1_pairing_le hcd (hi1.sub hi2) measureReal_nonneg ?_
  intro ψ hψr hψc hψs hψb
  let φ : ℝ → ℝ → ℝ := fun δ t =>
    normTrap (a + δ) (a + h₁ - δ) δ t - normTrap (a + δ) (a + h₂ - δ) δ t
  let η : ℝ → ℝ → ℝ := fun δ t =>
    stepTrap a (a + δ) (a + h₁ - δ) δ t - stepTrap a (a + δ) (a + h₂ - δ) δ t
  let ζ : ℝ → ℝ × ℝ → ℝ := fun δ z => η δ z.1 * ψ z.2
  have hlim_int : Tendsto (fun δ => ∫ z in Ω, f z * (φ δ z.1 * ψ z.2)) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo c d, (stripAvgLeft f a h₁ x - stripAvgLeft f a h₂ x) * ψ x)) := by
    have htarget : (∫ x in Ioo c d, (stripAvgLeft f a h₁ x - stripAvgLeft f a h₂ x) * ψ x) =
        ∫ z in Ω, f z *
          ((h₁⁻¹ * (Ioo a (a + h₁)).indicator (fun _ => (1 : ℝ)) z.1 -
            h₂⁻¹ * (Ioo a (a + h₂)).indicator (fun _ => (1 : ℝ)) z.1) * ψ z.2) := by
      have hi1ψ : IntegrableOn (fun x => stripAvgLeft f a h₁ x * ψ x) (Ioo c d) volume :=
        integrableOn_mul_bdd hi1 hψr.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψb x)
      have hi2ψ : IntegrableOn (fun x => stripAvgLeft f a h₂ x * ψ x) (Ioo c d) volume :=
        integrableOn_mul_bdd hi2 hψr.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψb x)
      have hsub_eq : (fun x => (stripAvgLeft f a h₁ x - stripAvgLeft f a h₂ x) * ψ x) =
          fun x => stripAvgLeft f a h₁ x * ψ x - stripAvgLeft f a h₂ x * ψ x := by ext x; ring
      rw [hsub_eq, integral_sub hi1ψ hi2ψ,
        integral_stripAvgLeft_mul hh₁ (by linarith) hf hψr.continuous hψb,
        integral_stripAvgLeft_mul (by linarith) hh₂.le hf hψr.continuous hψb]
      have hIntInd (h : ℝ) (hh : 0 < h) :
          IntegrableOn (fun z : ℝ × ℝ =>
            f z * (h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 * ψ z.2)) Ω volume := by
        have hm : Measurable (fun z : ℝ × ℝ =>
            h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 * ψ z.2) :=
          (measurable_const.mul ((measurable_const.indicator isOpen_Ioo.measurableSet).comp
            measurable_fst)).mul (hψr.continuous.measurable.comp measurable_snd)
        have hbd : ∀ z : ℝ × ℝ,
            ‖h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 * ψ z.2‖ ≤ h⁻¹ := by
          intro z
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh.le)]
          have hi : |(Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1| ≤ 1 := by
            by_cases hz : z.1 ∈ Ioo a (a + h) <;> simp [hz]
          calc
            h⁻¹ * |(Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1| * |ψ z.2|
                ≤ h⁻¹ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh.le))
                  (hψb z.2) (abs_nonneg _) (by positivity)
            _ = h⁻¹ := by ring
        exact integrableOn_mul_bdd hf hm.aestronglyMeasurable (Eventually.of_forall hbd)
      rw [← integral_sub (hIntInd h₁ hh₁) (hIntInd h₂ (by linarith))]
      refine setIntegral_congr_fun hΩ fun z _ => by ring
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (2 * h₁⁻¹ + 2 * h₂⁻¹) * |f z|) ?_ ?_ (hf.abs.const_mul _) ?_
    · refine Eventually.of_forall fun δ => ?_
      have hc : Continuous (fun z : ℝ × ℝ => φ δ z.1 * ψ z.2) :=
        (((continuous_normTrap _ _ _).sub (continuous_normTrap _ _ _)).comp continuous_fst).mul
          (hψr.continuous.comp continuous_snd)
      exact (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < h₁ / 6 by linarith)] with δ hδ
      filter_upwards with z
      have h1 : |normTrap (a + δ) (a + h₁ - δ) δ z.1| ≤ 2 * h₁⁻¹ := by
        simpa [add_sub_cancel_left] using
          normTrap_le_two_div (p := a) (q := a + h₁) hδ.1 (by linarith [hδ.2]) z.1
      have h2 : |normTrap (a + δ) (a + h₂ - δ) δ z.1| ≤ 2 * h₂⁻¹ := by
        simpa [add_sub_cancel_left] using
          normTrap_le_two_div (p := a) (q := a + h₂) hδ.1 (by linarith [hδ.2]) z.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hφ : |φ δ z.1| ≤ 2 * h₁⁻¹ + 2 * h₂⁻¹ := (abs_sub _ _).trans (add_le_add h1 h2)
      have hh₂_pos : 0 < h₂ := by linarith
      calc
        |f z| * (|φ δ z.1| * |ψ z.2|)
            ≤ |f z| * ((2 * h₁⁻¹ + 2 * h₂⁻¹) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hφ (hψb z.2) (abs_nonneg _) (by positivity))
            (abs_nonneg _)
        _ = (2 * h₁⁻¹ + 2 * h₂⁻¹) * |f z| := by ring
    · have hae_ne : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict Ω),
          z.1 ≠ a ∧ z.1 ≠ a + h₁ ∧ z.1 ≠ a + h₂ := by
        have hne (r : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ r := by
          have h0 : volume {z : ℝ × ℝ | z.1 = r} = 0 := by
            have heq : {z : ℝ × ℝ | z.1 = r} = {r} ×ˢ (univ : Set ℝ) := by ext z; simp
            rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
            simp
          exact ae_iff.mpr (by simpa using h0)
        exact ae_restrict_of_ae ((hne a).and ((hne (a + h₁)).and (hne (a + h₂))))
      filter_upwards [hae_ne] with z ⟨hne0, hne1, hne2⟩
      have ht1 := normTrap_tendsto_indicator (p := a) (q := a + h₁) (by linarith) hne0 hne1
      have ht2 := normTrap_tendsto_indicator (p := a) (q := a + h₂) (by linarith) hne0 hne2
      simp only [add_sub_cancel_left] at ht1 ht2
      exact tendsto_const_nhds.mul ((ht1.sub ht2).mul tendsto_const_nhds)
  have hbound_ev : ∀ᶠ δ in 𝓝[>] 0,
      |∫ z in Ω, f z * (φ δ z.1 * ψ z.2)| ≤ μ_t.variation.real (Ioo a (a + h₂) ×ˢ Ioo c d) := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < h₁ / 6 by linarith)] with δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hζr : ContDiff ℝ 1 (ζ δ) :=
      (((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).comp contDiff_fst).mul
        (hψr.comp contDiff_snd)
    have hη_supp : Function.support (η δ) ⊆ Icc (a + δ) (a + h₂ - δ) := by
      intro t ht
      by_contra hnot
      have h0 : η δ t = 0 := by
        rcases not_and_or.mp hnot with hle | hge
        · have ht' : t ≤ a + δ := le_of_not_ge hle
          have s1 := stepTrap_eq_zero_of_le (a := a) (u := a + δ) (v := a + h₁ - δ)
            hδ_pos (by linarith) ht'
          have s2 := stepTrap_eq_zero_of_le (a := a) (u := a + δ) (v := a + h₂ - δ)
            hδ_pos (by linarith) ht'
          simp [η, s1, s2]
        · have ht' : a + h₂ - δ ≤ t := le_of_not_ge hge
          have h1 := stepTrap_eq_one_of_ge hδ_pos (by linarith : a ≤ a + δ)
            (by linarith [hδ.2] : a + δ + 2 * δ < a + h₁ - δ)
            (by linarith [hh₁₂] : a + h₁ - δ ≤ t)
          have h2 := stepTrap_eq_one_of_ge hδ_pos (by linarith : a ≤ a + δ)
            (by linarith [hδ.2, hh₁₂] : a + δ + 2 * δ < a + h₂ - δ) ht'
          simp [η, h1, h2]
      exact ht h0
    have hζ_supp : Function.support (ζ δ) ⊆ Icc (a + δ) (a + h₂ - δ) ×ˢ tsupport ψ := by
      intro z hz
      refine ⟨hη_supp (fun h0 => hz (by simp [ζ, h0])),
        subset_tsupport ψ (fun h0 => hz (by simp [ζ, h0]))⟩
    have hζ_tsupp : tsupport (ζ δ) ⊆ Icc (a + δ) (a + h₂ - δ) ×ˢ tsupport ψ :=
      closure_minimal hζ_supp (isClosed_Icc.prod isClosed_closure)
    have hζc : HasCompactSupport (ζ δ) :=
      (isCompact_Icc.prod hψc).of_isClosed_subset isClosed_closure hζ_tsupp
    have hζs_small : tsupport (ζ δ) ⊆ Ioo a (a + h₂) ×ˢ Ioo c d :=
      hζ_tsupp.trans (prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hψs)
    have hζs : tsupport (ζ δ) ⊆ Ω :=
      hζs_small.trans (prod_mono (Ioo_subset_Ioo_right hh₂.le) subset_rfl)
    have hfderiv : ∀ z : ℝ × ℝ, fderiv ℝ (ζ δ) z (1, 0) = φ δ z.1 * ψ z.2 := by
      intro z
      have hηd : HasDerivAt (η δ) (φ δ z.1) z.1 :=
        (hasDerivAt_stepTrap _ _ _ _ z.1).sub (hasDerivAt_stepTrap _ _ _ _ z.1)
      have h1 : HasDerivAt (fun t => ζ δ (t, z.2)) (φ δ z.1 * ψ z.2) z.1 :=
        hηd.mul_const (ψ z.2)
      have h2 : HasDerivAt (fun t => ζ δ (t, z.2)) (fderiv ℝ (ζ δ) z (1, 0)) z.1 := by
        simpa [Function.comp_def] using
          (hζr.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
            ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
      exact h2.unique h1
    have hibp : (∫ z in Ω, f z * (φ δ z.1 * ψ z.2)) = -jordanIntegral μ_t (ζ δ) := by
      have heq : (fun z => f z * (φ δ z.1 * ψ z.2)) = fun z => f z * fderiv ℝ (ζ δ) z (1, 0) := by
        ext z; rw [hfderiv z]
      rw [heq]
      exact hμ_ibp (ζ δ) hζr hζc hζs
    rw [hibp, abs_neg]
    obtain ⟨hζp, hζn⟩ := integrable_jordan_of_continuous_rect hμ_disj hζr.continuous
    have hbd : ∀ z ∈ Ω, |ζ δ z| ≤ (Ioo a (a + h₂) ×ˢ Ioo c d).indicator (fun _ => (1 : ℝ)) z := by
      intro z _
      by_cases hz : z ∈ Ioo a (a + h₂) ×ˢ Ioo c d
      · simp only [hz, indicator_of_mem]
        have hb1 := stepTrap_bounds hδ_pos (by linarith : a ≤ a + δ)
          (by linarith [hδ.2] : a + δ + 2 * δ < a + h₁ - δ) (t := z.1)
        have hb2 := stepTrap_bounds hδ_pos (by linarith : a ≤ a + δ)
          (by linarith [hδ.2, hh₁₂] : a + δ + 2 * δ < a + h₂ - δ) (t := z.1)
        have hη1 : |η δ z.1| ≤ 1 := by
          dsimp [η]
          rw [abs_le]
          constructor <;> linarith
        dsimp [ζ]
        rw [abs_mul]
        exact (mul_le_mul hη1 (hψb z.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      · have h0 : ζ δ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hζs_small h)
        rw [indicator_of_notMem hz, h0, abs_zero]
    exact (abs_jordanIntegral_le_variation_of_support hΩ hS hμ_disj hζp hζn hbd).trans_eq
      (one_mul _)
  exact le_of_tendsto (hlim_int.abs) hbound_ev

/-- Existence of the `L¹` limit of the left strip averages, i.e. of the left trace. -/
theorem exists_left_strip_avg_limit {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ_t ζ) :
    ∃ f_a : ℝ → ℝ, IntegrableOn f_a (Ioo c d) volume ∧
      Tendsto (fun h : ℝ => ∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x|) (𝓝[>] 0) (𝓝 0) := by
  let ν : Measure ℝ := volume.restrict (Ioo c d)
  let seq : ℕ → Lp ℝ 1 ν := fun n =>
    have hh : 0 < (b - a) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
    have hhb : a + (b - a) / (n + 2 : ℝ) ≤ b := by
      have h1 : (b - a) / (n + 2 : ℝ) ≤ b - a :=
        div_le_self (sub_pos.mpr hab).le (by linarith : (1 : ℝ) ≤ n + 2)
      linarith
    (memLp_one_iff_integrable.mpr (integrableOn_stripAvgLeft hh hhb hf)).toLp _
  have hdist_eq (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₁b : a + h₁ ≤ b) (hh₂ : 0 < h₂) (hh₂b : a + h₂ ≤ b) :
      dist ((memLp_one_iff_integrable.mpr (integrableOn_stripAvgLeft hh₁ hh₁b hf)).toLp _)
        ((memLp_one_iff_integrable.mpr (integrableOn_stripAvgLeft hh₂ hh₂b hf)).toLp _) =
        ∫ x in Ioo c d, |stripAvgLeft f a h₁ x - stripAvgLeft f a h₂ x| := by
    have h1 := integrableOn_stripAvgLeft hh₁ hh₁b hf
    have h2 := integrableOn_stripAvgLeft hh₂ hh₂b hf
    rw [dist_eq_norm, Lp.norm_def]
    have hsub : ((memLp_one_iff_integrable.mpr h1).toLp _ -
        (memLp_one_iff_integrable.mpr h2).toLp _ : Lp ℝ 1 ν) =ᵐ[ν]
        stripAvgLeft f a h₁ - stripAvgLeft f a h₂ := by
      filter_upwards [Lp.coeFn_sub ((memLp_one_iff_integrable.mpr h1).toLp _)
        ((memLp_one_iff_integrable.mpr h2).toLp _),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr h1),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr h2)] with x hx h1x h2x
      rw [hx]
      change ((memLp_one_iff_integrable.mpr h1).toLp _ : ℝ → ℝ) x -
        ((memLp_one_iff_integrable.mpr h2).toLp _ : ℝ → ℝ) x = _
      rw [h1x, h2x]
      rfl
    rw [eLpNorm_congr_ae hsub, eLpNorm_one_eq_lintegral_enorm (h1.sub h2).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm (h1.sub h2).aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr, hr_le⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_variation_strip_left (c := c) (d := d) hab μ_t) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / min r (b - a))
    refine ⟨N, fun m hm n hn => ?_⟩
    let hm_val := (b - a) / (m + 2 : ℝ)
    let hn_val := (b - a) / (n + 2 : ℝ)
    have hhm : 0 < hm_val := div_pos (sub_pos.mpr hab) (by positivity)
    have hhn : 0 < hn_val := div_pos (sub_pos.mpr hab) (by positivity)
    have hhm_lt : a + hm_val < b := by
      have : hm_val < b - a := div_lt_self (sub_pos.mpr hab) (by linarith : (1 : ℝ) < m + 2)
      linarith
    have hhn_lt : a + hn_val < b := by
      have : hn_val < b - a := div_lt_self (sub_pos.mpr hab) (by linarith : (1 : ℝ) < n + 2)
      linarith
    have hlt_r (k : ℕ) (hk : N ≤ k) : (b - a) / (k + 2 : ℝ) < r := by
      have hmin_pos : 0 < min r (b - a) := lt_min hr (sub_pos.mpr hab)
      have h1 : (b - a) / min r (b - a) < (k + 2 : ℝ) := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 := (div_lt_iff₀ hmin_pos).mp h1
      have h3 : (b - a) / (k + 2 : ℝ) < min r (b - a) :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      exact lt_of_lt_of_le h3 (min_le_left _ _)
    rw [hdist_eq hm_val hn_val hhm hhm_lt.le hhn hhn_lt.le]
    rcases lt_trichotomy hm_val hn_val with hlt | heq | hgt
    · calc
        (∫ x in Ioo c d, |stripAvgLeft f a hm_val x - stripAvgLeft f a hn_val x|)
            ≤ μ_t.variation.real (Ioo a (a + hn_val) ×ˢ Ioo c d) :=
          stripAvgLeft_diff_l1_le hcd hhm hlt hhn_lt hf hμ_disj hμ_ibp
        _ < ε := by
          have hd := hr_le hhn (by rw [Real.dist_eq, sub_zero, abs_of_pos hhn]; exact hlt_r n hn)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    · simp [heq, hε]
    · have hsym : (∫ x in Ioo c d, |stripAvgLeft f a hm_val x - stripAvgLeft f a hn_val x|) =
          ∫ x in Ioo c d, |stripAvgLeft f a hn_val x - stripAvgLeft f a hm_val x| := by
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => abs_sub_comm _ _
      rw [hsym]
      calc
        (∫ x in Ioo c d, |stripAvgLeft f a hn_val x - stripAvgLeft f a hm_val x|)
            ≤ μ_t.variation.real (Ioo a (a + hm_val) ×ˢ Ioo c d) :=
          stripAvgLeft_diff_l1_le hcd hhn hgt hhm_lt hf hμ_disj hμ_ibp
        _ < ε := by
          have hd := hr_le hhm (by rw [Real.dist_eq, sub_zero, abs_of_pos hhm]; exact hlt_r m hm)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨(F : ℝ → ℝ), memLp_one_iff_integrable.mp (Lp.memLp F), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hr_le⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_variation_strip_left (c := c) (d := d) hab μ_t)
      (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hab))] with h hh
  have hh_pos : 0 < h := hh.1
  have hh_lt_r : h < r := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_lt_ba : h < b - a := lt_of_lt_of_le hh.2 (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hF (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b - a) / h)
  let N := max N₁ N₂
  let hN_val := (b - a) / (N + 2 : ℝ)
  have hhN_pos : 0 < hN_val := div_pos (sub_pos.mpr hab) (by positivity)
  have hhN_lt_h : hN_val < h := by
    have h1 : (b - a) / h < (N + 2 : ℝ) := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have h2 := (div_lt_iff₀ hh_pos).mp h1
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hdist_F : (∫ x in Ioo c d, |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x|) < ε / 2 := by
    have h1 := integrableOn_stripAvgLeft hhN_pos (by linarith) hf
    have h2 := memLp_one_iff_integrable.mp (Lp.memLp F)
    have hsub : (seq N - F : Lp ℝ 1 ν) =ᵐ[ν] stripAvgLeft f a hN_val - (F : ℝ → ℝ) := by
      filter_upwards [Lp.coeFn_sub (seq N) F,
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr h1)] with x hx h1x
      rw [hx]
      change (seq N : ℝ → ℝ) x - (F : ℝ → ℝ) x = _
      dsimp only [seq]
      rw [h1x]
      rfl
    have hnorm : dist (seq N) F = ∫ x in Ioo c d, |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x| := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hsub,
        eLpNorm_one_eq_lintegral_enorm (h1.sub h2).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_enorm (h1.sub h2).aestronglyMeasurable]
      simp [Real.norm_eq_abs]
    rw [← hnorm]
    exact hN₁ N (le_max_left _ _)
  have hdist_h : (∫ x in Ioo c d, |stripAvgLeft f a hN_val x - stripAvgLeft f a h x|) < ε / 2 := by
    calc
      (∫ x in Ioo c d, |stripAvgLeft f a hN_val x - stripAvgLeft f a h x|)
          ≤ μ_t.variation.real (Ioo a (a + h) ×ˢ Ioo c d) :=
        stripAvgLeft_diff_l1_le hcd hhN_pos hhN_lt_h (by linarith) hf hμ_disj hμ_ibp
      _ < ε / 2 := by
        have hd := hr_le hh_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt_r)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have htri : (∫ x in Ioo c d, |stripAvgLeft f a h x - (F : ℝ → ℝ) x|) ≤
      (∫ x in Ioo c d, |stripAvgLeft f a hN_val x - stripAvgLeft f a h x|) +
      (∫ x in Ioo c d, |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x|) := by
    have h1 := integrableOn_stripAvgLeft hh_pos (by linarith) hf
    have h2 := integrableOn_stripAvgLeft hhN_pos (by linarith) hf
    have h3 := memLp_one_iff_integrable.mp (Lp.memLp F)
    rw [← integral_add (f := fun x => |stripAvgLeft f a hN_val x - stripAvgLeft f a h x|)
      (g := fun x => |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x|)
      (h2.sub h1).abs (h2.sub h3).abs]
    refine setIntegral_mono_on (h1.sub h3).abs ((h2.sub h1).abs.add (h2.sub h3).abs)
      isOpen_Ioo.measurableSet fun x _ => ?_
    calc
      |stripAvgLeft f a h x - (F : ℝ → ℝ) x|
          ≤ |stripAvgLeft f a h x - stripAvgLeft f a hN_val x| +
            |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x| := abs_sub_le _ _ _
      _ = |stripAvgLeft f a hN_val x - stripAvgLeft f a h x| +
            |stripAvgLeft f a hN_val x - (F : ℝ → ℝ) x| := by rw [abs_sub_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-! ### Reflection to the right side `t = b` -/

/-- Average of `f` over the strip `Ioo (b - h) b` in the first coordinate, as a function of the
second. -/
def stripAvgRight (f : ℝ × ℝ → ℝ) (b h : ℝ) : ℝ → ℝ :=
  fun x => h⁻¹ * ∫ t in Ioo (b - h) b, f (t, x)

/-- Existence of the `L¹` limit of the right strip averages, i.e. of the right trace. -/
theorem exists_right_strip_avg_limit {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ_t ζ) :
    ∃ f_b : ℝ → ℝ, IntegrableOn f_b (Ioo c d) volume ∧
      Tendsto (fun h : ℝ => ∫ x in Ioo c d, |stripAvgRight f b h x - f_b x|) (𝓝[>] 0) (𝓝 0) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let Ω' : Set (ℝ × ℝ) := Ioo (-b) (-a) ×ˢ Ioo c d
  have hpre : reflectT ⁻¹' Ω' = Ω := by
    ext ⟨t, x⟩
    simp only [mem_preimage, reflectT_apply, Ω', Ω, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hpre' : reflectT ⁻¹' Ω = Ω' := by
    ext ⟨t, x⟩
    simp only [mem_preimage, reflectT_apply, Ω', Ω, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hmp : MeasurePreserving reflectT (volume.restrict Ω') (volume.restrict Ω) := by
    simpa [hpre'] using measurePreserving_reflectT.restrict_preimage (s := Ω)
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let f' : ℝ × ℝ → ℝ := fun z => f (reflectT z)
  have hf' : IntegrableOn f' Ω' volume :=
    (hmp.integrable_comp_emb reflectTMeas.measurableEmbedding).mpr hf
  let μ' : SignedMeasure (ℝ × ℝ) := -(μ_t.map reflectTMeas)
  have hμ'_disj : ∀ A, MeasurableSet A → Disjoint A Ω' → μ' A = 0 := by
    intro A hA hd
    change -(μ_t.map reflectTMeas A) = 0
    rw [VectorMeasure.map_apply _ reflectTMeas.measurable hA]
    have hd' : Disjoint (reflectT ⁻¹' A) Ω := by
      rw [← hpre]
      exact hd.preimage reflectT
    change -(μ_t (reflectT ⁻¹' A)) = 0
    rw [hμ_disj _ (reflectT.continuous.measurable hA) hd', neg_zero]
  have hμ'_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω' →
      (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ' ζ := by
    intro ζ hζr hζc hζs
    let ζ' : ℝ × ℝ → ℝ := fun z => ζ (reflectT z)
    have hζ'r : ContDiff ℝ 1 ζ' := hζr.comp reflectT.contDiff
    have hζ'c : HasCompactSupport ζ' := hζc.comp_homeomorph reflectT.toHomeomorph
    have hζ's : tsupport ζ' ⊆ Ω := by
      intro z hz
      have hz' : z ∈ reflectT.toHomeomorph ⁻¹' tsupport ζ := by
        rwa [← tsupport_comp_eq_preimage ζ reflectT.toHomeomorph]
      rw [← hpre]
      exact hζs hz'
    have hfd : ∀ z : ℝ × ℝ, fderiv ℝ ζ' z (1, 0) = -fderiv ℝ ζ (reflectT z) (1, 0) := by
      intro z
      have hcomp := ((hζr.differentiable one_ne_zero (reflectT z)).hasFDerivAt.comp z
        (reflectT.hasFDerivAt (x := z))).fderiv
      change fderiv ℝ (ζ ∘ reflectT) z (1, 0) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hv : reflectT (1, 0) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp [reflectT_apply]
      rw [hv, map_neg]
    have hint_eq : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ω, f z * fderiv ℝ ζ' z (1, 0)) := by
      have h1 : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
          ∫ z in Ω, f z * fderiv ℝ ζ (reflectT z) (1, 0) := by
        have hcomp_id :
            (fun z : ℝ × ℝ => f (reflectT z) * fderiv ℝ ζ (reflectT (reflectT z)) (1, 0)) =
            fun z => f' z * fderiv ℝ ζ z (1, 0) := by
          ext ⟨t, x⟩; simp [f', reflectT_apply]
        rw [← hcomp_id]
        exact hmp.integral_comp reflectTMeas.measurableEmbedding
          (fun w => f w * fderiv ℝ ζ (reflectT w) (1, 0))
      rw [h1, ← integral_neg]
      refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => ?_
      rw [hfd z, mul_neg, neg_neg]
    have hζ_i1 : (μ_t.map reflectTMeas).Integrable ζ := by
      rw [integrable_jordan_iff]
      refine integrable_jordan_of_continuous_rect (a := -b) (b := -a) (c := c) (d := d)
        (fun A hA hd => ?_) hζr.continuous
      rw [VectorMeasure.map_apply _ reflectTMeas.measurable hA]
      have hd' : Disjoint (reflectT ⁻¹' A) Ω := by rw [← hpre]; exact hd.preimage reflectT
      change μ_t (reflectT ⁻¹' A) = 0
      exact hμ_disj _ (reflectT.continuous.measurable hA) hd'
    have hζ_i2 : μ_t.Integrable (ζ ∘ reflectTMeas) := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ_disj hζ'r.continuous
    have hζ_in : μ'.Integrable ζ := by
      change (-(μ_t.map reflectTMeas)).Integrable ζ
      rwa [VectorMeasure.Integrable, VectorMeasure.variation_neg]
    rw [hint_eq, hμ_ibp ζ' hζ'r hζ'c hζ's, jordanIntegral_neg _ hζ_in hζ_i1,
      jordanIntegral_map_equiv μ_t reflectTMeas hζ_i1 hζ_i2]
    rfl
  obtain ⟨f_b, hfb_int, hfb_lim⟩ :=
    exists_left_strip_avg_limit (neg_lt_neg hab) hcd hf' hμ'_disj hμ'_ibp
  refine ⟨f_b, hfb_int, ?_⟩
  refine hfb_lim.congr fun h => ?_
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => ?_
  have havg : stripAvgLeft f' (-b) h x = stripAvgRight f b h x := by
    dsimp [stripAvgLeft, stripAvgRight, f', reflectT_apply]
    congr 1
    have hmp1 : MeasurePreserving (fun t : ℝ => -t) (volume.restrict (Ioo (-b) (-b + h)))
        (volume.restrict (Ioo (b - h) b)) := by
      have hpre1 : (fun t : ℝ => -t) ⁻¹' Ioo (b - h) b = Ioo (-b) (-b + h) := by
        ext t; simp only [mem_preimage, mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simpa [hpre1] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (s := Ioo (b - h) b) isOpen_Ioo.measurableSet
    exact hmp1.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => f (t, x))
  rw [havg]

end
end AnalysisBase.BoundedVariation
