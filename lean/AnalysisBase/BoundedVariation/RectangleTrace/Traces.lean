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
import AnalysisBase.BoundedVariation.RectangleTrace.StripAverages
import AnalysisBase.BoundedVariation.RectangleTrace.GaussGreen

/-!
# Existence, uniqueness and `C¹` traces

Third part of `AnalysisBase.BoundedVariation.RectangleTrace`: the coordinate swap to the
`x`-direction, existence of the BV traces and the Gauss–Green formula, uniqueness of the traces,
and the traces of a `C¹` function on the closed rectangle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open RectangleCutoff RectangleCoordinates RectangleTestDuality

noncomputable section

/-! ### Coordinate swap to the `x`-direction -/

private theorem exists_x_traces_green {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) = -jordanIntegral μ_x ζ) :
    ∃ f_c f_d : ℝ → ℝ,
      IntegrableOn f_c (Ioo a b) volume ∧
      IntegrableOn f_d (Ioo a b) volume ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_x.toJordanDecomposition.posPart ∧
        Integrable ζ μ_x.toJordanDecomposition.negPart ∧
        IntervalIntegrable (fun t => f_d t * ζ (t, d) - f_c t * ζ (t, c)) volume a b ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -jordanIntegral μ_x ζ + ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let Ω' : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo a b
  have hpre : swapCLE ⁻¹' Ω' = Ω := by ext ⟨t, x⟩; simp [swapCLE, Ω, Ω', and_comm]
  have hpre' : swapCLE ⁻¹' Ω = Ω' := by ext ⟨x, t⟩; simp [swapCLE, Ω, Ω', and_comm]
  have hmp : MeasurePreserving swapCLE (volume.restrict Ω') (volume.restrict Ω) := by
    simpa [hpre'] using measurePreserving_swapCLE.restrict_preimage (s := Ω)
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let f' : ℝ × ℝ → ℝ := fun z => f (swapCLE z)
  have hf' : IntegrableOn f' Ω' volume :=
    (hmp.integrable_comp_emb swapMeas.measurableEmbedding).mpr hf
  let μ' : SignedMeasure (ℝ × ℝ) := μ_x.map swapMeas
  have hμ'_disj : ∀ A, MeasurableSet A → Disjoint A Ω' → μ' A = 0 := by
    intro A hA hd
    rw [VectorMeasure.map_apply _ swapMeas.measurable hA]
    have hd' : Disjoint (swapCLE ⁻¹' A) Ω := by rw [← hpre]; exact hd.preimage swapCLE
    exact hμ_disj _ (swapCLE.continuous.measurable hA) hd'
  have hμ'_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω' →
      (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ' ζ := by
    intro ζ hζr hζc hζs
    let ζ' : ℝ × ℝ → ℝ := fun z => ζ (swapCLE z)
    have hζ'r : ContDiff ℝ 1 ζ' := hζr.comp swapCLE.contDiff
    have hζ'c : HasCompactSupport ζ' := hζc.comp_homeomorph swapCLE.toHomeomorph
    have hζ's : tsupport ζ' ⊆ Ω := by
      intro z hz
      have hz' : z ∈ swapCLE.toHomeomorph ⁻¹' tsupport ζ := by
        rwa [← tsupport_comp_eq_preimage ζ swapCLE.toHomeomorph]
      rw [← hpre]
      exact hζs hz'
    have hfd : ∀ z : ℝ × ℝ, fderiv ℝ ζ' z (0, 1) = fderiv ℝ ζ (swapCLE z) (1, 0) := by
      intro z
      have hcomp := ((hζr.differentiable one_ne_zero (swapCLE z)).hasFDerivAt.comp z
        (swapCLE.hasFDerivAt (x := z))).fderiv
      change fderiv ℝ (ζ ∘ swapCLE) z (0, 1) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rfl
    have hint_eq : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        ∫ z in Ω, f z * fderiv ℝ ζ' z (0, 1) := by
      have h1 : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
          ∫ z in Ω, f z * fderiv ℝ ζ (swapCLE z) (1, 0) := by
        have hcomp_id : (fun z : ℝ × ℝ => f (swapCLE z) * fderiv ℝ ζ (swapCLE (swapCLE z)) (1, 0)) =
            fun z => f' z * fderiv ℝ ζ z (1, 0) := by
          ext ⟨x, t⟩; simp [f', swapCLE]
        rw [← hcomp_id]
        exact hmp.integral_comp swapMeas.measurableEmbedding
          (fun w => f w * fderiv ℝ ζ (swapCLE w) (1, 0))
      rw [h1]
      exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => by
        rw [hfd z]
    have hζ_i1 : μ'.Integrable ζ := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ'_disj hζr.continuous
    have hζ_i2 : μ_x.Integrable (ζ ∘ swapMeas) := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ_disj hζ'r.continuous
    rw [hint_eq, hμ_ibp ζ' hζ'r hζ'c hζ's, jordanIntegral_map_equiv μ_x swapMeas hζ_i1 hζ_i2]
    rfl
  obtain ⟨f_c, f_d, hfc, hfd, hgreen⟩ := exists_t_traces_green hcd hab hf' hμ'_disj hμ'_ibp
  refine ⟨f_c, f_d, hfc, hfd, fun ζ hζr => ?_⟩
  let ζ' : ℝ × ℝ → ℝ := fun z => ζ (swapCLE z)
  have hζ'r : ContDiff ℝ 1 ζ' := hζr.comp swapCLE.contDiff
  obtain ⟨hi_fdt, _, _, hi_bdry, hgr⟩ := hgreen ζ' hζ'r
  have hfd_eq : ∀ z : ℝ × ℝ, fderiv ℝ ζ' z (1, 0) = fderiv ℝ ζ (swapCLE z) (0, 1) := by
    intro z
    have hcomp := ((hζr.differentiable one_ne_zero (swapCLE z)).hasFDerivAt.comp z
      (swapCLE.hasFDerivAt (x := z))).fderiv
    change fderiv ℝ (ζ ∘ swapCLE) z (1, 0) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rfl
  have hi_fx : IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) Ω volume := by
    rw [IntegrableOn, ← hmp.integrable_comp_emb swapMeas.measurableEmbedding]
    change Integrable (fun z : ℝ × ℝ => f (swapCLE z) * fderiv ℝ ζ (swapCLE z) (0, 1))
      (volume.restrict Ω')
    have heq : (fun z : ℝ × ℝ => f (swapCLE z) * fderiv ℝ ζ (swapCLE z) (0, 1)) =
        fun z => f' z * fderiv ℝ ζ' z (1, 0) := by
      ext z; rw [hfd_eq z]
    rwa [heq]
  obtain ⟨hζp, hζn⟩ := integrable_jordan_of_continuous_rect hμ_disj hζr.continuous
  have hζ_i1 : μ'.Integrable ζ' := by
    rw [integrable_jordan_iff]
    exact integrable_jordan_of_continuous_rect hμ'_disj hζ'r.continuous
  have hζ_i2 : μ_x.Integrable (ζ' ∘ swapMeas) := by
    rw [integrable_jordan_iff]
    have heq : ζ' ∘ swapMeas = ζ := by ext ⟨t, x⟩; rfl
    rw [heq]
    exact ⟨hζp, hζn⟩
  have hj_eq : jordanIntegral μ' ζ' = jordanIntegral μ_x ζ := by
    rw [jordanIntegral_map_equiv μ_x swapMeas hζ_i1 hζ_i2]
    have heq : ζ' ∘ swapMeas = ζ := by ext ⟨t, x⟩; rfl
    rw [heq]
  have hint_eq : (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
      ∫ z in Ω', f' z * fderiv ℝ ζ' z (1, 0) := by
    have heq : (fun z : ℝ × ℝ => f (swapCLE z) * fderiv ℝ ζ (swapCLE z) (0, 1)) =
        fun z => f' z * fderiv ℝ ζ' z (1, 0) := by
      ext z; rw [hfd_eq z]
    rw [← heq]
    exact (hmp.integral_comp swapMeas.measurableEmbedding
      (fun z => f z * fderiv ℝ ζ z (0, 1))).symm
  refine ⟨hi_fx, hζp, hζn, ?_, ?_⟩
  · simpa [ζ', swapCLE] using hi_bdry
  · rw [hint_eq, hgr, hj_eq]
    simp [ζ', swapCLE]

/-! ### Result (1): Existence of BV traces and the Gauss–Green formula on a rectangle -/

/-- **Existence of BV traces and the Gauss–Green formula on a planar rectangle** (Theorem 3.5,
`thm:Gauss--Green-bv`, `main.tex` lines 910–920, and Definition 3.6, lines 924–927 of Almadeh,
Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): for `f` in `MemBV` on an open
rectangle `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) with derivative signed measures `μ_t, μ_x`
vanishing outside `Ω`, there exist integrable traces `f_a, f_b ∈ L¹(Ioo c d)` and
`f_c, f_d ∈ L¹(Ioo a b)` such that for every `ζ : ℝ × ℝ → ℝ` of class `C¹`, all bulk, measure,
and boundary integrands are integrable and the two coordinate Gauss–Green identities hold.
Where the paper cites Evans and Gariepy for general bounded Lipschitz domains, on a rectangle the
four sides are flat coordinate segments and the traces are constructed directly as `L¹` limits of
strip averages. -/
theorem exists_rectangle_bv_traces {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)))
    {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) :
    ∃ f_a f_b f_c f_d : ℝ → ℝ,
      IntegrableOn f_a (Ioo c d) volume ∧
      IntegrableOn f_b (Ioo c d) volume ∧
      IntegrableOn f_c (Ioo a b) volume ∧
      IntegrableOn f_d (Ioo a b) volume ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) (Ioo a b ×ˢ Ioo c d) volume ∧
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_t.toJordanDecomposition.posPart ∧
        Integrable ζ μ_t.toJordanDecomposition.negPart ∧
        Integrable ζ μ_x.toJordanDecomposition.posPart ∧
        Integrable ζ μ_x.toJordanDecomposition.negPart ∧
        IntervalIntegrable (fun x => f_b x * ζ (b, x) - f_a x * ζ (a, x)) volume c d ∧
        IntervalIntegrable (fun t => f_d t * ζ (t, d) - f_c t * ζ (t, c)) volume a b ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
            ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
            ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)) := by
  have hf_int : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume := integrableOn_of_memBV_rect hf
  obtain ⟨f_a, f_b, hfa, hfb, hgt⟩ := exists_t_traces_green hab hcd hf_int hμ_t_disj
    (fun ζ hζr hζc hζs => (hμ_ibp ζ hζr hζc hζs).1)
  obtain ⟨f_c, f_d, hfc, hfd, hgx⟩ := exists_x_traces_green hab hcd hf_int hμ_x_disj
    (fun ζ hζr hζc hζs => (hμ_ibp ζ hζr hζc hζs).2)
  refine ⟨f_a, f_b, f_c, f_d, hfa, hfb, hfc, hfd, fun ζ hζr => ?_⟩
  obtain ⟨hi_t, htp, htn, hib_t, hgr_t⟩ := hgt ζ hζr
  obtain ⟨hi_x, hxp, hxn, hib_x, hgr_x⟩ := hgx ζ hζr
  exact ⟨hi_t, hi_x, htp, htn, hxp, hxn, hib_t, hib_x, hgr_t, hgr_x⟩

/-! ### Result (2): Uniqueness of BV traces on a rectangle up to null sets -/

/-- **Uniqueness of BV traces on a planar rectangle** (Theorem 3.5, `thm:Gauss--Green-bv`,
`main.tex` lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): two quadruples of integrable boundary functions on the four sides of
`Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) satisfying the Gauss–Green identities for the same
`f, μ_t, μ_x` against all `ζ ∈ C¹(ℝ × ℝ)` agree almost everywhere on each side. -/
theorem rectangle_bv_traces_unique {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    {f_a f_b f_c f_d f_a' f_b' f_c' f_d' : ℝ → ℝ}
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hfa' : IntegrableOn f_a' (Ioo c d) volume) (hfb' : IntegrableOn f_b' (Ioo c d) volume)
    (hfc' : IntegrableOn f_c' (Ioo a b) volume) (hfd' : IntegrableOn f_d' (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)))
    (hgreen' : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b' x * ζ (b, x) - f_a' x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d' t * ζ (t, d) - f_c' t * ζ (t, c))) :
    f_a =ᵐ[volume.restrict (Ioo c d)] f_a' ∧
    f_b =ᵐ[volume.restrict (Ioo c d)] f_b' ∧
    f_c =ᵐ[volume.restrict (Ioo a b)] f_c' ∧
    f_d =ᵐ[volume.restrict (Ioo a b)] f_d' := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hdc_ne : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
  have hside_a : f_a =ᵐ[volume.restrict (Ioo c d)] f_a' := by
    apply EventuallyEq.symm
    rw [← sub_ae_eq_zero]
    refine ae_eq_zero_of_c1_pairing_eq_zero hcd (hfa'.sub hfa) fun ψ hψr hψc _ => ?_
    let ζ : ℝ × ℝ → ℝ := fun z => ((b - z.1) / (b - a)) * ψ z.2
    have hζr : ContDiff ℝ 1 ζ :=
      (((contDiff_const.sub contDiff_fst).div_const (b - a)).mul (hψr.comp contDiff_snd))
    have heq := (hgreen ζ hζr).1.symm.trans (hgreen' ζ hζr).1
    have hbdry : (∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) =
        ∫ x in c..d, (f_b' x * ζ (b, x) - f_a' x * ζ (a, x)) := by linarith
    have hζb (x : ℝ) : ζ (b, x) = 0 := by simp [ζ]
    have hζa (x : ℝ) : ζ (a, x) = ψ x := by simp [ζ, div_self hba_ne]
    simp only [hζb, hζa, mul_zero, zero_sub, intervalIntegral.integral_of_le hcd.le,
      integral_Ioc_eq_integral_Ioo, integral_neg] at hbdry
    have h1 : IntegrableOn (fun x => f_a' x * ψ x) (Ioo c d) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfa' hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hC _ (mem_range_self x))
    have h2 : IntegrableOn (fun x => f_a x * ψ x) (Ioo c d) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfa hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hC _ (mem_range_self x))
    have hsub : (fun x => (f_a' - f_a) x * ψ x) = fun x => f_a' x * ψ x - f_a x * ψ x := by
      ext x; simp [sub_mul]
    rw [hsub, integral_sub h1 h2]
    linarith
  have hside_b : f_b =ᵐ[volume.restrict (Ioo c d)] f_b' := by
    apply EventuallyEq.symm
    rw [← sub_ae_eq_zero]
    refine ae_eq_zero_of_c1_pairing_eq_zero hcd (hfb'.sub hfb) fun ψ hψr hψc _ => ?_
    let ζ : ℝ × ℝ → ℝ := fun z => ((z.1 - a) / (b - a)) * ψ z.2
    have hζr : ContDiff ℝ 1 ζ :=
      (((contDiff_fst.sub contDiff_const).div_const (b - a)).mul (hψr.comp contDiff_snd))
    have heq := (hgreen ζ hζr).1.symm.trans (hgreen' ζ hζr).1
    have hbdry : (∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) =
        ∫ x in c..d, (f_b' x * ζ (b, x) - f_a' x * ζ (a, x)) := by linarith
    have hζa (x : ℝ) : ζ (a, x) = 0 := by simp [ζ]
    have hζb (x : ℝ) : ζ (b, x) = ψ x := by simp [ζ, div_self hba_ne]
    simp only [hζa, hζb, mul_zero, sub_zero, intervalIntegral.integral_of_le hcd.le,
      integral_Ioc_eq_integral_Ioo] at hbdry
    have h1 : IntegrableOn (fun x => f_b' x * ψ x) (Ioo c d) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfb' hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hC _ (mem_range_self x))
    have h2 : IntegrableOn (fun x => f_b x * ψ x) (Ioo c d) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfb hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hC _ (mem_range_self x))
    have hsub : (fun x => (f_b' - f_b) x * ψ x) = fun x => f_b' x * ψ x - f_b x * ψ x := by
      ext x; simp [sub_mul]
    rw [hsub, integral_sub h1 h2]
    linarith
  have hside_c : f_c =ᵐ[volume.restrict (Ioo a b)] f_c' := by
    apply EventuallyEq.symm
    rw [← sub_ae_eq_zero]
    refine ae_eq_zero_of_c1_pairing_eq_zero hab (hfc'.sub hfc) fun ψ hψr hψc _ => ?_
    let ζ : ℝ × ℝ → ℝ := fun z => ψ z.1 * ((d - z.2) / (d - c))
    have hζr : ContDiff ℝ 1 ζ :=
      (hψr.comp contDiff_fst).mul ((contDiff_const.sub contDiff_snd).div_const (d - c))
    have heq := (hgreen ζ hζr).2.symm.trans (hgreen' ζ hζr).2
    have hbdry : (∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) =
        ∫ t in a..b, (f_d' t * ζ (t, d) - f_c' t * ζ (t, c)) := by linarith
    have hζd (t : ℝ) : ζ (t, d) = 0 := by simp [ζ]
    have hζc (t : ℝ) : ζ (t, c) = ψ t := by simp [ζ, div_self hdc_ne]
    simp only [hζd, hζc, mul_zero, zero_sub, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_neg] at hbdry
    have h1 : IntegrableOn (fun t => f_c' t * ψ t) (Ioo a b) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfc' hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hC _ (mem_range_self t))
    have h2 : IntegrableOn (fun t => f_c t * ψ t) (Ioo a b) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfc hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hC _ (mem_range_self t))
    have hsub : (fun t => (f_c' - f_c) t * ψ t) = fun t => f_c' t * ψ t - f_c t * ψ t := by
      ext t; simp [sub_mul]
    rw [hsub, integral_sub h1 h2]
    linarith
  have hside_d : f_d =ᵐ[volume.restrict (Ioo a b)] f_d' := by
    apply EventuallyEq.symm
    rw [← sub_ae_eq_zero]
    refine ae_eq_zero_of_c1_pairing_eq_zero hab (hfd'.sub hfd) fun ψ hψr hψc _ => ?_
    let ζ : ℝ × ℝ → ℝ := fun z => ψ z.1 * ((z.2 - c) / (d - c))
    have hζr : ContDiff ℝ 1 ζ :=
      (hψr.comp contDiff_fst).mul ((contDiff_snd.sub contDiff_const).div_const (d - c))
    have heq := (hgreen ζ hζr).2.symm.trans (hgreen' ζ hζr).2
    have hbdry : (∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) =
        ∫ t in a..b, (f_d' t * ζ (t, d) - f_c' t * ζ (t, c)) := by linarith
    have hζc (t : ℝ) : ζ (t, c) = 0 := by simp [ζ]
    have hζd (t : ℝ) : ζ (t, d) = ψ t := by simp [ζ, div_self hdc_ne]
    simp only [hζc, hζd, mul_zero, sub_zero, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] at hbdry
    have h1 : IntegrableOn (fun t => f_d' t * ψ t) (Ioo a b) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfd' hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hC _ (mem_range_self t))
    have h2 : IntegrableOn (fun t => f_d t * ψ t) (Ioo a b) volume := by
      obtain ⟨C, hC⟩ := (hψc.isCompact_range hψr.continuous).isBounded.exists_norm_le
      exact integrableOn_mul_bdd hfd hψr.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hC _ (mem_range_self t))
    have hsub : (fun t => (f_d' - f_d) t * ψ t) = fun t => f_d' t * ψ t - f_d t * ψ t := by
      ext t; simp [sub_mul]
    rw [hsub, integral_sub h1 h2]
    linarith
  exact ⟨hside_a, hside_b, hside_c, hside_d⟩

/-! ### Result (5): Traces of a `C¹` function on the closed rectangle -/

/-- **Traces of a `C¹` function on a closed rectangle** (Theorem 3.5, `thm:Gauss--Green-bv`,
`main.tex` lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): if `f : ℝ × ℝ → ℝ` is of class `C¹` on the closed rectangle `Icc a b ×ˢ Icc c d`
(`a < b`, `c < d`), then `f` belongs to `MemBV` on `Ω = Ioo a b ×ˢ Ioo c d`, its derivative
measures are `(volume.restrict Ω).withDensityᵥ f_t` and `(volume.restrict Ω).withDensityᵥ f_x`,
it satisfies the Gauss–Green identities with its classical boundary values, and any traces
`(f_a, f_b, f_c, f_d)` satisfying the Gauss–Green identities for `f` with derivative measures
vanishing outside `Ω` agree almost everywhere with those boundary values. -/
theorem rectangle_bv_traces_of_contDiffOn {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)) :
    let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
    let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
    let f_t : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (1, 0)
    let f_x : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (0, 1)
    let μ_t₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_t
    let μ_x₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_x
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω) (fun x => f (x 0, x 1)) ∧
    (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t₀.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t₀.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x)) ∧
      (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x₀.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x₀.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c))) ∧
    ∀ (μ_t μ_x : SignedMeasure (ℝ × ℝ)) (f_a f_b f_c f_d : ℝ → ℝ),
      (∀ A, MeasurableSet A → Disjoint A Ω → μ_t A = 0 ∧ μ_x A = 0) →
      IntegrableOn f_a (Ioo c d) volume → IntegrableOn f_b (Ioo c d) volume →
      IntegrableOn f_c (Ioo a b) volume → IntegrableOn f_d (Ioo a b) volume →
      (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
            ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
        (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
            ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) →
      f_a =ᵐ[volume.restrict (Ioo c d)] (fun x => f (a, x)) ∧
      f_b =ᵐ[volume.restrict (Ioo c d)] (fun x => f (b, x)) ∧
      f_c =ᵐ[volume.restrict (Ioo a b)] (fun t => f (t, c)) ∧
      f_d =ᵐ[volume.restrict (Ioo a b)] (fun t => f (t, d)) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  let f_t : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (1, 0)
  let f_x : ℝ × ℝ → ℝ := fun z => fderivWithin ℝ f K z (0, 1)
  let μ_t₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_t
  let μ_x₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_x
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hΩ_sub : Ω ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hK_ud : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  have hf_cont : ContinuousOn f K := hf.continuousOn
  have hfd_cont : ContinuousOn (fderivWithin ℝ f K) K := hf.continuousOn_fderivWithin hK_ud le_rfl
  have hft_cont : ContinuousOn f_t K := hfd_cont.clm_apply continuousOn_const
  have hfx_cont : ContinuousOn f_x K := hfd_cont.clm_apply continuousOn_const
  have hf_int : IntegrableOn f Ω volume :=
    (hf_cont.integrableOn_compact hK_comp).mono_set hΩ_sub
  have hft_int : IntegrableOn f_t Ω volume :=
    (hft_cont.integrableOn_compact hK_comp).mono_set hΩ_sub
  have hfx_int : IntegrableOn f_x Ω volume :=
    (hfx_cont.integrableOn_compact hK_comp).mono_set hΩ_sub
  -- Classical integration by parts on `Ω` for any `ζ ∈ C¹(ℝ × ℝ)`
  have hclass_t (ζ : ℝ × ℝ → ℝ) (hζr : ContDiff ℝ 1 ζ) :
      (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ω, ζ z * f_t z) + ∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x)) := by
    have hdt_c : Continuous (fun z : ℝ × ℝ => fderiv ℝ ζ z (1, 0)) :=
      (hζr.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg_cont : ContinuousOn (fun z : ℝ × ℝ => f_t z * ζ z + f z * fderiv ℝ ζ z (1, 0)) K :=
      (hft_cont.mul hζr.continuous.continuousOn).add (hf_cont.mul hdt_c.continuousOn)
    have hg_int : IntegrableOn (fun z => f_t z * ζ z + f z * fderiv ℝ ζ z (1, 0)) Ω volume :=
      (hg_cont.integrableOn_compact hK_comp).mono_set hΩ_sub
    have hslice (x : ℝ) (hx : x ∈ Ioo c d) :
        (∫ t in Ioo a b, (f_t (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (1, 0))) =
          f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
      have hcont_x : ContinuousOn (fun t => f (t, x) * ζ (t, x)) (Icc a b) :=
        (hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨ht, ⟨hx.1.le, hx.2.le⟩⟩)).mul
          (hζr.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hderiv_x : ∀ t ∈ Ioo a b, HasDerivAt (fun s => f (s, x) * ζ (s, x))
          (f_t (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (1, 0)) t := by
        intro t ht
        have hmemΩ : (t, x) ∈ Ω := ⟨ht, hx⟩
        have hK_nhds : K ∈ 𝓝 (t, x) :=
          Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmemΩ) hΩ_sub
        have hdf : HasFDerivAt f (fderivWithin ℝ f K (t, x)) (t, x) :=
          ((hf.differentiableOn one_ne_zero (t, x)
            (hΩ_sub hmemΩ)).hasFDerivWithinAt).hasFDerivAt hK_nhds
        have hd1 : HasDerivAt (fun s => f (s, x)) (f_t (t, x)) t :=
          hdf.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
        have hd2 : HasDerivAt (fun s => ζ (s, x)) (fderiv ℝ ζ (t, x) (1, 0)) t :=
          (hζr.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
        exact hd1.mul hd2
      have hint_x : IntervalIntegrable
          (fun t => f_t (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (1, 0)) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
        exact (hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨ht, ⟨hx.1.le, hx.2.le⟩⟩)).integrableOn_compact isCompact_Icc
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_x hderiv_x hint_x
    have hsum : (∫ z in Ω, (f_t z * ζ z + f z * fderiv ℝ ζ z (1, 0))) =
        ∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x)) := by
      have hfub : (∫ z in Ω, (f_t z * ζ z + f z * fderiv ℝ ζ z (1, 0))) =
          ∫ x in Ioo c d, ∫ t in Ioo a b,
            (f_t (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (1, 0)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_int
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact integral_prod_symm _ hg_int
      rw [hfub, intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet hslice
    have hi1 : IntegrableOn (fun z => f_t z * ζ z) Ω volume :=
      ((hft_cont.mul hζr.continuous.continuousOn).integrableOn_compact hK_comp).mono_set hΩ_sub
    have hi2 : IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) Ω volume :=
      ((hf_cont.mul hdt_c.continuousOn).integrableOn_compact hK_comp).mono_set hΩ_sub
    rw [integral_add hi1 hi2] at hsum
    have hcomm : (∫ z in Ω, f_t z * ζ z) = ∫ z in Ω, ζ z * f_t z :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    linarith
  have hclass_x (ζ : ℝ × ℝ → ℝ) (hζr : ContDiff ℝ 1 ζ) :
      (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
        -(∫ z in Ω, ζ z * f_x z) + ∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c)) := by
    have hdx_c : Continuous (fun z : ℝ × ℝ => fderiv ℝ ζ z (0, 1)) :=
      (hζr.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hg_cont : ContinuousOn (fun z : ℝ × ℝ => f_x z * ζ z + f z * fderiv ℝ ζ z (0, 1)) K :=
      (hfx_cont.mul hζr.continuous.continuousOn).add (hf_cont.mul hdx_c.continuousOn)
    have hg_int : IntegrableOn (fun z => f_x z * ζ z + f z * fderiv ℝ ζ z (0, 1)) Ω volume :=
      (hg_cont.integrableOn_compact hK_comp).mono_set hΩ_sub
    have hslice (t : ℝ) (ht : t ∈ Ioo a b) :
        (∫ x in Ioo c d, (f_x (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (0, 1))) =
          f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le]
      have hcont_t : ContinuousOn (fun x => f (t, x) * ζ (t, x)) (Icc c d) :=
        (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨⟨ht.1.le, ht.2.le⟩, hx⟩)).mul
          (hζr.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hderiv_t : ∀ x ∈ Ioo c d, HasDerivAt (fun y => f (t, y) * ζ (t, y))
          (f_x (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (0, 1)) x := by
        intro x hx
        have hmemΩ : (t, x) ∈ Ω := ⟨ht, hx⟩
        have hK_nhds : K ∈ 𝓝 (t, x) :=
          Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmemΩ) hΩ_sub
        have hdf : HasFDerivAt f (fderivWithin ℝ f K (t, x)) (t, x) :=
          ((hf.differentiableOn one_ne_zero (t, x)
            (hΩ_sub hmemΩ)).hasFDerivWithinAt).hasFDerivAt hK_nhds
        have hd1 : HasDerivAt (fun y => f (t, y)) (f_x (t, x)) x :=
          hdf.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
        have hd2 : HasDerivAt (fun y => ζ (t, y)) (fderiv ℝ ζ (t, x) (0, 1)) x :=
          (hζr.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
        exact hd1.mul hd2
      have hint_t : IntervalIntegrable
          (fun x => f_x (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (0, 1)) volume c d := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le]
        exact (hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx => ⟨⟨ht.1.le, ht.2.le⟩, hx⟩)).integrableOn_compact isCompact_Icc
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hcont_t hderiv_t hint_t
    have hsum : (∫ z in Ω, (f_x z * ζ z + f z * fderiv ℝ ζ z (0, 1))) =
        ∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c)) := by
      have hfub : (∫ z in Ω, (f_x z * ζ z + f z * fderiv ℝ ζ z (0, 1))) =
          ∫ t in Ioo a b, ∫ x in Ioo c d,
            (f_x (t, x) * ζ (t, x) + f (t, x) * fderiv ℝ ζ (t, x) (0, 1)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_int
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact integral_prod _ hg_int
      rw [hfub, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet hslice
    have hi1 : IntegrableOn (fun z => f_x z * ζ z) Ω volume :=
      ((hfx_cont.mul hζr.continuous.continuousOn).integrableOn_compact hK_comp).mono_set hΩ_sub
    have hi2 : IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) Ω volume :=
      ((hf_cont.mul hdx_c.continuousOn).integrableOn_compact hK_comp).mono_set hΩ_sub
    rw [integral_add hi1 hi2] at hsum
    have hcomm : (∫ z in Ω, f_x z * ζ z) = ∫ z in Ω, ζ z * f_x z :=
      setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => mul_comm _ _
    linarith
  -- Apply `rectangle_bv_derivatives_of_weakDeriv` from `RectangleDerivative.lean`
  have hwd := rectangle_bv_derivatives_of_weakDeriv hf_int hft_int hfx_int
    (fun ζ hζr _ hζs => by
      have h := hclass_t ζ hζr
      have hbdry0 : (∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x _ => by
          have hb0 : ζ (b, x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl b (hζs hm).1.2
          have ha0 : ζ (a, x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl a (hζs hm).1.1
          simp [hb0, ha0]), intervalIntegral.integral_zero]
      rw [hbdry0, add_zero] at h
      rw [h]
      congr 1
      exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
        fun z _ => mul_comm _ _)
    (fun ζ hζr _ hζs => by
      have h := hclass_x ζ hζr
      have hbdry0 : (∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t _ => by
          have hd0 : ζ (t, d) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl d (hζs hm).2.2
          have hc0 : ζ (t, c) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl c (hζs hm).2.1
          simp [hd0, hc0]), intervalIntegral.integral_zero]
      rw [hbdry0, add_zero] at h
      rw [h]
      congr 1
      exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
        fun z _ => mul_comm _ _)
  -- Cut off any `ζ ∈ C¹` outside `K` to evaluate `jordanIntegral μ_t₀ ζ` and
  -- `jordanIntegral μ_x₀ ζ`
  obtain ⟨χ, hχc, hχ_cont, hχK⟩ : ∃ χ : ℝ × ℝ → ℝ, HasCompactSupport χ ∧ Continuous χ ∧
      ∀ z ∈ K, χ z = 1 := by
    obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK_comp
    obtain ⟨V, hVo, hKV, hVW⟩ := hK_comp.exists_isOpen_closure_subset (hWo.mem_nhdsSet.mpr hKW)
    obtain ⟨χ, hχr, _, hχs, hχ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := 1) hVo hK_comp.isClosed hKV
    refine ⟨χ, ?_, hχr.continuous, fun z hz => (hχ1 z).mp hz⟩
    change IsCompact (closure (Function.support χ))
    rw [hχs]
    exact hWc.of_isClosed_subset isClosed_closure (hVW.trans subset_closure)
  have hgreen₀ (ζ : ℝ × ℝ → ℝ) (hζr : ContDiff ℝ 1 ζ) :
      (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ_t₀ ζ + ∫ x in c..d, (f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x)) ∧
      (∫ z in Ω, f z * fderiv ℝ ζ z (0, 1)) =
        -jordanIntegral μ_x₀ ζ + ∫ t in a..b, (f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c)) := by
    let ζc : ℝ × ℝ → ℝ := fun z => χ z * ζ z
    have hζc_cont : Continuous ζc := hχ_cont.mul hζr.continuous
    have hζc_comp : HasCompactSupport ζc := hχc.mul_right
    have hj_t := (hwd.2.2.2.2.2.1 ζc hζc_cont hζc_comp).2.2.2.2.2.2.1
    have hj_x := (hwd.2.2.2.2.2.1 ζc hζc_cont hζc_comp).2.2.2.2.2.2.2
    have hdisj_t : ∀ A, MeasurableSet A → Disjoint A Ω → μ_t₀ A = 0 :=
      fun A hA hd => (hwd.2.2.2.2.1 A hA hd).1
    have hdisj_x : ∀ A, MeasurableSet A → Disjoint A Ω → μ_x₀ A = 0 :=
      fun A hA hd => (hwd.2.2.2.2.1 A hA hd).2
    have hΩm : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    obtain ⟨htp_ae, htn_ae⟩ := ae_mem_jordan hΩm hdisj_t
    obtain ⟨hxp_ae, hxn_ae⟩ := ae_mem_jordan hΩm hdisj_x
    have hj_teq : jordanIntegral μ_t₀ ζ = ∫ z in Ω, ζ z * f_t z := by
      have h1 : jordanIntegral μ_t₀ ζ = jordanIntegral μ_t₀ ζc := by
        unfold jordanIntegral
        congr 1
        · exact integral_congr_ae (htp_ae.mono fun z hz => by simp [ζc, hχK z (hΩ_sub hz)])
        · exact integral_congr_ae (htn_ae.mono fun z hz => by simp [ζc, hχK z (hΩ_sub hz)])
      rw [h1]
      change (∫ z, ζc z ∂μ_t₀.toJordanDecomposition.posPart) -
          ∫ z, ζc z ∂μ_t₀.toJordanDecomposition.negPart = _
      rw [hj_t]
      exact setIntegral_congr_fun hΩm fun z hz => by simp [ζc, hχK z (hΩ_sub hz)]
    have hj_xeq : jordanIntegral μ_x₀ ζ = ∫ z in Ω, ζ z * f_x z := by
      have h1 : jordanIntegral μ_x₀ ζ = jordanIntegral μ_x₀ ζc := by
        unfold jordanIntegral
        congr 1
        · exact integral_congr_ae (hxp_ae.mono fun z hz => by simp [ζc, hχK z (hΩ_sub hz)])
        · exact integral_congr_ae (hxn_ae.mono fun z hz => by simp [ζc, hχK z (hΩ_sub hz)])
      rw [h1]
      change (∫ z, ζc z ∂μ_x₀.toJordanDecomposition.posPart) -
          ∫ z, ζc z ∂μ_x₀.toJordanDecomposition.negPart = _
      rw [hj_x]
      exact setIntegral_congr_fun hΩm fun z hz => by simp [ζc, hχK z (hΩ_sub hz)]
    exact ⟨by rw [hj_teq]; exact hclass_t ζ hζr, by rw [hj_xeq]; exact hclass_x ζ hζr⟩
  refine ⟨hwd.1, hgreen₀, fun μ_t μ_x f_a f_b f_c f_d hμ_disj hfa hfb hfc hfd hgreen => ?_⟩
  have hμ_eq : μ_t = μ_t₀ ∧ μ_x = μ_x₀ := by
    refine hwd.2.2.2.2.2.2 μ_t μ_x hμ_disj fun ζ hζr _ hζs => ?_
    obtain ⟨hgt, hgx⟩ := hgreen ζ hζr
    have hbt : (∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x _ => by
        have hb0 : ζ (b, x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl b (hζs hm).1.2
        have ha0 : ζ (a, x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl a (hζs hm).1.1
        simp [hb0, ha0]), intervalIntegral.integral_zero]
    have hbx : (∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t _ => by
        have hd0 : ζ (t, d) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl d (hζs hm).2.2
        have hc0 : ζ (t, c) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => lt_irrefl c (hζs hm).2.1
        simp [hd0, hc0]), intervalIntegral.integral_zero]
    rw [hbt, add_zero] at hgt
    rw [hbx, add_zero] at hgx
    exact ⟨hgt, hgx⟩
  obtain ⟨rfl, rfl⟩ := hμ_eq
  have hi_a : IntegrableOn (fun x => f (a, x)) (Ioo c d) volume :=
    ((hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨⟨le_rfl, hab.le⟩, hx⟩)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hi_b : IntegrableOn (fun x => f (b, x)) (Ioo c d) volume :=
    ((hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨⟨hab.le, le_rfl⟩, hx⟩)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hi_c : IntegrableOn (fun t => f (t, c)) (Ioo a b) volume :=
    ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, ⟨le_rfl, hcd.le⟩⟩)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hi_d : IntegrableOn (fun t => f (t, d)) (Ioo a b) volume :=
    ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => ⟨ht, ⟨hcd.le, le_rfl⟩⟩)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  exact rectangle_bv_traces_unique hab hcd hfa hfb hfc hfd hi_a hi_b hi_c hi_d hgreen hgreen₀

end
end AnalysisBase.BoundedVariation
