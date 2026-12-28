/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib
import AnalysisBase.Sobolev.SobolevLinesPrimitive

/-!
# Coordinate-line charts and fibrewise primitives for the Sobolev line characterization

Helper results for `AnalysisBase.Sobolev.SobolevLines`, split off from it: the measure-preserving
chart `ℝ × ℝᵐ ≃ᵐ ℝᵐ⁺¹` along a coordinate axis, fibrewise primitives of locally integrable
functions on `ℝ × ℝᵐ`, and the lemma that a function with vanishing weak derivative in the first
variable equals its fibre average almost everywhere. They live in the nested namespace
`AnalysisBase.Sobolev.SobolevLines`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.Sobolev.SobolevLines

noncomputable section

/-! ### Coordinate-line chart and Theorem 4.21 -/

/-- The Euclidean space `ℝⁿ`, as `EuclideanSpace ℝ (Fin n)`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The measurable chart `ℝ × ℝᵐ ≃ᵐ ℝᵐ⁺¹` that inserts a coordinate at index `i`, so that lines
parallel to the `i`-th axis become horizontal fibres. -/
def lineChart {m : ℕ} (i : Fin (m + 1)) : (ℝ × (Fin m → ℝ)) ≃ᵐ E (m + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))

/-- Evaluation of the line chart: it inserts the first coordinate at position `i`. -/
lemma lineChart_apply {m : ℕ} (i : Fin (m + 1)) (z : ℝ × (Fin m → ℝ)) :
    lineChart i z = WithLp.toLp 2 (i.insertNth z.1 z.2) := rfl

/-- The inverse line chart reads off the `i`-th coordinate and removes it. -/
lemma lineChart_symm_apply {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    (lineChart i).symm x = (x i, i.removeNth (WithLp.ofLp x)) := rfl

/-- The point `lineChart i (t, y)` is the base point `lineChart i (0, y)` shifted by `t` along the
`i`-th axis. -/
lemma lineChart_eq_add_smul_single {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    lineChart i (t, y) =
      lineChart i (0, y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) := by
    funext j
    refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [lineChart_apply, hpi]

/-- Shifting `lineChart i (t, y)` by `s` along the `i`-th axis gives `lineChart i (t + s, y)`. -/
lemma lineChart_add_smul_single {m : ℕ} (i : Fin (m + 1)) (t s : ℝ) (y : Fin m → ℝ) :
    lineChart i (t, y) + s • EuclideanSpace.single i (1 : ℝ) =
      lineChart i (t + s, y) := by
  rw [lineChart_eq_add_smul_single i t y, lineChart_eq_add_smul_single i (t + s) y,
    add_assoc, add_smul]

/-- Under the inverse line chart, a shift by `s` along the `i`-th axis adds `s` to the first
coordinate and fixes the rest. -/
lemma lineChart_symm_add_smul_single {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) (s : ℝ) :
    (lineChart i).symm (x + s • EuclideanSpace.single i (1 : ℝ)) =
      (x i + s, ((lineChart i).symm x).2) := by
  have hx : x = lineChart i ((lineChart i).symm x) := ((lineChart i).apply_symm_apply x).symm
  conv_lhs => rw [hx]
  rw [lineChart_add_smul_single, MeasurableEquiv.symm_apply_apply]
  rfl

/-- The line chart is measure preserving from the product of Lebesgue measures to Lebesgue measure
on `ℝᵐ⁺¹`. -/
lemma measurePreserving_lineChart {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (lineChart i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp h1

/-- The inverse line chart is measure preserving from Lebesgue measure on `ℝᵐ⁺¹` to the product of
Lebesgue measures. -/
lemma measurePreserving_lineChart_symm {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (lineChart i).symm volume (volume.prod volume) :=
  (measurePreserving_lineChart i).symm

/-- The inverse line chart is `C^k` for every `k`, being a continuous linear map. -/
lemma contDiff_lineChart_symm {m : ℕ} (i : Fin (m + 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (lineChart i).symm := by
  have h0 : ContDiff ℝ k (WithLp.ofLp : E (m + 1) → (Fin (m + 1) → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).contDiff
  refine ContDiff.prodMk ((contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) i).comp h0) ?_
  exact contDiff_pi.mpr fun j =>
    (contDiff_apply ℝ (fun _ : Fin (m + 1) => ℝ) (i.succAbove j)).comp h0

/-- The line chart is `C^k` for every `k`, being a continuous linear map. -/
lemma contDiff_lineChart {m : ℕ} (i : Fin (m + 1)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (lineChart i) := by
  have h0 : ContDiff ℝ k (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → E (m + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm.contDiff
  refine h0.comp (contDiff_pi.mpr fun j => ?_)
  refine Fin.succAboveCases i ?_ (fun r => ?_) j
  · change ContDiff ℝ k (fun z : ℝ × (Fin m → ℝ) => i.insertNth (α := fun _ => ℝ) z.1 z.2 i)
    simp only [Fin.insertNth_apply_same]
    exact contDiff_fst
  · change ContDiff ℝ k
      (fun z : ℝ × (Fin m → ℝ) => i.insertNth (α := fun _ => ℝ) z.1 z.2 (i.succAbove r))
    simp only [Fin.insertNth_apply_succAbove]
    exact (contDiff_apply ℝ (fun _ : Fin m => ℝ) r).comp contDiff_snd

/-- The line chart as a homeomorphism `ℝ × ℝᵐ ≃ₜ ℝᵐ⁺¹`. -/
def lineHomeomorph {m : ℕ} (i : Fin (m + 1)) : (ℝ × (Fin m → ℝ)) ≃ₜ E (m + 1) where
  toEquiv := (lineChart i).toEquiv
  continuous_toFun := (contDiff_lineChart i (k := 0)).continuous
  continuous_invFun := (contDiff_lineChart_symm i (k := 0)).continuous

/-- For `φ ∈ C¹`, `s ↦ φ(x + s eᵢ)` has derivative `∂ᵢφ(x + t eᵢ)` at `t`. -/
lemma hasDerivAt_comp_add_smul_single {n : ℕ} (i : Fin n)
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ φ (x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ)) |>.const_add x
  exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl

/-- Composition of a locally integrable function on `ℝᵐ⁺¹` with the line chart is locally integrable
for the product of Lebesgue measures. -/
lemma locallyIntegrable_comp_lineChart {m : ℕ} (i : Fin (m + 1))
    {f : E (m + 1) → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (f ∘ lineChart i) (volume.prod volume) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact (lineChart i '' K) := hK.image (lineHomeomorph i).continuous
  have hint := ((measurePreserving_lineChart i).integrableOn_comp_preimage
    (lineChart i).measurableEmbedding).mpr (hf.integrableOn_isCompact hK')
  rwa [(lineChart i).injective.preimage_image K] at hint

/-- A locally integrable function on `ℝ × ℝᵐ` has, for almost every `y`, a locally integrable fibre
`s ↦ g (s, y)`. -/
lemma ae_locallyIntegrable_fiber {m : ℕ}
    {g : ℝ × (Fin m → ℝ) → ℝ} (hg : LocallyIntegrable g (volume.prod volume)) :
    ∀ᵐ y : Fin m → ℝ ∂volume, LocallyIntegrable (fun s => g (s, y)) volume := by
  have h_box : ∀ k l : ℕ, ∀ᵐ y : Fin m → ℝ ∂volume,
      y ∈ closedBall (0 : Fin m → ℝ) l →
        IntegrableOn (fun s => g (s, y)) (Icc (-(k : ℝ)) k) volume := by
    intro k l
    have h_int : Integrable g
        (((volume : Measure ℝ).restrict (Icc (-(k : ℝ)) k)).prod
          ((volume : Measure (Fin m → ℝ)).restrict (closedBall 0 l))) := by
      rw [Measure.prod_restrict]
      exact hg.integrableOn_isCompact (isCompact_Icc.prod (isCompact_closedBall 0 l))
    exact (ae_restrict_iff' measurableSet_closedBall).mp h_int.prod_left_ae
  simp_rw [← ae_all_iff] at h_box
  filter_upwards [h_box] with y hy
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, _, hR_sub⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨k, hk⟩ := exists_nat_ge R
  obtain ⟨l, hl⟩ := exists_nat_ge ‖y‖
  have hy_ball : y ∈ closedBall (0 : Fin m → ℝ) l := by simp [hl]
  have hK_sub : K ⊆ Icc (-(k : ℝ)) k := by
    intro s hs
    have hs_ball := hR_sub hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs_ball
    exact ⟨by linarith, by linarith⟩
  exact (hy k l hy_ball).mono_set hK_sub

/-- The fibrewise primitive `(s, y) ↦ ∫₀ˢ g(r, y) dr` of a function `g` on `ℝ × ℝᵐ` in the first
variable. -/
def prodPrimitive {m : ℕ} (g : ℝ × (Fin m → ℝ) → ℝ) (z : ℝ × (Fin m → ℝ)) : ℝ :=
  primitive1D (fun s => g (s, z.2)) z.1

/-- The fibrewise primitive of a locally integrable function is integrable on every box `[-R, R] ×
B̄(0, R)`. -/
lemma integrable_prodPrimitive_box {m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ × (Fin m → ℝ) → ℝ} (hg : LocallyIntegrable g (volume.prod volume)) :
    Integrable (prodPrimitive g)
      (((volume : Measure ℝ).restrict (Icc (-R) R)).prod
        ((volume : Measure (Fin m → ℝ)).restrict (closedBall 0 R))) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  let μ₂ : Measure (Fin m → ℝ) := (volume : Measure (Fin m → ℝ)).restrict (closedBall 0 R)
  let μ : Measure (ℝ × (Fin m → ℝ)) := μ₁.prod μ₂
  have hgR : Integrable g μ := by
    change Integrable g (μ₁.prod μ₂)
    rw [Measure.prod_restrict]
    exact hg.integrableOn_isCompact (isCompact_Icc.prod (isCompact_closedBall 0 R))
  have hqmp : QuasiMeasurePreserving
      (fun p : ℝ × (ℝ × (Fin m → ℝ)) => (p.1, p.2.2)) (μ₁.prod μ) μ :=
    (MeasurePreserving.id μ₁).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd
  have hg_meas : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × (Fin m → ℝ)) => g (p.1, p.2.2)) (μ₁.prod μ) :=
    hgR.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  let Spos : Set (ℝ × (ℝ × (Fin m → ℝ))) := {p | p.1 ∈ Ioc 0 p.2.1}
  let Sneg : Set (ℝ × (ℝ × (Fin m → ℝ))) := {p | p.1 ∈ Ioc p.2.1 0}
  have hSpos : MeasurableSet Spos :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
  have hSneg : MeasurableSet Sneg :=
    (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have h_pos_meas : AEStronglyMeasurable
      (fun z : ℝ × (Fin m → ℝ) =>
        ∫ s, Spos.indicator (fun p => g (p.1, p.2.2)) (s, z) ∂μ₁) μ :=
    (hg_meas.indicator hSpos).prod_swap.integral_prod_right'
  have h_neg_meas : AEStronglyMeasurable
      (fun z : ℝ × (Fin m → ℝ) =>
        ∫ s, Sneg.indicator (fun p => -g (p.1, p.2.2)) (s, z) ∂μ₁) μ :=
    (hg_meas.neg.indicator hSneg).prod_swap.integral_prod_right'
  have ht_ae : ∀ᵐ z ∂μ, z.1 ∈ Icc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hP_meas : AEStronglyMeasurable (prodPrimitive g) μ := by
    refine (h_pos_meas.add h_neg_meas).congr ?_
    filter_upwards [ht_ae] with z hz
    change (∫ s, (Ioc 0 z.1).indicator (fun s => g (s, z.2)) s ∂μ₁) +
        (∫ s, (Ioc z.1 0).indicator (fun s => -g (s, z.2)) s ∂μ₁) =
      ∫ s in (0 : ℝ)..z.1, g (s, z.2)
    dsimp only [μ₁]
    rcases le_or_gt 0 z.1 with hz0 | hz0
    · have h_empty : Ioc z.1 0 = ∅ := Ioc_eq_empty (not_lt.mpr hz0)
      have h_sub : Ioc 0 z.1 ⊆ Icc (-R) R := fun s hs => ⟨by linarith [hs.1], hs.2.trans hz.2⟩
      rw [h_empty, indicator_empty, integral_zero, add_zero,
        integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left h_sub, intervalIntegral.integral_of_le hz0]
    · have h_empty : Ioc 0 z.1 = ∅ := Ioc_eq_empty (not_lt.mpr hz0.le)
      have h_sub : Ioc z.1 0 ⊆ Icc (-R) R := fun s hs => ⟨hz.1.trans hs.1.le, by linarith [hs.2]⟩
      rw [h_empty, indicator_empty, integral_zero, zero_add,
        integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left h_sub, integral_neg, intervalIntegral.integral_of_ge hz0.le]
  have h_bound : Integrable (fun z : ℝ × (Fin m → ℝ) => ∫ s, ‖g (s, z.2)‖ ∂μ₁) μ :=
    hgR.norm.integral_prod_right.comp_snd μ₁
  refine Integrable.mono' h_bound hP_meas ?_
  have hy_ae : ∀ᵐ z ∂μ, Integrable (fun s => g (s, z.2)) μ₁ :=
    Measure.quasiMeasurePreserving_snd.ae hgR.prod_left_ae
  filter_upwards [ht_ae, hy_ae] with z hz hgy
  dsimp only [prodPrimitive, primitive1D, μ₁]
  have h_uIoc : uIoc 0 z.1 ⊆ Icc (-R) R :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hz)
  calc
    ‖∫ s in (0 : ℝ)..z.1, g (s, z.2)‖ ≤ ∫ s in uIoc 0 z.1, ‖g (s, z.2)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in Icc (-R) R, ‖g (s, z.2)‖ :=
      setIntegral_mono_set hgy.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall h_uIoc)

/-- The fibrewise primitive of a locally integrable function on `ℝ × ℝᵐ` is locally integrable. -/
lemma locallyIntegrable_prodPrimitive {m : ℕ}
    {g : ℝ × (Fin m → ℝ) → ℝ} (hg : LocallyIntegrable g (volume.prod volume)) :
    LocallyIntegrable (prodPrimitive g) (volume.prod volume) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := (hK.image continuous_fst).isBounded.subset_ball_lt 0 0
  obtain ⟨R₂, _, hR₂⟩ := (hK.image continuous_snd).isBounded.subset_ball_lt 0 0
  let R := max R₁ R₂
  have hR_nonneg : 0 ≤ R := le_trans hR₁_pos.le (le_max_left R₁ R₂)
  have hK_sub : K ⊆ Icc (-R) R ×ˢ closedBall (0 : Fin m → ℝ) R := by
    intro z hz
    have hz1 := hR₁ (mem_image_of_mem Prod.fst hz)
    have hz2 := hR₂ (mem_image_of_mem Prod.snd hz)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz1
    rw [Metric.mem_ball, dist_zero_right] at hz2
    refine ⟨⟨by linarith [le_max_left R₁ R₂], by linarith [le_max_left R₁ R₂]⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz2.le.trans (le_max_right R₁ R₂)
  have h_box : IntegrableOn (prodPrimitive g) (Icc (-R) R ×ˢ closedBall 0 R)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact integrable_prodPrimitive_box hR_nonneg hg
  exact h_box.mono_set hK_sub

/-- A translate `s ↦ f (x₀ + s)` of a locally integrable function on `ℝ` is locally integrable. -/
lemma locallyIntegrable_comp_add_left {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x₀ : ℝ) :
    LocallyIntegrable (fun s => f (x₀ + s)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact ((fun s => x₀ + s) '' K) := hK.image (continuous_const.add continuous_id)
  have hint := ((measurePreserving_add_left volume x₀).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft x₀).measurableEmbedding).mpr (hf.integrableOn_isCompact hK')
  rwa [(add_right_injective x₀).preimage_image K] at hint

/-- Translation formula for primitives: `∫₀^{x₀+t} f = ∫₀^{x₀} f + ∫₀ᵗ f(x₀ + ·)` for locally
integrable `f`. -/
lemma primitive1D_add {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x₀ t : ℝ) :
    primitive1D f (x₀ + t) = primitive1D f x₀ + primitive1D (fun s => f (x₀ + s)) t := by
  dsimp [primitive1D]
  have h1 : IntervalIntegrable f volume 0 x₀ :=
    intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have h2 : IntervalIntegrable f volume x₀ (x₀ + t) :=
    intervalIntegrable_iff.mpr
      ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_comp_add_left (fun s => f s) x₀, add_zero]

/-- A product `f(z₁) g(z₂)` of compactly supported functions on two factors has compact support on
the product. -/
lemma hasCompactSupport_prod_mul {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β]
    {f : α → ℝ} {g : β → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : α × β => f z.1 * g z.2) :=
  HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact) fun _ hz =>
    ⟨subset_tsupport f (left_ne_zero_of_mul hz), subset_tsupport g (right_ne_zero_of_mul hz)⟩

/-- A locally integrable function on `ℝ × ℝᵐ` times a separated compactly supported continuous test
function `η(s) ψ(y)` is integrable. -/
lemma integrable_mul_prod_of_locallyIntegrable {m : ℕ}
    {f : ℝ × (Fin m → ℝ) → ℝ} (hf : LocallyIntegrable f (volume.prod volume))
    {η : ℝ → ℝ} (hη : Continuous η) (hη_supp : HasCompactSupport η)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => f z * (η z.1 * ψ z.2)) (volume.prod volume) :=
  integrable_mul_of_locallyIntegrable hf
    ((hη.comp continuous_fst).mul (hψ.comp continuous_snd))
    (hasCompactSupport_prod_mul hη_supp hψ_supp)

/-- An integrable function on a product of finite measure spaces whose integral over every
measurable rectangle vanishes is almost everywhere zero. -/
lemma ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    (hrect : ∀ (A : Set α), MeasurableSet A → ∀ (B : Set β), MeasurableSet B →
      ∫ z in A ×ˢ B, f z ∂(μ.prod ν) = 0) :
    f =ᵐ[μ.prod ν] 0 := by
  suffices h_all : ∀ S : Set (α × β), MeasurableSet S → ∫ z in S, f z ∂(μ.prod ν) = 0 from
    hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ => h_all S hS
  have h_univ : ∫ z, f z ∂(μ.prod ν) = 0 := by
    rw [← setIntegral_univ, ← Set.univ_prod_univ]
    exact hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
  have h_compl : ∀ S : Set (α × β), MeasurableSet S →
      ∫ z in S, f z ∂(μ.prod ν) = 0 → ∫ z in Sᶜ, f z ∂(μ.prod ν) = 0 := by
    intro S hS hS0
    simpa [hS0, h_univ] using integral_add_compl hS hf
  intro S hS
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (by simp) ?_ h_compl ?_ S hS
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A hA B hB
  · intro g hg_disj hg_meas ihg
    simp [integral_iUnion hg_meas hg_disj hf.integrableOn, ihg]

/-- Fibrewise integration by parts: `∫ (prodPrimitive g)·(η' ψ) = -∫ g·(η ψ)` for smooth compactly
supported separated test functions. -/
lemma integral_prodPrimitive_mul_deriv {m : ℕ}
    {g : ℝ × (Fin m → ℝ) → ℝ} (hg : LocallyIntegrable g (volume.prod volume))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ z, prodPrimitive g z * (deriv η z.1 * ψ z.2) ∂(volume.prod volume) =
      -∫ z, g z * (η z.1 * ψ z.2) ∂(volume.prod volume) := by
  have hP_loc := locallyIntegrable_prodPrimitive hg
  have hP_int := integrable_mul_prod_of_locallyIntegrable hP_loc
    (hη.continuous_deriv le_rfl) hη_supp.deriv hψ.continuous hψ_supp
  have hg_int := integrable_mul_prod_of_locallyIntegrable hg
    hη.continuous hη_supp hψ.continuous hψ_supp
  rw [integral_prod_symm _ hP_int, integral_prod_symm _ hg_int, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_locallyIntegrable_fiber hg] with y hgy
  have h1 : (∫ t, prodPrimitive g (t, y) * (deriv η t * ψ y)) =
      (∫ t, primitive1D (fun s => g (s, y)) t * deriv η t) * ψ y := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun t => by dsimp [prodPrimitive]; ring)
  have h2 : (∫ t, g (t, y) * (η t * ψ y)) = (∫ t, g (t, y) * η t) * ψ y := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hibp := integral_mul_deriv_eq_neg_of_ac
    (absolutelyContinuousOnInterval_primitive1D hgy)
    (ae_hasDerivAt_primitive1D hgy) hη hη_supp
  rw [h1, h2, hibp, neg_mul]

/-- A locally integrable function on `ℝ × ℝᵐ` that integrates to zero against every separated smooth
compactly supported test function `η(s) ψ(y)` vanishes almost everywhere on every open box `(-R, R)
× B(0, R)`. -/
lemma ae_eq_zero_box_of_integral_separated_contDiff {m : ℕ} {R : ℝ} (hR : 0 < R)
    {f : ℝ × (Fin m → ℝ) → ℝ} (hf : LocallyIntegrable f (volume.prod volume))
    (h_int : ∀ (η : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, f z * (η z.1 * ψ z.2) ∂(volume.prod volume) = 0) :
    f =ᵐ[((volume : Measure ℝ).restrict (Ioo (-R) R)).prod
      ((volume : Measure (Fin m → ℝ)).restrict (ball 0 R))] 0 := by
  let _ := hR
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (-R) R)
  let μ₂ : Measure (Fin m → ℝ) := (volume : Measure (Fin m → ℝ)).restrict (ball 0 R)
  let μ : Measure (ℝ × (Fin m → ℝ)) := μ₁.prod μ₂
  have : Fact (volume (Ioo (-R) R) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have : Fact (volume (ball (0 : Fin m → ℝ) R) < ⊤) := ⟨measure_ball_lt_top⟩
  have hfR : Integrable f μ := by
    change Integrable f (μ₁.prod μ₂)
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_isCompact (isCompact_Icc.prod (isCompact_closedBall 0 R))).mono_set
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  refine ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero hfR fun A _ B _ => ?_
  have h_time_ae : ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball 0 R → (fun t => ∫ y, f (t, y) * ψ y ∂μ₂) =ᵐ[μ₁] 0 := by
    intro ψ hψ_smooth hψ_supp hψ_tsupp
    obtain ⟨Cψ, hCψ⟩ := hψ_supp.exists_bound_of_continuous hψ_smooth.continuous
    have hfψ : Integrable (fun z : ℝ × (Fin m → ℝ) => f z * ψ z.2) μ := by
      have h := hfR.bdd_mul (hψ_smooth.continuous.comp continuous_snd).aestronglyMeasurable
        (Eventually.of_forall fun z => hCψ z.2)
      exact h.congr (Eventually.of_forall fun z => mul_comm _ _)
    have hFψ_int : Integrable (fun t => ∫ y, f (t, y) * ψ y ∂μ₂) μ₁ := hfψ.integral_prod_left
    have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
      (hFψ_int.locallyIntegrable.locallyIntegrableOn (Ioo (-R) R))
      fun η hη_smooth hη_supp hη_tsupp => by
        obtain ⟨Cη, hCη⟩ := hη_supp.exists_bound_of_continuous hη_smooth.continuous
        have hηfψ : Integrable (fun z : ℝ × (Fin m → ℝ) => η z.1 * (f z * ψ z.2)) μ :=
          hfψ.bdd_mul (hη_smooth.continuous.comp continuous_fst).aestronglyMeasurable
            (Eventually.of_forall fun z => hCη z.1)
        calc
          ∫ t in Ioo (-R) R, η t • (∫ y, f (t, y) * ψ y ∂μ₂) ∂volume
              = ∫ t, (∫ y, η t * (f (t, y) * ψ y) ∂μ₂) ∂μ₁ := by
                refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                simp [smul_eq_mul, ← integral_const_mul]
          _ = ∫ z, η z.1 * (f z * ψ z.2) ∂μ := (integral_prod _ hηfψ).symm
          _ = ∫ z, f z * (η z.1 * ψ z.2) ∂μ :=
                integral_congr_ae (Eventually.of_forall fun z => by ring)
          _ = ∫ z, f z * (η z.1 * ψ z.2) ∂(volume.prod volume) := by
                have hμ_eq : μ = (volume.prod volume).restrict (Ioo (-R) R ×ˢ ball 0 R) :=
                  Measure.prod_restrict _ _
                rw [hμ_eq]
                refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
                by_cases hz1 : z.1 ∈ Ioo (-R) R
                · have hz2 : z.2 ∉ ball 0 R := fun h2 => hz ⟨hz1, h2⟩
                  simp [image_eq_zero_of_notMem_tsupport fun h => hz2 (hψ_tsupp h)]
                · simp [image_eq_zero_of_notMem_tsupport fun h => hz1 (hη_tsupp h)]
          _ = 0 := h_int η ψ hη_smooth hη_supp hψ_smooth hψ_supp
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem using ht ht_mem
  have hf_res : Integrable f ((μ₁.restrict A).prod μ₂) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hfR.integrableOn
  have hFA_int : Integrable (fun y => ∫ t in A, f (t, y) ∂μ₁) μ₂ := hf_res.integral_prod_right
  have hFA_ae : (fun y => ∫ t in A, f (t, y) ∂μ₁) =ᵐ[μ₂] 0 := by
    have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_ball
      (hFA_int.locallyIntegrable.locallyIntegrableOn (ball 0 R))
      fun ψ hψ_smooth hψ_supp hψ_tsupp => by
        obtain ⟨Cψ, hCψ⟩ := hψ_supp.exists_bound_of_continuous hψ_smooth.continuous
        have hfψ : Integrable (fun z : ℝ × (Fin m → ℝ) => f z * ψ z.2) μ := by
          have h := hfR.bdd_mul (hψ_smooth.continuous.comp continuous_snd).aestronglyMeasurable
            (Eventually.of_forall fun z => hCψ z.2)
          exact h.congr (Eventually.of_forall fun z => mul_comm _ _)
        have hfψ_res : Integrable (fun z : ℝ × (Fin m → ℝ) => f z * ψ z.2)
            ((μ₁.restrict A).prod μ₂) := by
          rw [Measure.restrict_prod_eq_prod_univ]
          exact hfψ.integrableOn
        calc
          ∫ y in ball 0 R, ψ y • (∫ t in A, f (t, y) ∂μ₁) ∂volume
              = ∫ y, (∫ t in A, f (t, y) * ψ y ∂μ₁) ∂μ₂ := by
                refine integral_congr_ae (Eventually.of_forall fun y => ?_)
                dsimp only [smul_eq_mul]
                rw [mul_comm, ← integral_mul_const]
          _ = ∫ z, f z * ψ z.2 ∂((μ₁.restrict A).prod μ₂) := (integral_prod_symm _ hfψ_res).symm
          _ = ∫ t in A, (∫ y, f (t, y) * ψ y ∂μ₂) ∂μ₁ := integral_prod _ hfψ_res
          _ = 0 := setIntegral_eq_zero_of_ae_eq_zero
                ((h_time_ae ψ hψ_smooth hψ_supp hψ_tsupp).mono fun t ht _ => ht)
    filter_upwards [hz, ae_restrict_mem measurableSet_ball] with y hy hy_mem using hy hy_mem
  have hf_rect : Integrable f ((μ₁.restrict A).prod (μ₂.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hfR.integrableOn
  calc
    ∫ z in A ×ˢ B, f z ∂μ
        = ∫ z, f z ∂((μ₁.restrict A).prod (μ₂.restrict B)) := by rw [Measure.prod_restrict]
    _ = ∫ y in B, (∫ t in A, f (t, y) ∂μ₁) ∂μ₂ := integral_prod_symm _ hf_rect
    _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (hFA_ae.mono fun y hy _ => hy)

/-- A locally integrable function on `ℝ × ℝᵐ` that integrates to zero against every separated smooth
compactly supported test function `η(s) ψ(y)` vanishes almost everywhere. -/
lemma ae_eq_zero_of_integral_separated_contDiff {m : ℕ}
    {f : ℝ × (Fin m → ℝ) → ℝ} (hf : LocallyIntegrable f (volume.prod volume))
    (h_int : ∀ (η : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, f z * (η z.1 * ψ z.2) ∂(volume.prod volume) = 0) :
    f =ᵐ[volume.prod volume] 0 := by
  have h_all : ∀ k : ℕ, ∀ᵐ z : ℝ × (Fin m → ℝ) ∂(volume.prod volume),
      z ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) ×ˢ ball (0 : Fin m → ℝ) ((k : ℝ) + 1) →
        f z = 0 := by
    intro k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hbox := ae_eq_zero_box_of_integral_separated_contDiff hk hf h_int
    rw [Measure.prod_restrict] at hbox
    exact (ae_restrict_iff' (isOpen_Ioo.measurableSet.prod measurableSet_ball)).mp hbox
  rw [← ae_all_iff] at h_all
  filter_upwards [h_all] with z hz
  obtain ⟨k, hk⟩ := exists_nat_gt (max |z.1| ‖z.2‖)
  have hz1 : |z.1| < (k : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_left _ _) (hk.trans (lt_add_one (k : ℝ)))
  have hz2 : ‖z.2‖ < (k : ℝ) + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (hk.trans (lt_add_one (k : ℝ)))
  exact hz k ⟨abs_lt.mp hz1, by simpa [mem_ball, dist_zero_right] using hz2⟩

/-- The fibre average `y ↦ ∫ w(s, y) ρ(s) ds` of `w` against the normalized bump `ρ` in the first
variable. -/
def fiberAvg {m : ℕ} (w : ℝ × (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∫ s, w (s, y) * normBump1D s

/-- A locally integrable function on `ℝ × ℝᵐ` times the normalized bump in the first variable is
integrable over `ℝ × K` for compact `K`. -/
lemma integrable_mul_normBump1D_box {m : ℕ}
    {w : ℝ × (Fin m → ℝ) → ℝ} (hw : LocallyIntegrable w (volume.prod volume))
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => w z * normBump1D z.1)
      ((volume : Measure ℝ).prod ((volume : Measure (Fin m → ℝ)).restrict K)) := by
  let L := tsupport normBump1D
  have hL : IsCompact L := hasCompactSupport_normBump1D
  obtain ⟨C, hC⟩ := hasCompactSupport_normBump1D.exists_bound_of_continuous
    contDiff_normBump1D.continuous
  have hw_LK : Integrable w ((volume.prod volume).restrict (L ×ˢ K)) :=
    hw.integrableOn_isCompact (hL.prod hK)
  have h_on : Integrable (fun z : ℝ × (Fin m → ℝ) => w z * normBump1D z.1)
      ((volume.prod volume).restrict (L ×ˢ K)) := by
    have h := hw_LK.bdd_mul
      (contDiff_normBump1D.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hC z.1)
    exact h.congr (Eventually.of_forall fun z => mul_comm _ _)
  have h_meas_eq :
      ((volume : Measure ℝ).prod ((volume : Measure (Fin m → ℝ)).restrict K)).restrict
        (L ×ˢ univ) = (volume.prod volume).restrict (L ×ˢ K) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict MeasurableSet.univ,
      univ_inter, Measure.prod_restrict]
  rw [← integrableOn_iff_integrable_of_support_subset (s := L ×ˢ univ)]
  · rw [IntegrableOn, h_meas_eq]
    exact h_on
  · intro z hz
    refine ⟨?_, trivial⟩
    by_contra hnot
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])

/-- The fibre average of a locally integrable function on `ℝ × ℝᵐ`, viewed as a function of `(s, y)
↦ fiberAvg w y`, is locally integrable. -/
lemma locallyIntegrable_fiberAvg_snd {m : ℕ}
    {w : ℝ × (Fin m → ℝ) → ℝ} (hw : LocallyIntegrable w (volume.prod volume)) :
    LocallyIntegrable (fun z : ℝ × (Fin m → ℝ) => fiberAvg w z.2) (volume.prod volume) := by
  have h_avg_loc : LocallyIntegrable (fiberAvg w) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (integrable_mul_normBump1D_box hw hK).integral_prod_right
  rw [locallyIntegrable_iff]
  intro K hK
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have : Fact (volume (Prod.fst '' K) < ⊤) := ⟨hK1.measure_lt_top⟩
  have h_prod : Integrable (fun z : ℝ × (Fin m → ℝ) => fiberAvg w z.2)
      (((volume : Measure ℝ).restrict (Prod.fst '' K)).prod
        ((volume : Measure (Fin m → ℝ)).restrict (Prod.snd '' K))) :=
    (h_avg_loc.integrableOn_isCompact hK2).comp_snd
      ((volume : Measure ℝ).restrict (Prod.fst '' K))
  rw [Measure.prod_restrict, ← IntegrableOn] at h_prod
  exact h_prod.mono_set fun z hz => ⟨mem_image_of_mem Prod.fst hz, mem_image_of_mem Prod.snd hz⟩

/-- If `∫ w (η' ⊗ ψ) = 0` for all separated smooth compactly supported test functions, then `w`
equals its fibre average almost everywhere (it does not depend on the first variable). -/
lemma ae_eq_fiberAvg_of_integral_deriv_mul_eq_zero {m : ℕ}
    {w : ℝ × (Fin m → ℝ) → ℝ} (hw : LocallyIntegrable w (volume.prod volume))
    (hw_zero : ∀ (η : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η →
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, w z * (deriv η z.1 * ψ z.2) ∂(volume.prod volume) = 0) :
    w =ᵐ[volume.prod volume] fun z => fiberAvg w z.2 := by
  have hc_loc := locallyIntegrable_fiberAvg_snd hw
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_separated_contDiff (hw.sub hc_loc)
    fun η ψ hη hη_supp hψ hψ_supp => ?_
  let α : ℝ := ∫ s, η s
  let η0 : ℝ → ℝ := fun s => η s - α * normBump1D s
  have hη0_smooth : ContDiff ℝ ∞ η0 := hη.sub (contDiff_const.mul contDiff_normBump1D)
  have hη0_supp : HasCompactSupport η0 :=
    hη_supp.sub (hasCompactSupport_const_mul_normBump1D α)
  have hη_int : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hη_supp
  have hρ_int : Integrable normBump1D volume :=
    contDiff_normBump1D.continuous.integrable_of_hasCompactSupport hasCompactSupport_normBump1D
  have hη0_int : ∫ s, η0 s = 0 := by
    dsimp [η0, α]
    rw [integral_sub hη_int (hρ_int.const_mul _), integral_const_mul, integral_normBump1D,
      mul_one, sub_self]
  obtain ⟨H, hH_smooth, hH_supp, hH_deriv⟩ :=
    exists_contDiff_hasCompactSupport_deriv_eq hη0_smooth hη0_supp hη0_int
  have h0 := hw_zero H ψ hH_smooth hH_supp hψ hψ_supp
  rw [hH_deriv] at h0
  have hwη : Integrable (fun z : ℝ × (Fin m → ℝ) => w z * (η z.1 * ψ z.2))
      (volume.prod volume) :=
    integrable_mul_prod_of_locallyIntegrable hw hη.continuous hη_supp
      hψ.continuous hψ_supp
  have hwρ : Integrable (fun z : ℝ × (Fin m → ℝ) => w z * ((α * normBump1D z.1) * ψ z.2))
      (volume.prod volume) :=
    integrable_mul_prod_of_locallyIntegrable hw
      (continuous_const.mul contDiff_normBump1D.continuous)
      (hasCompactSupport_const_mul_normBump1D α) hψ.continuous hψ_supp
  have hcη : Integrable (fun z : ℝ × (Fin m → ℝ) => fiberAvg w z.2 * (η z.1 * ψ z.2))
      (volume.prod volume) :=
    integrable_mul_prod_of_locallyIntegrable hc_loc hη.continuous hη_supp
      hψ.continuous hψ_supp
  have hw_eq : ∫ z, w z * (η z.1 * ψ z.2) ∂(volume.prod volume) =
      ∫ z, w z * ((α * normBump1D z.1) * ψ z.2) ∂(volume.prod volume) := by
    rw [← sub_eq_zero, ← integral_sub hwη hwρ, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [η0]
    ring
  have hc_eq : ∫ z, fiberAvg w z.2 * (η z.1 * ψ z.2) ∂(volume.prod volume) =
      ∫ z, w z * ((α * normBump1D z.1) * ψ z.2) ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hcη, integral_prod_symm _ hwρ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [fiberAvg, α]
    have h1 : (∫ t, (∫ s, w (s, y) * normBump1D s) * (η t * ψ y)) =
        ((∫ s, w (s, y) * normBump1D s) * ψ y) * ∫ t, η t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    have h2 : (∫ t, w (t, y) * (((∫ s, η s) * normBump1D t) * ψ y)) =
        (∫ s, w (s, y) * normBump1D s) * ((∫ s, η s) * ψ y) := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [h1, h2]
    ring
  have h_sub :
      (fun z : ℝ × (Fin m → ℝ) =>
        (w - fun p : ℝ × (Fin m → ℝ) => fiberAvg w p.2) z * (η z.1 * ψ z.2)) =
      fun z : ℝ × (Fin m → ℝ) => w z * (η z.1 * ψ z.2) - fiberAvg w z.2 * (η z.1 * ψ z.2) := by
    ext z
    dsimp only [Pi.sub_apply]
    ring
  rw [h_sub, integral_sub hwη hcη, hw_eq, hc_eq, sub_self]

end
end AnalysisBase.Sobolev.SobolevLines
