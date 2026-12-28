/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzGraphMeasure
import AnalysisBase.Lp.HausdorffLebesgue
import AnalysisBase.Interface.GeometricMeasure.AreaFormula
import AnalysisBase.Spec.Sobolev.LipschitzTrace

/-!
# The area formula on the graph of a Lipschitz function

For a Lipschitz `γ : ℝ^n → ℝ` and the graph map `G y = (γ y, y)` into `ℝ × ℝ^n`, the normalized
`n`-dimensional Hausdorff measure on the graph is the image under `G` of Lebesgue measure with the
density `√(1 + |Dγ|²)` (Evans and Gariepy, *Measure Theory and Fine Properties of Functions*,
revised ed., §3.3, Theorem 3.9 and §3.3.4.B).

The area formula for maps with injective derivative is TauCeti's, reached through
`AnalysisBase.Interface.GeometricMeasure.AreaFormula`; here it is applied at the differentiability
points of `γ` (Rademacher), the rest being negligible, and the Jacobian of the graph map is
computed from a Gram determinant. The normalized measure `(ω_n / 2^n) μH[n]` of the trace theorems
is shown to be Mathlib's `μHE[n]`.

## Main results

* `surfaceHausdorff_eq_euclideanHausdorffMeasure`: `surfaceHausdorff n = μHE[n]`.
* `map_withDensity_areaFactor_eq`: the area formula as an identity of measures.
* `lintegral_surfaceHausdorff_range_graph`: `∫_graph g dS = ∫ g(γ y, y) √(1 + |∇γ y|²) dy`, for a
  graph placed in `ℝ^(n+1)` by any rigid motion.
* `lintegral_boundaryMeasure_ball_of_fits`: the same on the part of the boundary of a domain lying
  in the ball of a fitting chart.
-/

noncomputable section

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Gradient InnerProductSpace Topology

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

variable {n : ℕ}

/-- The area element `√(1 + |∇γ y|²)` of the graph of `γ`. -/
def areaFactor (γ : Ambient n → ℝ) (y : Ambient n) : ℝ :=
  √(1 + ‖fderiv ℝ γ y‖ ^ 2)

theorem one_le_areaFactor (γ : Ambient n → ℝ) (y : Ambient n) : 1 ≤ areaFactor γ y :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

theorem measurable_areaFactor (γ : Ambient n → ℝ) : Measurable (areaFactor γ) :=
  (((measurable_fderiv ℝ γ).norm.pow_const 2).const_add 1).sqrt

theorem norm_gradient_eq_norm_fderiv (γ : Ambient n → ℝ) (y : Ambient n) :
    ‖∇ γ y‖ = ‖fderiv ℝ γ y‖ :=
  (InnerProductSpace.toDual ℝ (Ambient n)).symm.norm_map _

theorem areaFactor_eq_sqrt_gradient (γ : Ambient n → ℝ) (y : Ambient n) :
    areaFactor γ y = √(1 + ‖∇ γ y‖ ^ 2) := by
  rw [areaFactor, norm_gradient_eq_norm_fderiv]

/-! ### The normalization of the surface measure -/

/-- The measure `(ω_n / 2^n) μH[n]` is Mathlib's Euclidean Hausdorff measure `μHE[n]`, on any
metric space: both constants make it Lebesgue measure on `ℝ^n` (Evans and Gariepy, Theorem 2.5). -/
theorem surfaceConst_smul_hausdorffMeasure_eq (n : ℕ) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    (volume (ball (0 : Ambient n) 1) / 2 ^ n) • (μH[(n : ℝ)] : Measure X) = μHE[n] := by
  set κ : ℝ≥0∞ := volume (ball (0 : Ambient n) 1) / 2 ^ n with hκ
  set a : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (Ambient n)) μH[(n : ℝ)] with ha
  have h1 : κ • (μH[(n : ℝ)] : Measure (Ambient n)) = volume :=
    AnalysisBase.Lp.hausdorffMeasure_normalized_eq_volume n
  have h2 : (a : ℝ≥0∞) • (μH[(n : ℝ)] : Measure (Ambient n)) = volume := by
    have h := EuclideanSpace.euclideanHausdorffMeasure_eq_volume n
    rw [Measure.euclideanHausdorffMeasure_def] at h
    exact h
  have hv0 : volume (ball (0 : Ambient n) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvt : volume (ball (0 : Ambient n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have e1 := congrArg (fun μ : Measure (Ambient n) => μ (ball 0 1)) h1
  have e2 := congrArg (fun μ : Measure (Ambient n) => μ (ball 0 1)) h2
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2
  have hm0 : μH[(n : ℝ)] (ball (0 : Ambient n) 1) ≠ 0 := fun h => by
    rw [h, mul_zero] at e1
    exact hv0 e1.symm
  have hmt : μH[(n : ℝ)] (ball (0 : Ambient n) 1) ≠ ⊤ := by
    intro h
    have ha0 : (a : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
    rw [h, ENNReal.mul_top ha0] at e2
    exact hvt e2.symm
  have hκa : κ = a := (ENNReal.mul_left_inj hm0 hmt).1 (e1.trans e2.symm)
  rw [Measure.euclideanHausdorffMeasure_def, hκa, ha]
  rfl

/-- The surface measure of the trace theorems is the Euclidean Hausdorff measure `μHE[n]`. -/
theorem surfaceHausdorff_eq_euclideanHausdorffMeasure (n : ℕ) :
    surfaceHausdorff n = (μHE[n] : Measure (Ambient (n + 1))) :=
  surfaceConst_smul_hausdorffMeasure_eq n

/-! ### The area formula -/

theorem measurableEmbedding_graphPoint {γ : Ambient n → ℝ} (hγ : Continuous γ) :
    MeasurableEmbedding (graphPoint γ) :=
  (continuous_graphPoint hγ).measurableEmbedding (graphPoint_injective γ)

/-- The derivative `v ↦ (L v, v)` of a graph map. -/
def graphDeriv (L : Ambient n →L[ℝ] ℝ) : Ambient n →L[ℝ] ChartSpace n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.toContinuousLinearMap.comp
    (L.prod (ContinuousLinearMap.id ℝ (Ambient n)))

theorem graphDeriv_apply (L : Ambient n →L[ℝ] ℝ) (v : Ambient n) :
    graphDeriv L v = WithLp.toLp 2 (L v, v) := rfl

theorem hasFDerivAt_graphPoint {γ : Ambient n → ℝ} {y : Ambient n}
    (h : DifferentiableAt ℝ γ y) :
    HasFDerivAt (graphPoint γ) (graphDeriv (fderiv ℝ γ y)) y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.toContinuousLinearMap.hasFDerivAt.comp
    y (h.hasFDerivAt.prodMk (hasFDerivAt_id y))

/-- The Jacobian of `v ↦ (L v, v)` is `√(1 + |L|²)`. -/
theorem normDet_graphDeriv (L : Ambient n →L[ℝ] ℝ) :
    (graphDeriv L : Ambient n →ₗ[ℝ] ChartSpace n).normDet = √(1 + ‖L‖ ^ 2) := by
  set a := (InnerProductSpace.toDual ℝ (Ambient n)).symm L with ha
  have hLa : ∀ y, L y = ⟪a, y⟫_ℝ := fun y => by
    rw [ha, InnerProductSpace.toDual_symm_apply]
  have hna : ‖a‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (Ambient n)).symm.norm_map L
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  have hLb : ∀ i, L (b i) = a i := fun i => by
    rw [hLa, hb]
    simp [EuclideanSpace.inner_single_right]
  have hgram : Matrix.gram ℝ (fun i => (graphDeriv L : Ambient n →ₗ[ℝ] ChartSpace n) (b i)) =
      1 + Matrix.replicateCol Unit (fun i => a i) * Matrix.replicateRow Unit (fun i => a i) := by
    ext i j
    rw [Matrix.gram_apply]
    change ⟪graphDeriv L (b i), graphDeriv L (b j)⟫_ℝ = _
    rw [graphDeriv_apply, graphDeriv_apply, WithLp.prod_inner_apply]
    change ⟪L (b i), L (b j)⟫_ℝ + ⟪b i, b j⟫_ℝ = _
    rw [hLb, hLb, b.inner_eq_ite]
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm, add_comm]
  have h := LinearMap.normDet_sq_eq_det_gram
    (graphDeriv L : Ambient n →ₗ[ℝ] ChartSpace n) b
  rw [hgram, Matrix.det_one_add_replicateCol_mul_replicateRow] at h
  have hdot : (fun i => a i) ⬝ᵥ (fun i => a i) = ‖L‖ ^ 2 := by
    rw [← hna, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hdot] at h
  have h' : (graphDeriv L : Ambient n →ₗ[ℝ] ChartSpace n).normDet ^ 2 = 1 + ‖L‖ ^ 2 := by
    exact_mod_cast h
  rw [← h', Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- The area formula for the graph over a measurable set. -/
theorem euclideanHausdorffMeasure_image_graphPoint {γ : Ambient n → ℝ} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) {s : Set (Ambient n)} (hs : MeasurableSet s) :
    μHE[n] (graphPoint γ '' s) = ∫⁻ y in s, ENNReal.ofReal (areaFactor γ y) := by
  set D : Set (Ambient n) := {y | DifferentiableAt ℝ γ y} with hD
  have hDm : MeasurableSet D := measurableSet_of_differentiableAt ℝ γ
  have hDc : volume Dᶜ = 0 := hγ.ae_differentiableAt
  -- the part where `γ` isn't differentiable is negligible on both sides
  have hnull : μHE[n] (graphPoint γ '' (s \ D)) = 0 := by
    obtain ⟨c, -, -, hc⟩ := exists_hausdorffMeasure_eq_smul_volume n
    have h0 : μH[(n : ℝ)] (s \ D) = 0 := by
      rw [hc, measure_mono_null (show s \ D ⊆ Dᶜ from fun y hy => hy.2) hDc, mul_zero]
    have h := (lipschitzWith_graphPoint hγ).hausdorffMeasure_image_le (Nat.cast_nonneg n) (s \ D)
    rw [h0, mul_zero] at h
    rw [← surfaceConst_smul_hausdorffMeasure_eq n, Measure.smul_apply,
      nonpos_iff_eq_zero.1 h, smul_zero]
  have hH : μHE[n] (graphPoint γ '' s) = μHE[n] (graphPoint γ '' (s ∩ D)) := by
    refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
    calc μHE[n] (graphPoint γ '' s)
        = μHE[n] (graphPoint γ '' (s ∩ D) ∪ graphPoint γ '' (s \ D)) := by
          rw [← image_union, inter_union_sdiff]
      _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
  have hI : ∫⁻ y in s, ENNReal.ofReal (areaFactor γ y) =
      ∫⁻ y in s ∩ D, ENNReal.ofReal (areaFactor γ y) :=
    setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hDc)).symm
  have harea := GeometricMeasure.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (f := graphPoint γ) (s := s ∩ D) (hs.inter hDm)
    (fun y hy => (hasFDerivAt_graphPoint hy.2).differentiableAt)
    (fun y hy v w h => by
      rw [(hasFDerivAt_graphPoint hy.2).fderiv, graphDeriv_apply, graphDeriv_apply] at h
      exact congrArg (fun x : ChartSpace n => x.snd) h)
    (graphPoint_injective γ).injOn
  rw [finrank_euclideanSpace_fin] at harea
  rw [hH, hI, ← harea]
  refine setLIntegral_congr_fun (hs.inter hDm) fun y hy => ?_
  rw [(hasFDerivAt_graphPoint hy.2).fderiv, normDet_graphDeriv, areaFactor]

/-- **The area formula on a Lipschitz graph**, as an identity of measures on `ℝ × ℝ^n`: the
normalized Hausdorff measure on the graph of `γ` is the image, under `y ↦ (γ y, y)`, of Lebesgue
measure with density `√(1 + |Dγ|²)` (Evans and Gariepy, §3.3.4.B). -/
theorem map_withDensity_areaFactor_eq {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    (volume (ball (0 : Ambient n) 1) / 2 ^ n) •
        (μH[(n : ℝ)] : Measure (ChartSpace n)).restrict (range (graphPoint γ)) =
      (volume.withDensity fun y => ENNReal.ofReal (areaFactor γ y)).map (graphPoint γ) := by
  have hGm : Measurable (graphPoint γ) := (continuous_graphPoint hγ.continuous).measurable
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hGm hS, withDensity_apply _ (hGm hS), ← Measure.restrict_smul,
    surfaceConst_smul_hausdorffMeasure_eq, Measure.restrict_apply hS,
      ← image_preimage_eq_inter_range]
  exact euclideanHausdorffMeasure_image_graphPoint hγ (hGm hS)

/-- The area formula for integrals over the graph in `ℝ × ℝ^n`. -/
theorem lintegral_range_graphPoint {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {g : ChartSpace n → ℝ≥0∞} (hg : Measurable g) :
    volume (ball (0 : Ambient n) 1) / 2 ^ n *
        ∫⁻ x in range (graphPoint γ), g x ∂(μH[(n : ℝ)] : Measure (ChartSpace n)) =
      ∫⁻ y, g (graphPoint γ y) * ENNReal.ofReal (areaFactor γ y) := by
  have hGm : Measurable (graphPoint γ) := (continuous_graphPoint hγ.continuous).measurable
  have h := congrArg (fun μ => ∫⁻ x, g x ∂μ) (map_withDensity_areaFactor_eq hγ)
  simp only [lintegral_smul_measure, smul_eq_mul] at h
  rw [h, lintegral_map hg hGm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_areaFactor γ).ennreal_ofReal
      (hg.fun_comp hGm)]
  exact lintegral_congr fun y => mul_comm _ _

/-- **The area formula on a Lipschitz graph in `ℝ^(n+1)`**: for a rigid motion `e` of `ℝ^(n+1)`
onto `ℝ × ℝ^n`, a Lipschitz `γ : ℝ^n → ℝ` and Borel `g ≥ 0`,
`∫_graph g dS = ∫ g(e⁻¹(γ y, y)) √(1 + |∇γ y|²) dy`, where `dS` is the normalized `n`-dimensional
Hausdorff measure (Evans and Gariepy, §3.3, Theorem 3.9 and §3.3.4.B). -/
theorem lintegral_surfaceHausdorff_range_graph (e : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n)
    {γ : Ambient n → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in range (fun y => e.symm (WithLp.toLp 2 (γ y, y))), g x ∂surfaceHausdorff n =
      ∫⁻ y, g (e.symm (WithLp.toLp 2 (γ y, y))) *
        ENNReal.ofReal (√(1 + ‖∇ γ y‖ ^ 2)) := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving e (μH[(n : ℝ)] : Measure (Ambient (n + 1)))
      (μH[(n : ℝ)] : Measure (ChartSpace n)) :=
    e.toIsometryEquiv.measurePreserving_hausdorffMeasure _
  have hpre : range (fun y => e.symm (WithLp.toLp 2 (γ y, y))) = e ⁻¹' range (graphPoint γ) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (e.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change e.symm (graphPoint γ y) = x
      rw [hy, e.symm_apply_apply]
  have h1 : ∫⁻ x in range (fun y => e.symm (WithLp.toLp 2 (γ y, y))), g x ∂μH[(n : ℝ)] =
      ∫⁻ w in range (graphPoint γ), g (e.symm w) ∂μH[(n : ℝ)] := by
    rw [hpre, ← hmp.setLIntegral_comp_preimage_emb hemb]
    simp only [e.symm_apply_apply]
  rw [surfaceHausdorff, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, h1,
    lintegral_range_graphPoint hγ (hg.fun_comp e.symm.continuous.measurable)]
  refine lintegral_congr fun y => ?_
  rw [areaFactor_eq_sqrt_gradient]
  rfl

/-- **The area formula on the boundary, in a chart**: if the chart `c` fits `Ω` at `x₀`, then the
integral of a Borel `g ≥ 0` over the part of `∂Ω` in the chart ball is
`∫ g(x(y)) √(1 + |∇γ y|²) dy` over those `y` whose graph point `x(y)` lies in the ball. -/
theorem lintegral_boundaryMeasure_ball_of_fits {Ω : Set (Ambient (n + 1))} {c : LipschitzChart n}
    {x₀ : Ambient (n + 1)} (h : c.Fits Ω x₀) {g : Ambient (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in ball x₀ c.radius, g x ∂boundaryMeasure Ω =
      ∫⁻ y, (ball x₀ c.radius).indicator g (c.motion.symm (WithLp.toLp 2 (c.graph y, y))) *
        ENNReal.ofReal (√(1 + ‖∇ c.graph y‖ ^ 2)) := by
  set G : Set (Ambient (n + 1)) :=
    range (fun y => c.motion.symm (WithLp.toLp 2 (c.graph y, y))) with hG
  have hset : ball x₀ c.radius ∩ frontier Ω = ball x₀ c.radius ∩ G := by
    refine Set.ext fun z => and_congr_right fun hz => ?_
    have h' := h.image_frontier_inter
    constructor
    · intro hzf
      have : c.motion z ∈ c.motion '' (frontier Ω ∩ ball x₀ c.radius) := ⟨z, ⟨hzf, hz⟩, rfl⟩
      rw [h', ← range_graphPoint] at this
      obtain ⟨y, hy⟩ := this.1
      refine ⟨y, ?_⟩
      change c.motion.symm (graphPoint c.graph y) = z
      rw [hy, c.motion.symm_apply_apply]
    · rintro ⟨y, rfl⟩
      have : c.motion (c.motion.symm (WithLp.toLp 2 (c.graph y, y))) ∈
          {w : ChartSpace n | w.fst = c.graph w.snd} ∩ c.motion '' ball x₀ c.radius := by
        refine ⟨?_, _, hz, rfl⟩
        rw [c.motion.apply_symm_apply]
        rfl
      rw [← h'] at this
      obtain ⟨w, hw, hwz⟩ := this
      rw [c.motion.injective hwz] at hw
      exact hw.1
  have hGm : MeasurableSet G := by
    have : G = c.motion ⁻¹' range (graphPoint c.graph) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, (c.motion.apply_symm_apply _).symm⟩
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        change c.motion.symm (graphPoint c.graph y) = x
        rw [hy, c.motion.symm_apply_apply]
    rw [this]
    exact (isClosed_range_graphPoint c.lipschitz.continuous).measurableSet.preimage
      c.motion.continuous.measurable
  rw [boundaryMeasure, Measure.restrict_restrict measurableSet_ball, hset,
    ← Measure.restrict_restrict measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  exact lintegral_surfaceHausdorff_range_graph c.motion c.lipschitz
    (hg.indicator measurableSet_ball)

end AnalysisBase.Domains
