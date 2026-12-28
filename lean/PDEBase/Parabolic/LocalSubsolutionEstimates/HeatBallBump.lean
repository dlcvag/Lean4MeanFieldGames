/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatBallKernelBounds

/-!
# The heat flow of a bump, continued to time zero

For a continuous bounded `g`, `bumpFlow g τ y` is `heatCauchy g y τ` for `τ > 0` and `g y` for
`τ ≤ 0`.  It is continuous on `τ ≥ 0` and, for `τ > 0`, smooth and a solution of the heat equation.
The bump `g = max 0 (1 - dist(·, E) / δ)` is the continuous replacement of the indicator of `E`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- The continuous bump `max 0 (1 - dist(y, E) / δ)`: one on `E`, supported in the
`δ`-neighbourhood of `E`. -/
def bumpOf {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  max 0 (1 - Metric.infDist y E / δ)

lemma bumpOf_isBump {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} (hEne : E.Nonempty)
    (hEsub : E ⊆ ball 0 (1 / 32)) {δ : ℝ} (hδ : 0 < δ) (hδ32 : δ ≤ 1 / 32) :
    IsBump E (bumpOf E δ) ∧ ∀ y, bumpOf E δ y ≠ 0 → ∃ e ∈ E, dist y e < δ := by
  have hlt : ∀ y, bumpOf E δ y ≠ 0 → Metric.infDist y E < δ := fun y hy ↦ by
    unfold bumpOf at hy
    by_contra hge
    push_neg at hge
    apply hy
    have : 1 - Metric.infDist y E / δ ≤ 0 := by
      rw [sub_nonpos, one_le_div hδ]; exact hge
    exact max_eq_left this
  have hex : ∀ y, bumpOf E δ y ≠ 0 → ∃ e ∈ E, dist y e < δ := fun y hy ↦
    (Metric.infDist_lt_iff hEne).mp (hlt y hy)
  refine ⟨⟨?_, fun y ↦ le_max_left _ _, fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩, hex⟩
  · unfold bumpOf
    exact continuous_const.max
      (continuous_const.sub ((Metric.continuous_infDist_pt E).div_const δ))
  · unfold bumpOf
    refine max_le zero_le_one ?_
    have : 0 ≤ Metric.infDist y E / δ := div_nonneg Metric.infDist_nonneg hδ.le
    linarith
  · unfold bumpOf
    rw [Metric.infDist_zero_of_mem hy]
    simp
  · obtain ⟨e, he, hde⟩ := hex y hy
    have he' : ‖e‖ < 1 / 32 := mem_ball_zero_iff.mp (hEsub he)
    have : ‖y‖ ≤ ‖e‖ + dist y e := by
      have := norm_le_norm_add_norm_sub' y e
      rw [dist_eq_norm]; linarith
    linarith

/-- The heat flow of `g`, continued by `g` itself to times `τ ≤ 0`. -/
def bumpFlow {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  if τ ≤ 0 then g y else heatCauchy g y τ

lemma bumpFlow_of_pos {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) : bumpFlow g τ y = heatCauchy g y τ := by
  simp [bumpFlow, not_le.mpr hτ]

lemma bumpFlow_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    bumpFlow g 0 y = g y := by
  simp [bumpFlow]

/-- Continuity of the continued heat flow on `τ ≥ 0`. -/
lemma continuousOn_bumpFlow {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bumpFlow g p.2 p.1)
      {p | 0 ≤ p.2} := by
  intro p hp
  have hsplit : {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2} =
      {p | 0 < p.2} ∪ {p | p.2 = 0} := by
    ext q; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h; exact h.lt_or_eq.imp id (fun h ↦ h.symm)
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  rcases (show 0 < p.2 ∨ p.2 = 0 from (hp : 0 ≤ p.2).lt_or_eq.imp id (fun h ↦ h.symm)) with h | h
  · -- interior point: the flow is `heatCauchy` near `p`
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 < q.2} :=
      isOpen_lt continuous_const continuous_snd
    have hcd := (heatCauchy_contDiffOn hg.cont hg.memLp).continuousOn
    have hca : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatCauchy g q.1 q.2) p :=
      hcd.continuousAt (hopen.mem_nhds h)
    refine ContinuousAt.continuousWithinAt ?_
    refine hca.congr ?_
    filter_upwards [hopen.mem_nhds h] with q hq
    exact (bumpFlow_of_pos g hq q.1).symm
  · -- boundary point `τ = 0`
    rw [hsplit, ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    have hval : bumpFlow g p.2 p.1 = g p.1 := by rw [h]; exact bumpFlow_zero g _
    constructor
    · have ht := heatCauchy_tendsto hg.cont hg.memLp p.1
      have hp0 : ((p.1, (0 : ℝ)) : EuclideanSpace ℝ (Fin n) × ℝ) = p := by ext <;> simp [h]
      rw [hp0] at ht
      rw [hval]
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (bumpFlow_of_pos g hq q.1).symm
    · rw [hval]
      have : Tendsto (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ g q.1)
          (𝓝[{q | q.2 = 0}] p) (𝓝 (g p.1)) :=
        ((hg.cont.comp continuous_fst).continuousAt (x := p)).tendsto.mono_left
          nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : q.2 = 0 := hq
      simp [bumpFlow, hq']

/-- Regularity of the heat flow for `τ > 0`, in space. -/
lemma contDiffAt_heatCauchy_space {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 2 (fun z ↦ heatCauchy g z τ) y := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have h : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatCauchy g p.1 p.2) (y, τ) :=
    ((heatCauchy_contDiffOn hg.cont hg.memLp).contDiffAt
      (hopen.mem_nhds (show 0 < ((y, τ) : EuclideanSpace ℝ (Fin n) × ℝ).2 from hτ))).of_le
      (by simp)
  have hf : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, τ)) y :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hc := ContDiffAt.comp y h hf
  exact hc

/-- Regularity of the heat flow for `τ > 0`, in time. -/
lemma differentiableAt_heatCauchy_time {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun σ ↦ heatCauchy g y σ) τ := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have h : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatCauchy g p.1 p.2) (y, τ) :=
    ((heatCauchy_contDiffOn hg.cont hg.memLp).contDiffAt
      (hopen.mem_nhds (show 0 < ((y, τ) : EuclideanSpace ℝ (Fin n) × ℝ).2 from hτ))).of_le
      (by simp)
  have hf : ContDiffAt ℝ 1 (fun r : ℝ ↦ ((y, r) : EuclideanSpace ℝ (Fin n) × ℝ)) τ :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hc := ContDiffAt.comp τ h hf
  exact hc.differentiableAt one_ne_zero

/-- The heat equation for the flow of a bump. -/
lemma heatCauchy_pde {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsBump E g) {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) :
    deriv (fun σ ↦ heatCauchy g y σ) τ -
      Laplacian.laplacian (fun z ↦ heatCauchy g z τ) y = 0 := by
  have h := heatCauchy_heat_eq hg.cont hg.memLp y hτ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ heatCauchy g z τ)) y :=
    ((contDiffAt_heatCauchy_space hg hτ y).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv hdiff]
  exact h

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
