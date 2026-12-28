/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.IntermediateConvergence

/-!
# Compactness into intermediate Lebesgue spaces

If a compact operator maps into `L^p` and a bounded operator maps into `L^r`, with the two maps
agreeing almost everywhere, then it is compact into `L^q` for every `p ≤ q < r`. This is the
interpolation step of the Rellich–Kondrachov theorem (Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations*, proof of Theorem 9.16).

## Main results

* `AnalysisBase.Lp.exists_clm_lp_of_eLpNorm_le`: a bounded operator into `L^p` whose values lie in
  `L^q` with a bound is an operator into `L^q`.
* `AnalysisBase.Lp.isCompactOperator_of_forall_exists_delta`: an operator that is small where a
  compact operator is small is compact.
* `AnalysisBase.Lp.isCompactOperator_lp_of_intermediate`: the compactness into `L^q`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

section CLM

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An operator into `L^p` whose values satisfy an `L^q` bound `‖A x‖_q ≤ C ‖x‖` is a bounded
operator into `L^q` with the same values almost everywhere. -/
theorem exists_clm_lp_of_eLpNorm_le [Fact (1 ≤ q)] (A : X →L[ℝ] Lp ℝ p μ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ x, eLpNorm (A x : α → ℝ) q μ ≤ C * ‖x‖ₑ) :
    ∃ S : X →L[ℝ] Lp ℝ q μ, ∀ x, (S x : α → ℝ) =ᵐ[μ] (A x : α → ℝ) := by
  have hmem : ∀ x, MemLp (A x : α → ℝ) q μ := fun x =>
    (h x).trans_lt (ENNReal.mul_lt_top hC.lt_top enorm_lt_top)
  let L : X →ₗ[ℝ] Lp ℝ q μ :=
    { toFun := fun x => (hmem x).toLp (A x)
      map_add' := fun x y => by
        refine Lp.ext ?_
        filter_upwards [(hmem (x + y)).coeFn_toLp, (hmem x).coeFn_toLp, (hmem y).coeFn_toLp,
          Lp.coeFn_add ((hmem x).toLp (A x)) ((hmem y).toLp (A y)),
          Lp.coeFn_add (A x) (A y)] with a h1 h2 h3 h4 h5
        rw [h4, Pi.add_apply, h2, h3, h1, map_add, h5, Pi.add_apply]
      map_smul' := fun c x => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • x)).coeFn_toLp, (hmem x).coeFn_toLp,
          Lp.coeFn_smul c ((hmem x).toLp (A x)), Lp.coeFn_smul c (A x)] with a h1 h2 h4 h5
        rw [RingHom.id_apply, h4, Pi.smul_apply, h2, h1, map_smul, h5, Pi.smul_apply] }
  refine ⟨L.mkContinuous C.toReal fun x => ?_, fun x => (hmem x).coeFn_toLp⟩
  change ‖(hmem x).toLp (A x)‖ ≤ C.toReal * ‖x‖
  rw [Lp.norm_toLp]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC enorm_ne_top) (h x)
  rwa [ENNReal.toReal_mul, toReal_enorm] at this

/-- On a finite measure space, `L^r ⊆ L^q` for `q ≤ r < ∞`, as a bounded operator. -/
theorem exists_clm_lp_of_le [IsFiniteMeasure μ] [Fact (1 ≤ q)] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hqr : q ≤ r) (hr : r ≠ ⊤) :
    ∃ J : Lp ℝ r μ →L[ℝ] Lp ℝ q μ, ∀ f, (J f : α → ℝ) =ᵐ[μ] (f : α → ℝ) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos (Fact.out : 1 ≤ q)
  have hexp : 0 ≤ 1 / q.toReal - 1 / r.toReal := by
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top hr hqr
    have : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
    have := ENNReal.toReal_mono hr hqr
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by assumption) this
  refine exists_clm_lp_of_eLpNorm_le (ContinuousLinearMap.id ℝ (Lp ℝ r μ))
    (C := μ Set.univ ^ (1 / q.toReal - 1 / r.toReal))
    (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)) fun f => ?_
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := (f : α → ℝ)) hqr hq0
  rw [← Lp.enorm_def] at this
  simpa [mul_comm] using this

end CLM

section Compact

/-- **Compactness from smallness.** Let `T : X → Y` be a compact operator and `S : X → Z` a bounded
operator into a complete space such that, on the ball of radius `2`, `S x` is small whenever `T x`
is small. Then `S` is compact. -/
theorem isCompactOperator_of_forall_exists_delta
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) (S : X →L[ℝ] Z)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖x‖ ≤ 2 → ‖T x‖ ≤ δ → ‖S x‖ ≤ ε) :
    IsCompactOperator S := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall S.toLinearMap one_pos).2 ?_
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδS⟩ := h (ε / 2) (half_pos hε)
  have hTB : TotallyBounded (T '' Metric.closedBall (0 : X) 1) := by
    have := (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).1 hT
    exact this.totallyBounded.subset subset_closure
  obtain ⟨t, htsub, htf, htc⟩ := Metric.finite_approx_of_totallyBounded hTB δ hδ
  obtain ⟨u, hu, huf, huc⟩ : ∃ u ⊆ Metric.closedBall (0 : X) 1, u.Finite ∧
      T '' Metric.closedBall (0 : X) 1 ⊆ ⋃ y ∈ T '' u, Metric.ball y δ := by
    obtain ⟨t', ht', ht'f, ht'c⟩ := (Set.exists_subset_image_finite_and
      (f := T) (s := Metric.closedBall (0 : X) 1)
      (p := fun t => T '' Metric.closedBall (0 : X) 1 ⊆ ⋃ y ∈ t, Metric.ball y δ)).1
      ⟨t, htsub, htf, htc⟩
    exact ⟨t', ht', ht'f, ht'c⟩
  refine ⟨S '' u, huf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  obtain ⟨_, ⟨v, hv, rfl⟩, hmem⟩ := Set.mem_iUnion₂.1 (huc ⟨x, hx, rfl⟩)
  have hv1 : ‖v‖ ≤ 1 := by simpa using hu hv
  simp only [Set.mem_iUnion]
  refine ⟨S v, ⟨v, hv, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
  have h2 : ‖x - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have := hδS (x - v) h2 (by rw [map_sub]; exact hmem.le)
  rw [map_sub] at this
  exact lt_of_le_of_lt this (half_lt_self hε)

end Compact

section Intermediate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q r : ℝ≥0∞}

/-- **Compactness into an intermediate Lebesgue space.** Let `A : X → L^p` be a compact operator
whose values satisfy `‖A x‖_{L^r} ≤ C ‖x‖` for some `r > q ≥ p`, and `S : X → L^q` an operator
with the same values almost everywhere. Then `S` is compact (interpolation). -/
theorem isCompactOperator_lp_of_intermediate [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : X →L[ℝ] Lp ℝ p μ} (hA : IsCompactOperator A) (S : X →L[ℝ] Lp ℝ q μ)
    (hS : ∀ x, (S x : α → ℝ) =ᵐ[μ] (A x : α → ℝ)) (hpq : p ≤ q) (hqr : q < r)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hr : ∀ x, eLpNorm (A x : α → ℝ) r μ ≤ C * ‖x‖ₑ) :
    IsCompactOperator S := by
  refine isCompactOperator_of_forall_exists_delta hA S fun ε hε => ?_
  by_contra hcon
  push Not at hcon
  choose x hx2 hxT hxS using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hp1 : 1 ≤ p := Fact.out
  have hconv : Tendsto (fun k : ℕ => eLpNorm ((A (x k) : α → ℝ) - 0) p μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => zero_le)
      fun k => ?_
    rw [sub_zero, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hxT k)
  have hbdd : ∀ k : ℕ, eLpNorm ((A (x k) : α → ℝ) - 0) r μ ≤ C * 2 := fun k => by
    rw [sub_zero]
    refine (hr (x k)).trans (mul_le_mul_right ?_ _)
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hx2 k)
  have hq := tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le hp1 hpq hqr
    (ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top) hconv hbdd
  have hev := (hq.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  obtain ⟨k, hk⟩ := hev
  have hSk : eLpNorm (S (x k) : α → ℝ) q μ = eLpNorm ((A (x k) : α → ℝ) - 0) q μ := by
    rw [sub_zero]; exact eLpNorm_congr_ae (hS (x k))
  have h1 : ‖S (x k)‖ < ε := by
    rw [Lp.norm_def, hSk]
    have hfin : eLpNorm ((A (x k) : α → ℝ) - 0) q μ ≠ ⊤ := hk.ne_top
    rwa [← ENNReal.toReal_ofReal hε.le, ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top]
  have := hxS k
  linarith

end Intermediate

end AnalysisBase.Lp
