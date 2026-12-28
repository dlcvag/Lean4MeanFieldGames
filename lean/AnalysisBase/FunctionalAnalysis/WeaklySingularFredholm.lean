/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.CompactOperators
import AnalysisBase.FunctionalAnalysis.WeaklySingularKernel

/-!
# Fredholm alternative for weakly singular integral equations on `C(G)`

This module proves the full Fredholm alternative of Theorem 5.4.1 of A. Friedman,
*Foundations of Modern Analysis* (Dover, 1982, §5.4, eq. (5.4.3)–(5.4.5), printed p. 198):

For a compact set `G ⊆ EuclideanSpace ℝ (Fin n)`, a weakly singular kernel `K` continuous off
the diagonal on `G × G` with `|K x y| ≤ C * ‖x - y‖ ^ (-α)` (`0 < α < n`), and any `λ : ℝ`:
1. Either (a) for every `g ∈ C(G, ℝ)` there exists a unique `f ∈ C(G, ℝ)` solving
   `f(x) = g(x) + λ ∫_G K(x, y) f(y) dy`, or (b) the homogeneous equation `f = λ T f` has a
   nontrivial solution in `C(G, ℝ)`.
2. The homogeneous solution spaces `ker(I - λ T)` and `ker(I - λ T*)` (where `T*` is the
   integral operator with transposed kernel `(x, y) ↦ K y x`) are finite-dimensional and have
   the same finite dimension.
3. For any `g ∈ C(G, ℝ)`, there exists `f ∈ C(G, ℝ)` solving `f = g + λ T f` if and only if
   `∫_G g(x) ψ(x) dx = 0` for every continuous solution `ψ` of `ψ = λ T* ψ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContinuousMap Classical

namespace AnalysisBase.FunctionalAnalysis

/-! ## 1. Transposed kernel and Fubini duality -/

/-- The transposed kernel `K*(x, y) = K(y, x)` satisfies the same off-diagonal continuity. -/
private theorem continuousOn_swap_kernel {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2}) :
    ContinuousOn (Function.uncurry (fun x y => K y x))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2} := by
  have hmaps : MapsTo Prod.swap
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2}
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2} :=
    fun _ hp => ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
  exact hK_cont.comp continuous_swap.continuousOn hmaps

/-- The transposed kernel `K*(x, y) = K(y, x)` satisfies the same weakly singular bound. -/
private theorem bound_swap_kernel {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {C α : ℝ}
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K y x| ≤ C * ‖x - y‖ ^ (-α) := by
  intro x hx y hy hne
  rw [norm_sub_rev]
  exact hK_bound y hy x hx hne.symm

/-- Fubini duality between `T` (kernel `K x y`) and `T*` (kernel `K y x`) on `C(G, ℝ)`. -/
private theorem weaklySingular_fubini {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ f ψ : C(G, ℝ),
      (∫ x in G,
        (if hx : x ∈ G then
          weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound f ⟨x, hx⟩ else 0) *
          (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) =
        ∫ y in G,
          (if hy : y ∈ G then f ⟨y, hy⟩ else 0) *
            (if hy : y ∈ G then
              weaklySingularIntegralOp hG hC hα_pos hα_lt
                (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound) ψ ⟨y, hy⟩
            else 0) := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  intro f ψ
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  have hG_fin : volume G < ⊤ := hG.measure_lt_top
  have : IsFiniteMeasure (volume.restrict G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG_fin⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict G
  let fe : EuclideanSpace ℝ (Fin n) → ℝ := fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0
  let ψe : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if hx : x ∈ G then ψ ⟨x, hx⟩ else 0
  have hfe_cont : ContinuousOn fe G := by
    intro y hy
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
    refine ⟨η, hη, fun y' hy' hdist => ?_⟩
    simp only [fe, hy, hy', ↓reduceDIte]
    exact hfη ⟨y', hy'⟩ hdist
  have hψe_cont : ContinuousOn ψe G := by
    intro x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    obtain ⟨η, hη, hψη⟩ := (Metric.continuous_iff.mp ψ.continuous) ⟨x, hx⟩ r hr
    refine ⟨η, hη, fun x' hx' hdist => ?_⟩
    simp only [ψe, hx, hx', ↓reduceDIte]
    exact hψη ⟨x', hx'⟩ hdist
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    simp only [Nat.cast_zero] at hα_lt
    linarith
  have hdiag_null : (μ.prod μ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 = p.2} = 0 := by
    have hdiag_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 = p.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hdiag_meas]
    have hzero : ∀ x, μ (Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 = p.2}) = 0 := by
      intro x
      have hpre : Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hpre]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hvol_x : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := measure_singleton x
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hvol_x])) zero_le
    simp_rw [hzero]
    exact lintegral_zero
  -- Joint integrability of `(x, y) ↦ K x y * fe y * ψe x` on `μ.prod μ`.
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      K p.1 p.2 * fe p.2 * ψe p.1) (μ.prod μ) := by
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          K p.1 p.2 * fe p.2 * ψe p.1) (μ.prod μ) := by
      let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
        {p | p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2}
      have hS_meas : MeasurableSet S := by
        have hS_eq : S = (G ×ˢ G) ∩ {p | p.1 ≠ p.2} := by
          ext p; simp [S, and_assoc]
        rw [hS_eq]
        exact (hG_meas.prod hG_meas).inter
          (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
      have hcont_S : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          K p.1 p.2 * fe p.2 * ψe p.1) S := by
        have hfe_S : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            fe p.2) S := hfe_cont.comp continuous_snd.continuousOn fun _ hp => hp.2.1
        have hψe_S : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            ψe p.1) S := hψe_cont.comp continuous_fst.continuousOn fun _ hp => hp.1
        exact (hK_cont.mul hfe_S).mul hψe_S
      have hmeas_S : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            K p.1 p.2 * fe p.2 * ψe p.1) ((μ.prod μ).restrict S) :=
        hcont_S.aestronglyMeasurable hS_meas
      have hrest_eq : (μ.prod μ).restrict S = μ.prod μ := by
        rw [Measure.restrict_eq_self_of_ae_mem]
        have hGG : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ G ∧ p.2 ∈ G := by
          have hprod_compl : (μ.prod μ) (G ×ˢ G)ᶜ = 0 := by
            dsimp only [μ]
            rw [Measure.prod_restrict, Measure.restrict_apply (hG_meas.prod hG_meas).compl,
              compl_inter_self, measure_empty]
          exact ae_iff.mpr hprod_compl
        have hne : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
          rw [ae_iff]
          simpa using hdiag_null
        filter_upwards [hGG, hne] with p hp hne'
        exact ⟨hp.1, hp.2, hne'⟩
      rwa [hrest_eq] at hmeas_S
    rw [integrable_prod_iff hmeas]
    obtain ⟨R, hR⟩ := hG.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let D : ℝ := 2 * max R 0 + 1
    have hD_pos : 0 < D := by positivity
    have hball_int : IntegrableOn (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ (-α))
        (ball 0 D) volume := integrableOn_ball_rpow_neg hα_pos hα_lt
    let M : ℝ := C * ‖f‖ * ‖ψ‖ * ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) D, ‖w‖ ^ (-α)
    have hslice : ∀ x ∈ G,
        Integrable (fun y => K x y * fe y * ψe x) μ ∧
          ∫ y, ‖K x y * fe y * ψe x‖ ∂μ ≤ M := by
      intro x hx
      have hint_x : Integrable (fun y => K x y * fe y) μ :=
        integrableOn_weaklySingular hG hC hα_pos hα_lt hK_cont hK_bound hx f
      have hint_mul : Integrable (fun y => K x y * fe y * ψe x) μ := hint_x.mul_const (ψe x)
      refine ⟨hint_mul, ?_⟩
      have hG_sub : G ⊆ ball x D := fun y hy => by
        rw [mem_ball]
        have hxR : dist x 0 ≤ R := mem_closedBall.mp (hR hx)
        have hyR : dist y 0 ≤ R := mem_closedBall.mp (hR hy)
        have hdist : dist y x ≤ 2 * max R 0 := by
          calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle _ _ _
            _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
            _ ≤ R + R := add_le_add hyR hxR
            _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
        dsimp [D]; linarith
      have hrpow_x : Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) μ := by
        have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x + w) volume volume :=
          measurePreserving_add_left volume x
        have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x + w) ⁻¹' ball x D = ball 0 D := by
          ext w; simp [mem_ball, dist_eq_norm]
        have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α))
            (ball x D) volume := by
          rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x), hpre]
          have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) ∘ fun w => x + w) =
              fun w => ‖w‖ ^ (-α) := by ext w; simp [norm_neg]
          rw [hcomp]
          exact hball_int
        exact h1.mono_set hG_sub
      have hvol_x : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact measure_singleton x
      have hae_ne : ∀ᵐ y ∂μ, y ≠ x := by
        rw [ae_iff]
        have hsub : {y | ¬y ≠ x} ⊆ {x} := fun y hy => by simpa using hy
        exact measure_mono_null hsub
          (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hvol_x])) zero_le)
      have hle : ∫ y, ‖K x y * fe y * ψe x‖ ∂μ ≤
          ∫ y, (C * ‖f‖ * ‖ψ‖) * ‖x - y‖ ^ (-α) ∂μ := by
        refine integral_mono_ae hint_mul.norm (hrpow_x.const_mul _) ?_
        filter_upwards [ae_restrict_mem hG_meas, hae_ne] with y hy hne
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have hf_le : |fe y| ≤ ‖f‖ := by
          simp only [fe, hy, ↓reduceDIte]
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
        have hψ_le : |ψe x| ≤ ‖ψ‖ := by
          simp only [ψe, hx, ↓reduceDIte]
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ ⟨x, hx⟩
        have hKb := hK_bound x hx y hy hne.symm
        calc |K x y| * |fe y| * |ψe x|
            ≤ (C * ‖x - y‖ ^ (-α)) * ‖f‖ * ‖ψ‖ := by
              gcongr
          _ = C * ‖f‖ * ‖ψ‖ * ‖x - y‖ ^ (-α) := by ring
      have htrans : (∫ y, ‖x - y‖ ^ (-α) ∂μ) ≤
          ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) D, ‖w‖ ^ (-α) := by
        have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x + w) volume volume :=
          measurePreserving_add_left volume x
        have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x + w) ⁻¹' ball x D = ball 0 D := by
          ext w; simp [mem_ball, dist_eq_norm]
        have hball_eq : (∫ y in ball x D, ‖x - y‖ ^ (-α)) =
            ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) D, ‖w‖ ^ (-α) := by
          rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x), hpre]
          simp [norm_neg]
        have hball_int_x : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α))
            (ball x D) volume := by
          rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x), hpre]
          have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) ∘ fun w => x + w) =
              fun w => ‖w‖ ^ (-α) := by ext w; simp [norm_neg]
          rw [hcomp]
          exact hball_int
        have hmono : (∫ y in G, ‖x - y‖ ^ (-α)) ≤ ∫ y in ball x D, ‖x - y‖ ^ (-α) :=
          setIntegral_mono_set hball_int_x
            (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            (Filter.Eventually.of_forall hG_sub)
        exact hmono.trans hball_eq.le
      calc ∫ y, ‖K x y * fe y * ψe x‖ ∂μ
          ≤ ∫ y, (C * ‖f‖ * ‖ψ‖) * ‖x - y‖ ^ (-α) ∂μ := hle
        _ = (C * ‖f‖ * ‖ψ‖) * ∫ y, ‖x - y‖ ^ (-α) ∂μ := integral_const_mul _ _
        _ ≤ M := mul_le_mul_of_nonneg_left htrans (by positivity)
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hG_meas] with x hx
      exact (hslice x hx).1
    · refine Integrable.mono' (integrable_const M) ?_ ?_
      · exact (hmeas.norm.integral_prod_right')
      · filter_upwards [ae_restrict_mem hG_meas] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact (hslice x hx).2
  have hswap := MeasureTheory.integral_integral_swap (f := fun x y => K x y * fe y * ψe x) hint_prod
  have hlhs : (∫ x in G,
        (if hx : x ∈ G then
          weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound f ⟨x, hx⟩ else 0) *
          (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) =
      ∫ x, ∫ y, K x y * fe y * ψe x ∂μ ∂μ := by
    refine setIntegral_congr_fun hG_meas fun x hx => ?_
    have hval := weaklySingularIntegralOp_apply hG hC hα_pos hα_lt hK_cont hK_bound f ⟨x, hx⟩
    simp only [hx, ↓reduceDIte]
    change (weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound f ⟨x, hx⟩) * ψ ⟨x, hx⟩ = _
    rw [hval, ← integral_mul_const]
    congr 1; ext y; simp only [fe, ψe, hx, ↓reduceDIte]
  have hrhs : (∫ y in G,
        (if hy : y ∈ G then f ⟨y, hy⟩ else 0) *
          (if hy : y ∈ G then
            weaklySingularIntegralOp hG hC hα_pos hα_lt
              (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound) ψ ⟨y, hy⟩ else 0)) =
      ∫ y, ∫ x, K x y * fe y * ψe x ∂μ ∂μ := by
    refine setIntegral_congr_fun hG_meas fun y hy => ?_
    have hval := weaklySingularIntegralOp_apply hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound) ψ ⟨y, hy⟩
    simp only [hy, ↓reduceDIte]
    change f ⟨y, hy⟩ * (weaklySingularIntegralOp hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound) ψ ⟨y, hy⟩) = _
    rw [hval, ← integral_const_mul]
    congr 1; ext x; simp only [fe, ψe, hy, ↓reduceDIte]; ring
  rw [hlhs, hrhs, hswap]

/-! ## 2. Integral pairing functional on `C(G, ℝ)` -/

/-- Continuous linear functional `f ↦ ∫ x in G, f x * ψ x` on `C(G, ℝ)` induced by `ψ ∈ C(G, ℝ)`. -/
private noncomputable def intPairingCLM {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    C(G, ℝ) →ₗ[ℝ] StrongDual ℝ C(G, ℝ) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  have hG_fin : volume G < ⊤ := hG.measure_lt_top
  have hcont_ext : ∀ g : C(G, ℝ),
      ContinuousOn (fun x => if hx : x ∈ G then g ⟨x, hx⟩ else 0) G := by
    intro g x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    obtain ⟨η, hη, hgη⟩ := (Metric.continuous_iff.mp g.continuous) ⟨x, hx⟩ r hr
    refine ⟨η, hη, fun x' hx' hdist => ?_⟩
    simp only [hx, hx', ↓reduceDIte]
    exact hgη ⟨x', hx'⟩ hdist
  have hint_prod : ∀ f ψ : C(G, ℝ),
      IntegrableOn (fun x => (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
        (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) G volume := fun f ψ =>
    ((hcont_ext f).mul (hcont_ext ψ)).integrableOn_compact hG
  refine
    { toFun := fun ψ =>
        LinearMap.mkContinuous
          { toFun := fun f =>
              ∫ x in G, (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
                (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)
            map_add' := fun f₁ f₂ => by
              have hpt : ∀ x ∈ G,
                  (if hx : x ∈ G then (f₁ + f₂) ⟨x, hx⟩ else 0) *
                    (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) =
                  (if hx : x ∈ G then f₁ ⟨x, hx⟩ else 0) *
                    (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) +
                  (if hx : x ∈ G then f₂ ⟨x, hx⟩ else 0) *
                    (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) := by
                intro x hx; simp only [hx, ↓reduceDIte, ContinuousMap.add_apply]; ring
              rw [setIntegral_congr_fun hG_meas hpt,
                integral_add (hint_prod f₁ ψ) (hint_prod f₂ ψ)]
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, smul_eq_mul]
              have hpt : ∀ x ∈ G,
                  (if hx : x ∈ G then (c • f) ⟨x, hx⟩ else 0) *
                    (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) =
                  c * ((if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
                    (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) := by
                intro x hx
                simp only [hx, ↓reduceDIte, ContinuousMap.smul_apply, smul_eq_mul]
                ring
              rw [setIntegral_congr_fun hG_meas hpt, integral_const_mul] }
          ((volume G).toReal * ‖ψ‖) fun f => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hle : ‖∫ x in G, (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
                (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)‖ ≤
                ∫ x in G, ‖ψ‖ * ‖f‖ := by
              refine (norm_integral_le_integral_norm _).trans ?_
              refine setIntegral_mono_on (hint_prod f ψ).norm
                (integrableOn_const hG_fin.ne) hG_meas fun x hx => ?_
              simp only [hx, ↓reduceDIte, norm_mul, Real.norm_eq_abs]
              have hf_le : |f ⟨x, hx⟩| ≤ ‖f‖ := by
                simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
              have hψ_le : |ψ ⟨x, hx⟩| ≤ ‖ψ‖ := by
                simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ ⟨x, hx⟩
              rw [mul_comm ‖ψ‖ ‖f‖]
              exact mul_le_mul hf_le hψ_le (abs_nonneg _) (norm_nonneg _)
            rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
            linarith
      map_add' := fun ψ₁ ψ₂ => by
        ext f
        simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply]
        have hpt : ∀ x ∈ G,
            (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
              (if hx : x ∈ G then (ψ₁ + ψ₂) ⟨x, hx⟩ else 0) =
            (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
              (if hx : x ∈ G then ψ₁ ⟨x, hx⟩ else 0) +
            (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
              (if hx : x ∈ G then ψ₂ ⟨x, hx⟩ else 0) := by
          intro x hx; simp only [hx, ↓reduceDIte, ContinuousMap.add_apply]; ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_add (hint_prod f ψ₁) (hint_prod f ψ₂)]
      map_smul' := fun c ψ => by
        ext f
        simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ x ∈ G,
            (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
              (if hx : x ∈ G then (c • ψ) ⟨x, hx⟩ else 0) =
            c * ((if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
              (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) := by
          intro x hx
          simp only [hx, ↓reduceDIte, ContinuousMap.smul_apply, smul_eq_mul]
          ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_const_mul] }

private theorem intPairingCLM_apply {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ (ψ f : C(G, ℝ)),
      intPairingCLM hG ψ f =
        ∫ x in G, (if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
          (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) :=
  fun _ _ => rfl

/-- The integral pairing restricts to an injective map `ker(I - λ T*) → ker(I - (λ T)')`. -/
private theorem intPairing_maps_and_injective {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α))
    (lam : ℝ) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    let T := weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound
    let Ts := weaklySingularIntegralOp hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound)
    (∀ ψ ∈ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • Ts).ker,
      intPairingCLM hG ψ ∈
        (ContinuousLinearMap.id ℝ (StrongDual ℝ C(G, ℝ)) -
          ((lam • T).precomp ℝ : StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ))).ker) ∧
    (∀ ψ ∈ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • Ts).ker,
      intPairingCLM hG ψ = 0 → ψ = 0) := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let T := weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound
  let Ts := weaklySingularIntegralOp hG hC hα_pos hα_lt
    (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound)
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  constructor
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ ⊢
    ext f
    have hψ_eq : ψ = lam • Ts ψ := sub_eq_zero.mp (by simpa using hψ)
    have hfub := weaklySingular_fubini hG hC hα_pos hα_lt hK_cont hK_bound f ψ
    have h1 : ((ContinuousLinearMap.id ℝ (StrongDual ℝ C(G, ℝ)) -
        ((lam • T).precomp ℝ : StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ)))
        (intPairingCLM hG ψ)) f =
        intPairingCLM hG ψ f - lam * intPairingCLM hG ψ (T f) := by
      simp [ContinuousLinearMap.precomp_apply]
    change ((ContinuousLinearMap.id ℝ (StrongDual ℝ C(G, ℝ)) -
        ((lam • T).precomp ℝ : StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ)))
        (intPairingCLM hG ψ)) f = 0
    rw [h1, intPairingCLM_apply, intPairingCLM_apply, hfub, ← integral_const_mul]
    have hpt : ∀ x ∈ G,
        (if hx : x ∈ G then f ⟨x, hx⟩ else 0) * (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) =
          lam * ((if hx : x ∈ G then f ⟨x, hx⟩ else 0) *
            (if hx : x ∈ G then Ts ψ ⟨x, hx⟩ else 0)) := by
      intro x hx
      simp only [hx, ↓reduceDIte]
      have hx_eq : ψ ⟨x, hx⟩ = lam * Ts ψ ⟨x, hx⟩ := by
        simpa [ContinuousMap.smul_apply, smul_eq_mul] using congrArg (fun g => g ⟨x, hx⟩) hψ_eq
      rw [hx_eq]; ring
    rw [setIntegral_congr_fun hG_meas hpt, sub_self]
  · intro ψ hψ hpair0
    have hψ_eq : ψ = lam • Ts ψ := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hψ)
    have hsq_zero : ∫ x in G, (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) *
        (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) = 0 := by
      have := congrArg (fun L : StrongDual ℝ C(G, ℝ) => L ψ) hpair0
      simpa [intPairingCLM_apply] using this
    have hψe_cont : ContinuousOn (fun x => if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) G := by
      intro x hx
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro r hr
      obtain ⟨η, hη, hψη⟩ := (Metric.continuous_iff.mp ψ.continuous) ⟨x, hx⟩ r hr
      refine ⟨η, hη, fun x' hx' hdist => ?_⟩
      simp only [hx, hx', ↓reduceDIte]
      exact hψη ⟨x', hx'⟩ hdist
    have hsq_int : IntegrableOn (fun x => (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) *
        (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) G volume :=
      (hψe_cont.mul hψe_cont).integrableOn_compact hG
    have hsq_ae : (fun x => (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) *
        (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0)) =ᵐ[volume.restrict G] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => mul_self_nonneg _) hsq_int).mp hsq_zero
    have hψ_ae : (fun x => if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) =ᵐ[volume.restrict G] 0 := by
      filter_upwards [hsq_ae] with x hx
      exact mul_self_eq_zero.mp hx
    ext x
    have hx_eq : ψ x = lam * Ts ψ x := by
      simpa [ContinuousMap.smul_apply, smul_eq_mul] using congrArg (fun g => g x) hψ_eq
    rw [hx_eq, weaklySingularIntegralOp_apply]
    have hzero_int : (∫ y in G, K y x.1 * (if hy : y ∈ G then ψ ⟨y, hy⟩ else 0)) = 0 := by
      have hae0 : (fun y => K y x.1 * (if hy : y ∈ G then ψ ⟨y, hy⟩ else 0)) =ᵐ[volume.restrict G]
          0 := by
        filter_upwards [hψ_ae] with y hy
        simp [hy]
      rw [integral_congr_ae hae0]
      simp
    rw [hzero_int, mul_zero]
    rfl

/-! ## 3. Theorem 5.4.1 (Friedman, p. 198): Fredholm alternative for weakly singular operators -/

/-- **Friedman, Theorem 5.4.1 (printed p. 198)**:
Let `G ⊆ EuclideanSpace ℝ (Fin n)` be compact, `K` continuous off the diagonal on `G × G` with
`|K x y| ≤ C * ‖x - y‖ ^ (-α)` (`0 < α < n`), and `lam : ℝ`. Writing `T` for the integral
operator with kernel `K x y` and `T*` for the integral operator with transposed kernel `K y x`:
1. **(a) / (b) Alternative:** either for every `g ∈ C(G, ℝ)` there exists a unique `f ∈ C(G, ℝ)`
   solving `f = g + lam • T f`, or there exists a nonzero `f ∈ C(G, ℝ)` solving `f = lam • T f`.
2. **Equal finite dimensions:** `ker(I - lam • T)` and `ker(I - lam • T*)` are finite-dimensional
   and have the same dimension.
3. **Solvability condition:** for every `g ∈ C(G, ℝ)`, there exists `f ∈ C(G, ℝ)` with
   `f = g + lam • T f` if and only if `∫_G g(x) ψ(x) dx = 0` for every `ψ ∈ ker(I - lam • T*)`. -/
theorem weaklySingular_fredholm_alternative {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α))
    (lam : ℝ) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    let T := weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound
    let Ts := weaklySingularIntegralOp hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound)
    ((∀ g : C(G, ℝ), ∃! f : C(G, ℝ), f = g + lam • T f) ∨
      (∃ f : C(G, ℝ), f ≠ 0 ∧ f = lam • T f)) ∧
    FiniteDimensional ℝ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • T).ker ∧
    FiniteDimensional ℝ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • Ts).ker ∧
    Module.finrank ℝ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • T).ker =
      Module.finrank ℝ (ContinuousLinearMap.id ℝ C(G, ℝ) - lam • Ts).ker ∧
    ∀ g : C(G, ℝ),
      (∃ f : C(G, ℝ), f = g + lam • T f) ↔
        ∀ ψ : C(G, ℝ), ψ = lam • Ts ψ →
          ∫ x in G, (if hx : x ∈ G then g ⟨x, hx⟩ else 0) *
            (if hx : x ∈ G then ψ ⟨x, hx⟩ else 0) = 0 := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let T := weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound
  let Ts := weaklySingularIntegralOp hG hC hα_pos hα_lt
    (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound)
  let S := ContinuousLinearMap.id ℝ C(G, ℝ) - lam • T
  let Ss := ContinuousLinearMap.id ℝ C(G, ℝ) - lam • Ts
  let S' := ContinuousLinearMap.id ℝ (StrongDual ℝ C(G, ℝ)) -
    ((lam • T).precomp ℝ : StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ))
  have hT_comp : IsCompactOperator (lam • T) :=
    (isCompactOperator_weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound).smul lam
  have hTs_comp : IsCompactOperator (lam • Ts) :=
    (isCompactOperator_weaklySingularIntegralOp hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound)).smul lam
  obtain ⟨hfin_S, _, hrange_S, hinj_iff_surj, hrank_S_S'⟩ :=
    fredholm_alternative (lam • T) hT_comp
  obtain ⟨hfin_Ss, _, _, _, hrank_Ss_Ss'⟩ :=
    fredholm_alternative (lam • Ts) hTs_comp
  have hfin_S' : FiniteDimensional ℝ S'.ker := by
    have hcomp_adj : IsCompactOperator ((lam • T).precomp ℝ :
        StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ)) :=
      (schauder_compact_adjoint (lam • T)).mp hT_comp
    exact (fredholm_alternative _ hcomp_adj).1
  obtain ⟨hmaps, hinj_ker⟩ :=
    intPairing_maps_and_injective hG hC hα_pos hα_lt hK_cont hK_bound lam
  -- Restrict `intPairingCLM hG` to a linear map `Φ : Ss.ker →ₗ[ℝ] S'.ker`.
  let Φ : Ss.ker →ₗ[ℝ] S'.ker :=
    { toFun := fun ψ => ⟨intPairingCLM hG ψ.1, hmaps ψ.1 ψ.2⟩
      map_add' := fun ψ₁ ψ₂ => Subtype.ext (map_add (intPairingCLM hG) ψ₁.1 ψ₂.1)
      map_smul' := fun c ψ => Subtype.ext (map_smul (intPairingCLM hG) c ψ.1) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    apply Subtype.ext
    exact hinj_ker ψ.1 ψ.2 (congrArg Subtype.val hψ)
  have hle1 : Module.finrank ℝ Ss.ker ≤ Module.finrank ℝ S.ker := by
    rw [hrank_S_S']
    exact LinearMap.finrank_le_finrank_of_injective hΦ_inj
  -- Symmetric direction: swap `K` and `K*` to get `finrank S.ker ≤ finrank Ss.ker`.
  have hle2 : Module.finrank ℝ S.ker ≤ Module.finrank ℝ Ss.ker := by
    let Ss' := ContinuousLinearMap.id ℝ (StrongDual ℝ C(G, ℝ)) -
      ((lam • Ts).precomp ℝ : StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ))
    have hfin_Ss' : FiniteDimensional ℝ Ss'.ker := by
      have hcomp_adj : IsCompactOperator ((lam • Ts).precomp ℝ :
          StrongDual ℝ C(G, ℝ) →L[ℝ] StrongDual ℝ C(G, ℝ)) :=
        (schauder_compact_adjoint (lam • Ts)).mp hTs_comp
      exact (fredholm_alternative _ hcomp_adj).1
    obtain ⟨hmaps_s, hinj_s⟩ := intPairing_maps_and_injective hG hC hα_pos hα_lt
      (continuousOn_swap_kernel hK_cont) (bound_swap_kernel hK_bound) lam
    let Φs : S.ker →ₗ[ℝ] Ss'.ker :=
      { toFun := fun φ => ⟨intPairingCLM hG φ.1, hmaps_s φ.1 φ.2⟩
        map_add' := fun φ₁ φ₂ => Subtype.ext (map_add (intPairingCLM hG) φ₁.1 φ₂.1)
        map_smul' := fun c φ => Subtype.ext (map_smul (intPairingCLM hG) c φ.1) }
    have hΦs_inj : Function.Injective Φs := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      apply Subtype.ext
      exact hinj_s φ.1 φ.2 (congrArg Subtype.val hφ)
    rw [hrank_Ss_Ss']
    exact LinearMap.finrank_le_finrank_of_injective hΦs_inj
  have hrank_eq : Module.finrank ℝ S.ker = Module.finrank ℝ Ss.ker := le_antisymm hle2 hle1
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hrank_eq.symm.trans hrank_S_S')).mp hΦ_inj
  -- Dichotomy (a) / (b).
  have hdich : (∀ g : C(G, ℝ), ∃! f : C(G, ℝ), f = g + lam • T f) ∨
      (∃ f : C(G, ℝ), f ≠ 0 ∧ f = lam • T f) := by
    by_cases hinj : Function.Injective S
    · left
      intro g
      obtain ⟨f, hf⟩ := hinj_iff_surj.mp hinj g
      refine ⟨f, ?_, fun f' hf' => hinj ?_⟩
      · have hsf : f - lam • T f = g := by simpa [S] using hf
        exact eq_add_of_sub_eq hsf
      · have hsf' : S f' = g := by
          change f' - lam • T f' = g
          exact sub_eq_of_eq_add hf'
        exact hsf'.trans hf.symm
    · right
      rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨f, hf0, hfne⟩ := hinj
      exact ⟨f, hfne, sub_eq_zero.mp (by simpa [S] using hf0)⟩
  refine ⟨hdich, hfin_S, hfin_Ss, hrank_eq, fun g => ?_⟩
  -- Solvability condition: `g ∈ range S ↔ g ∈ (S'.ker)^⊥ ↔ ∀ ψ ∈ Ss.ker, ∫ g ψ = 0`.
  have hmem_range : (∃ f : C(G, ℝ), f = g + lam • T f) ↔ g ∈ S.range := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      change f - lam • T f = g
      exact sub_eq_of_eq_add hf
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have hsf : f - lam • T f = g := by simpa [S] using hf
      exact eq_add_of_sub_eq hsf
  rw [hmem_range, hrange_S]
  constructor
  · intro hg ψ hψ
    have hψ_ker : ψ ∈ Ss.ker := by
      rw [LinearMap.mem_ker]
      change ψ - lam • Ts ψ = 0
      exact sub_eq_zero.mpr hψ
    have hpair : intPairingCLM hG ψ ∈ S'.ker := hmaps ψ hψ_ker
    have hzero := hg (intPairingCLM hG ψ) hpair
    simpa [topDualPairing, intPairingCLM_apply] using hzero
  · intro horth L hL
    obtain ⟨⟨ψ, hψ_ker⟩, hΦψ⟩ := hΦ_surj ⟨L, hL⟩
    have hL_eq : intPairingCLM hG ψ = L := congrArg Subtype.val hΦψ
    have hψ_eq : ψ = lam • Ts ψ := sub_eq_zero.mp (by simpa [Ss, LinearMap.mem_ker] using hψ_ker)
    rw [← hL_eq]
    simpa [topDualPairing, intPairingCLM_apply] using horth ψ hψ_eq

end AnalysisBase.FunctionalAnalysis

