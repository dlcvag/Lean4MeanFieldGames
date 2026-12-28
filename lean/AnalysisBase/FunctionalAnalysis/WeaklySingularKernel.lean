/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.CompactOperators

/-!
# Integral operators with weakly singular kernels on `C(G)`

This module proves the boundedness, continuity, and compactness part of Theorem 5.4.1 of
A. Friedman, *Foundations of Modern Analysis* (Dover, 1982, §5.4, eq. (5.4.1)–(5.4.2),
printed pp. 197–198, and Problem 5.4.1, p. 199):

Let `G ⊆ EuclideanSpace ℝ (Fin n)` be compact, and let `K : ℝ^n → ℝ^n → ℝ` be continuous off the
diagonal on `G × G` and satisfy the weakly singular bound `|K x y| ≤ C * ‖x - y‖ ^ (-α)` for
`x, y ∈ G`, `x ≠ y`, with `0 < α < n`. Then the integral operator
`(T f)(x) = ∫ y in G, K x y * f y`
maps `C(G, ℝ)` into `C(G, ℝ)` as a bounded compact linear operator (`IsCompactOperator`).

The proof follows Friedman's truncation method (p. 197): for `ε > 0` and `β = (α + n) / 2`,
the truncated kernel `K_ε(x, y)` is continuous on `G × G`, its integral operator `T_ε` is compact
by Arzelà–Ascoli, and `‖T - T_ε‖ ≤ C * I₁ * ε ^ (n - α) → 0` as `ε → 0⁺`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContinuousMap BoundedContinuousFunction Classical

namespace AnalysisBase.FunctionalAnalysis

/-! ## 1. Weakly singular radial integrability and scaling -/

/-- `‖w‖ ^ (-α)` is integrable on `ball 0 r` in `EuclideanSpace ℝ (Fin n)` for `0 < α < n`. -/
theorem integrableOn_ball_rpow_neg {n : ℕ} {α r : ℝ} (hα_pos : 0 < α) (hα_lt : α < (n : ℝ)) :
    IntegrableOn (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ (-α)) (ball 0 r) volume := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    simp only [Nat.cast_zero] at hα_lt
    linarith
  apply MeasureTheory.integrableOn_ball_of_norm_le_rpow (C := 1) (α := α)
    (by rwa [finrank_euclideanSpace_fin])
  · rwa [finrank_euclideanSpace_fin]
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  · exact (measurable_norm.pow measurable_const).aestronglyMeasurable

/-- Scaling identity for `∫_{B(0, ε)} ‖w‖ ^ (-α) dw` when `ε > 0`. -/
private theorem integral_ball_rpow_neg_scaling {n : ℕ} {α ε : ℝ} (hε : 0 < ε) :
    (∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖w‖ ^ (-α)) =
      ε ^ ((n : ℝ) - α) * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α) := by
  have hpre : ∀ z : EuclideanSpace ℝ (Fin n), ε • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε ↔
      z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro z
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_iff_lt_one_right hε
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun w => ‖w‖ ^ (-α))
  have hchange := Measure.integral_comp_smul volume g ε
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hfin] at hchange
  have hcomp_eq : (fun z : EuclideanSpace ℝ (Fin n) => g (ε • z)) =
      fun z => ε ^ (-α) *
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun w => ‖w‖ ^ (-α)) z := by
    ext z
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have hεz : ε • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε := (hpre z).mpr hz
      simp only [g, Set.indicator_of_mem hz, Set.indicator_of_mem hεz,
        norm_smul, Real.norm_of_nonneg hε.le, Real.mul_rpow hε.le (norm_nonneg z)]
    · have hεz : ε • z ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ε := fun h => hz ((hpre z).mp h)
      simp only [g, Set.indicator_of_notMem hz, Set.indicator_of_notMem hεz, mul_zero]
  rw [hcomp_eq, integral_const_mul, integral_indicator isOpen_ball.measurableSet] at hchange
  have hg_int : ∫ w, g w = ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖w‖ ^ (-α) :=
    integral_indicator isOpen_ball.measurableSet
  rw [hg_int] at hchange
  have hεn : (|ε ^ n| : ℝ) ≠ 0 := (abs_pos.mpr (pow_pos hε n).ne').ne'
  have hmul := congrArg (fun t => |ε ^ n| * t) hchange
  rw [smul_eq_mul, abs_inv, mul_inv_cancel_left₀ hεn, abs_of_pos (pow_pos hε n),
    ← Real.rpow_natCast ε n, ← mul_assoc, ← Real.rpow_add hε] at hmul
  simpa only [sub_eq_add_neg] using hmul.symm

/-- Translation invariance: `∫_{G ∩ B(x, ε)} ‖x - y‖ ^ (-α) dy ≤ ∫_{B(0, ε)} ‖w‖ ^ (-α) dw`. -/
private theorem setIntegral_rpow_neg_le_ball {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {α ε : ℝ} (hα_pos : 0 < α) (hα_lt : α < (n : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y in G ∩ ball x ε, ‖x - y‖ ^ (-α)) ≤
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖w‖ ^ (-α) := by
  have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x + w) volume volume :=
    measurePreserving_add_left volume x
  have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x + w) ⁻¹' ball x ε = ball 0 ε := by
    ext w
    simp [mem_ball, dist_eq_norm]
  have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) ∘ fun w => x + w) =
      fun w => ‖w‖ ^ (-α) := by
    ext w
    simp [norm_neg]
  have hint_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α))
      (ball x ε) volume := by
    rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x), hpre, hcomp]
    exact integrableOn_ball_rpow_neg hα_pos hα_lt
  have hmono : (∫ y in G ∩ ball x ε, ‖x - y‖ ^ (-α)) ≤ ∫ y in ball x ε, ‖x - y‖ ^ (-α) :=
    setIntegral_mono_set hint_ball
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun _ hy => hy.2)
  have htrans : (∫ y in ball x ε, ‖x - y‖ ^ (-α)) =
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖w‖ ^ (-α) := by
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x), hpre]
    simp [norm_neg]
  exact hmono.trans htrans.le

/-! ## 2. Compactness of integral operators with continuous kernels on `C(G, ℝ)` -/

/-- Integral operator on `C(G, ℝ)` for a kernel `L` continuous on `G × G`. -/
private noncomputable def contKernelCLM {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (G ×ˢ G)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    C(G, ℝ) →L[ℝ] C(G, ℝ) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  have hG_fin : volume G < ⊤ := hG.measure_lt_top
  have hL_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ G, ∀ y ∈ G, |L x y| ≤ M := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ hx => hx.elim⟩
    · obtain ⟨p, _, hp_max⟩ := (hG.prod hG).exists_isMaxOn (hne.prod hne) hL.norm
      refine ⟨max ‖L p.1 p.2‖ 0, le_max_right _ _, fun x hx y hy => ?_⟩
      have h := hp_max (⟨hx, hy⟩ : (x, y) ∈ G ×ˢ G)
      simpa only [Function.uncurry, Real.norm_eq_abs] using h.trans (le_max_left _ _)
  let M : ℝ := hL_bdd.choose
  have hM_nn : 0 ≤ M := hL_bdd.choose_spec.1
  have hM : ∀ x ∈ G, ∀ y ∈ G, |L x y| ≤ M := hL_bdd.choose_spec.2
  have hcont_eval : ∀ (f : C(G, ℝ)), Continuous (fun x : G =>
      ∫ y in G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
    intro f
    have hL_uc : UniformContinuousOn (Function.uncurry L) (G ×ˢ G) :=
      (hG.prod hG).uniformContinuousOn_of_continuous hL
    rw [Metric.continuous_iff]
    intro x ε hε
    let Mf : ℝ := ‖f‖ + 1
    have hMf_pos : 0 < Mf := by positivity
    let volG : ℝ := (volume G).toReal
    have hvolG_nn : 0 ≤ volG := ENNReal.toReal_nonneg
    have hδ_pos : 0 < ε / (Mf * (volG + 1)) := by positivity
    rw [Metric.uniformContinuousOn_iff] at hL_uc
    obtain ⟨δ, hδ, huc⟩ := hL_uc (ε / (Mf * (volG + 1))) hδ_pos
    refine ⟨δ, hδ, fun x' hx' => ?_⟩
    have hdist_xy : ∀ y ∈ G, |L x'.1 y - L x.1 y| < ε / (Mf * (volG + 1)) := by
      intro y hy
      have hd : dist (x'.1, y) (x.1, y) < δ := by
        simpa [Prod.dist_eq, max_eq_left (dist_nonneg (x := x'.1) (y := x.1)),
          ← Subtype.dist_eq] using hx'
      simpa only [Function.uncurry, Real.dist_eq] using
        huc (x'.1, y) ⟨x'.2, hy⟩ (x.1, y) ⟨x.2, hy⟩ hd
    have hint_g : ∀ z : G, IntegrableOn
        (fun y => L z.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G volume := by
      intro z
      have hcont_z : ContinuousOn (fun y => L z.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G := by
        have hLz : ContinuousOn (fun y => L z.1 y) G :=
          hL.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨z.2, hy⟩
        have hf_ext : ContinuousOn (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0) G := by
          intro y hy
          rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
          intro r hr
          obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
          refine ⟨η, hη, fun y' hy' hdist => ?_⟩
          simp only [dif_pos hy, dif_pos hy']
          exact hfη ⟨y', hy'⟩ hdist
        exact hLz.mul hf_ext
      exact hcont_z.integrableOn_compact hG
    rw [Real.dist_eq, ← integral_sub (hint_g x') (hint_g x)]
    have hnorm_le : ‖∫ y in G, (L x'.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
        L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))‖ ≤
        ∫ y in G, (ε / (Mf * (volG + 1)) * ‖f‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ((hint_g x').sub (hint_g x)).norm
        (integrableOn_const hG_fin.ne) hG_meas fun y hy => ?_
      rw [dif_pos hy, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf_le : |f ⟨y, hy⟩| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
      exact mul_le_mul (hdist_xy y hy).le hf_le (abs_nonneg _) hδ_pos.le
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hnorm_le
    rw [← Real.norm_eq_abs]
    have hstrict : volG * (ε / (Mf * (volG + 1)) * ‖f‖) < ε := by
      have h1 : volG * ‖f‖ < Mf * (volG + 1) := by
        dsimp [Mf]
        nlinarith [norm_nonneg f]
      have h2 : volG * (ε / (Mf * (volG + 1)) * ‖f‖) =
          ε * (volG * ‖f‖ / (Mf * (volG + 1))) := by ring
      rw [h2]
      have hlt1 : volG * ‖f‖ / (Mf * (volG + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr h1
      nlinarith
    exact lt_of_le_of_lt hnorm_le hstrict
  have hint_f : ∀ (f : C(G, ℝ)) (x : G), IntegrableOn
      (fun y => L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G volume := by
    intro f x
    have hLz : ContinuousOn (fun y => L x.1 y) G :=
      hL.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨x.2, hy⟩
    have hf_ext : ContinuousOn (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0) G := by
      intro y hy
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro r hr
      obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
      refine ⟨η, hη, fun y' hy' hdist => ?_⟩
      simp only [dif_pos hy, dif_pos hy']
      exact hfη ⟨y', hy'⟩ hdist
    exact (hLz.mul hf_ext).integrableOn_compact hG
  refine LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => ∫ y in G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0),
        hcont_eval f⟩
      map_add' := fun f g => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hpt : ∀ y ∈ G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ + g ⟨y, hy⟩ else 0) =
            L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) +
              L x.1 y * (if hy : y ∈ G then g ⟨y, hy⟩ else 0) := by
          intro y hy; simp only [dif_pos hy]; ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_add (hint_f f x) (hint_f g x)]
      map_smul' := fun c f => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ y ∈ G, L x.1 y * (if hy : y ∈ G then c * f ⟨y, hy⟩ else 0) =
            c * (L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
          intro y hy; simp only [dif_pos hy]; ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_const_mul] }
    (M * (volume G).toReal) fun f => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h1 : ‖∫ y in G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)‖ ≤
          ∫ y in G, M * ‖f‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (hint_f f x).norm (integrableOn_const hG_fin.ne) hG_meas
          fun y hy => ?_
        rw [dif_pos hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hf_le : |f ⟨y, hy⟩| ≤ ‖f‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
        exact mul_le_mul (hM x.1 x.2 y hy) hf_le (abs_nonneg _) hM_nn
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      linarith

/-- Evaluation formula for `contKernelCLM`. -/
private theorem contKernelCLM_apply {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (G ×ˢ G)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ (f : C(G, ℝ)) (x : G),
      contKernelCLM hG hL f x =
        ∫ y in G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) :=
  fun _ _ => rfl

/-- Any integral operator on `C(G, ℝ)` with a kernel continuous on `G × G` is compact
(Arzelà–Ascoli). -/
private theorem isCompactOperator_contKernelCLM {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (G ×ˢ G)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    IsCompactOperator (contKernelCLM hG hL) := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let T := contKernelCLM hG hL
  change IsCompactOperator (T.toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  let e : C(G, ℝ) → (G →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact
  have he_iso : Isometry e := fun f g => rfl
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  have hG_fin : volume G < ⊤ := hG.measure_lt_top
  let A : Set (G →ᵇ ℝ) := e '' (T '' closedBall 0 1)
  have hL_uc : UniformContinuousOn (Function.uncurry L) (G ×ˢ G) :=
    (hG.prod hG).uniformContinuousOn_of_continuous hL
  have hA_bdd : ∀ g ∈ A, ∀ x : G, g x ∈ Icc (-‖T‖) ‖T‖ := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ x
    have hnorm : ‖T f‖ ≤ ‖T‖ := by
      have hf1 : ‖f‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hf
      exact (T.le_opNorm f).trans (by nlinarith [norm_nonneg T])
    have hx : |T f x| ≤ ‖T‖ := by
      have h1 : |T f x| ≤ ‖T f‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T f) x
      exact h1.trans hnorm
    exact abs_le.mp hx
  have hA_equi : Equicontinuous ((↑) : A → G → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let volG : ℝ := (volume G).toReal
    have hvolG_nn : 0 ≤ volG := ENNReal.toReal_nonneg
    have hδ_pos : 0 < ε / (volG + 1) := by positivity
    rw [Metric.uniformContinuousOn_iff] at hL_uc
    obtain ⟨δ, hδ, huc⟩ := hL_uc (ε / (volG + 1)) hδ_pos
    refine ⟨δ, hδ, fun x' hx' ⟨g, hg⟩ => ?_⟩
    rcases hg with ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hf
    have hdist_xy : ∀ y ∈ G, |L x'.1 y - L x.1 y| < ε / (volG + 1) := by
      intro y hy
      have hd : dist (x'.1, y) (x.1, y) < δ := by
        simpa [Prod.dist_eq, max_eq_left (dist_nonneg (x := x'.1) (y := x.1)),
          ← Subtype.dist_eq] using hx'
      simpa only [Function.uncurry, Real.dist_eq] using
        huc (x'.1, y) ⟨x'.2, hy⟩ (x.1, y) ⟨x.2, hy⟩ hd
    have hint_g : ∀ z : G, IntegrableOn
        (fun y => L z.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G volume := by
      intro z
      have hLz : ContinuousOn (fun y => L z.1 y) G :=
        hL.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨z.2, hy⟩
      have hf_ext : ContinuousOn (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0) G := by
        intro y hy
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro r hr
        obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
        refine ⟨η, hη, fun y' hy' hdist => ?_⟩
        simp only [dif_pos hy, dif_pos hy']
        exact hfη ⟨y', hy'⟩ hdist
      exact (hLz.mul hf_ext).integrableOn_compact hG
    rw [dist_comm]
    change dist (T f x') (T f x) < ε
    rw [Real.dist_eq]
    change |((∫ y in G, L x'.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) -
        ∫ y in G, L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))| < ε
    rw [← integral_sub (hint_g x') (hint_g x), ← Real.norm_eq_abs]
    have hle : ‖∫ y in G, (L x'.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
        L x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))‖ ≤
        ∫ y in G, ε / (volG + 1) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ((hint_g x').sub (hint_g x)).norm
        (integrableOn_const hG_fin.ne) hG_meas fun y hy => ?_
      rw [dif_pos hy, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf_le : |f ⟨y, hy⟩| ≤ 1 := by
        have h1 : |f ⟨y, hy⟩| ≤ ‖f‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
        exact h1.trans hf1
      exact (mul_le_mul (hdist_xy y hy).le hf_le (abs_nonneg _) hδ_pos.le).trans
        (by rw [mul_one])
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
    have hlt : volG * (ε / (volG + 1)) < ε := by
      have h1 : volG / (volG + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have h2 : volG * (ε / (volG + 1)) = ε * (volG / (volG + 1)) := by ring
      rw [h2]
      nlinarith
    exact lt_of_le_of_lt hle hlt
  have hcomp_A : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-‖T‖) ‖T‖) isCompact_Icc A
      (fun f x hf => hA_bdd f hf x) hA_equi
  have he_closed : Topology.IsClosedEmbedding e := he_iso.isClosedEmbedding
  have hpre_eq : closure (T '' closedBall 0 1) = e ⁻¹' closure A := by
    rw [he_closed.closure_image_eq]
    exact (he_iso.injective.preimage_image _).symm
  change IsCompact (closure (T '' closedBall 0 1))
  rw [hpre_eq]
  exact he_closed.isCompact_preimage hcomp_A

/-! ## 3. Friedman's truncation `K_ε` and the weakly singular operator `T_K` -/

/-- Friedman's continuous truncation `K_ε` (Friedman, §5.4, p. 197) with `β = (α + n) / 2`. -/
private noncomputable def truncKernel {n : ℕ} (K : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → ℝ) (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x - y‖ ≤ ε then
    if x = y then 0 else K x y * ‖x - y‖ ^ ((α + n) / 2) * ε ^ (-((α + n) / 2))
  else K x y

/-- `truncKernel K α ε` is continuous on `G × G` for every `ε > 0`. -/
private theorem continuousOn_truncKernel {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α ε : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ)) (hε : 0 < ε)
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    ContinuousOn (Function.uncurry (truncKernel K α ε)) (G ×ˢ G) := by
  let β : ℝ := (α + n) / 2
  have hβ_gt : α < β := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_trans hα_pos hβ_gt
  have hba_pos : 0 < β - α := sub_pos.mpr hβ_gt
  intro p hp
  by_cases hdiag : p.1 = p.2
  · -- On the diagonal `p.1 = p.2`, `truncKernel = 0` and
    -- `|truncKernel q| ≤ C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) → 0`.
    have hp0 : Function.uncurry (truncKernel K α ε) p = 0 := by
      simp [Function.uncurry, truncKernel, hdiag, hε.le]
    rw [ContinuousWithinAt, hp0, Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    let A : ℝ := C * ε ^ (-β) + 1
    have hA_pos : 0 < A := by positivity
    let δ : ℝ := min (ε / 2) ((r / A) ^ ((β - α)⁻¹) / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (by positivity) ?_
      exact div_pos (Real.rpow_pos_of_pos (div_pos hr hA_pos) _) zero_lt_two
    refine ⟨δ, hδ_pos, fun q hq hdist => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnorm_q : ‖q.1 - q.2‖ < 2 * δ := by
      have hd1 : dist q.1 p.1 < δ := (le_max_left _ _).trans_lt hdist
      have hd2 : dist q.2 p.2 < δ := (le_max_right _ _).trans_lt hdist
      rw [← dist_eq_norm]
      rw [hdiag] at hd1
      calc dist q.1 q.2 ≤ dist q.1 p.2 + dist p.2 q.2 := dist_triangle _ _ _
        _ = dist q.1 p.2 + dist q.2 p.2 := by rw [dist_comm p.2 q.2]
        _ < δ + δ := add_lt_add hd1 hd2
        _ = 2 * δ := by ring
    have hle_ε : ‖q.1 - q.2‖ ≤ ε := by
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      linarith
    by_cases hq_diag : q.1 = q.2
    · simpa [Function.uncurry, truncKernel, hq_diag, hε.le] using hr
    · have hq_pos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_diag)
      have hval : |Function.uncurry (truncKernel K α ε) q| ≤
          C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) := by
        simp only [Function.uncurry, truncKernel, ite_eq_left, ite_eq_right, hle_ε, hq_diag,
          abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg hε.le _), ↓reduceIte]
        have hKb := hK_bound q.1 hq.1 q.2 hq.2 hq_diag
        calc |K q.1 q.2| * ‖q.1 - q.2‖ ^ β * ε ^ (-β)
            ≤ (C * ‖q.1 - q.2‖ ^ (-α)) * ‖q.1 - q.2‖ ^ β * ε ^ (-β) := by
              gcongr
          _ = C * ε ^ (-β) * (‖q.1 - q.2‖ ^ (-α) * ‖q.1 - q.2‖ ^ β) := by ring
          _ = C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) := by
              rw [← Real.rpow_add hq_pos, neg_add_eq_sub]
      have hpow_lt : ‖q.1 - q.2‖ ^ (β - α) < r / A := by
        have h2 : 2 * δ ≤ (r / A) ^ ((β - α)⁻¹) := by
          have := min_le_right (ε / 2) ((r / A) ^ ((β - α)⁻¹) / 2)
          linarith
        have h3 : ‖q.1 - q.2‖ < (r / A) ^ ((β - α)⁻¹) := lt_of_lt_of_le hnorm_q h2
        calc ‖q.1 - q.2‖ ^ (β - α)
            < ((r / A) ^ ((β - α)⁻¹)) ^ (β - α) :=
              Real.rpow_lt_rpow (norm_nonneg _) h3 hba_pos
          _ = r / A := by
              rw [← Real.rpow_mul (div_pos hr hA_pos).le, inv_mul_cancel₀ hba_pos.ne',
                Real.rpow_one]
      have hCε_le : C * ε ^ (-β) ≤ A := by dsimp [A]; linarith
      calc |Function.uncurry (truncKernel K α ε) q|
          ≤ C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) := hval
        _ ≤ A * ‖q.1 - q.2‖ ^ (β - α) :=
            mul_le_mul_of_nonneg_right hCε_le (Real.rpow_nonneg (norm_nonneg _) _)
        _ < A * (r / A) := mul_lt_mul_of_pos_left hpow_lt hA_pos
        _ = r := mul_div_cancel₀ r hA_pos.ne'
  · -- Off the diagonal `p.1 ≠ p.2`, `truncKernel q = K q.1 q.2 * min 1 (‖q.1 - q.2‖ / ε) ^ β`.
    let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q => Function.uncurry K q * (min 1 (‖q.1 - q.2‖ / ε)) ^ β
    have hg_cont : ContinuousWithinAt g (G ×ˢ G) p := by
      have hK_p : ContinuousWithinAt (Function.uncurry K) (G ×ˢ G) p := by
        have hopen : IsOpen
            {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.1 ≠ q.2} :=
          isOpen_ne_fun continuous_fst continuous_snd
        have hsub : (G ×ˢ G) ∩ {q | q.1 ≠ q.2} ⊆ {q | q.1 ∈ G ∧ q.2 ∈ G ∧ q.1 ≠ q.2} :=
          fun _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
        exact (continuousWithinAt_inter (hopen.mem_nhds hdiag)).mp
          ((hK_cont p ⟨hp.1, hp.2, hdiag⟩).mono hsub)
      have hmin_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          (min 1 (‖q.1 - q.2‖ / ε)) ^ β) :=
        ((continuous_const.min ((continuous_fst.sub continuous_snd).norm.div_const ε)).rpow_const
          fun _ => Or.inr hβ_pos.le)
      exact hK_p.mul hmin_cont.continuousWithinAt
    have hformula : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        q.1 ≠ q.2 → Function.uncurry (truncKernel K α ε) q = g q := by
      intro q hq_ne
      simp only [Function.uncurry, truncKernel, g, hq_ne, ↓reduceIte]
      by_cases hle : ‖q.1 - q.2‖ ≤ ε
      · simp only [hle, ↓reduceIte, min_eq_right ((div_le_one hε).mpr hle)]
        dsimp only [β]
        rw [Real.div_rpow (norm_nonneg _) hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
        ring
      · push Not at hle
        simp only [not_le.mpr hle, ↓reduceIte, min_eq_left ((one_le_div hε).mpr hle.le),
          Real.one_rpow, mul_one]
    have hev : Function.uncurry (truncKernel K α ε) =ᶠ[𝓝[G ×ˢ G] p] g := by
      have hopen : IsOpen
          {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.1 ≠ q.2} :=
        isOpen_ne_fun continuous_fst continuous_snd
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hdiag)] with q hq_ne
      exact hformula q hq_ne
    exact hg_cont.congr_of_eventuallyEq hev (hformula p hdiag)

/-- Integrability of `y ↦ K x y * f y` on `G` for any `x ∈ G` and `f ∈ C(G, ℝ)`. -/
theorem integrableOn_weaklySingular {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ f : C(G, ℝ),
      IntegrableOn (fun y => K x y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G volume := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  intro f
  obtain ⟨R, hR⟩ := hG.isBounded.subset_closedBall x
  let R' : ℝ := max R 0 + 1
  have hG_sub : G ⊆ ball x R' := fun y hy => by
    have hd : dist y x ≤ R := mem_closedBall.mp (hR hy)
    rw [mem_ball]
    dsimp [R']
    linarith [le_max_left R 0]
  have hrpow_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) G volume := by
    have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α))
        (ball x R') volume := by
      have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x + w) volume volume :=
        measurePreserving_add_left volume x
      have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x + w) ⁻¹' ball x R' = ball 0 R' := by
        ext w; simp [mem_ball, dist_eq_norm]
      rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x), hpre]
      have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ (-α)) ∘ fun w => x + w) =
          fun w => ‖w‖ ^ (-α) := by ext w; simp [norm_neg]
      rw [hcomp]
      exact integrableOn_ball_rpow_neg hα_pos hα_lt
    exact hball.mono_set hG_sub
  have hmeas_Kx : AEStronglyMeasurable (fun y => K x y) (volume.restrict G) := by
    have hcont_off : ContinuousOn (fun y => K x y) (G \ {x}) :=
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨hx, hy.1, Ne.symm hy.2⟩
    have hmeas_off : AEStronglyMeasurable (fun y => K x y) (volume.restrict (G \ {x})) :=
      hcont_off.aestronglyMeasurable (hG.isClosed.measurableSet.diff (measurableSet_singleton x))
    have hvol_x : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      have hn : 0 < n := by
        by_contra h
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
        subst hn0
        simp only [Nat.cast_zero] at hα_lt
        linarith
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact measure_singleton x
    have hrestrict_eq : volume.restrict (G \ {x}) = volume.restrict G :=
      Measure.restrict_congr_set (diff_ae_eq_self.mpr (measure_mono_null inter_subset_right hvol_x))
    rwa [← hrestrict_eq]
  have hmeas_f : AEStronglyMeasurable (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0)
      (volume.restrict G) := by
    have hf_cont : ContinuousOn (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0) G := by
      intro y hy
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro r hr
      obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
      refine ⟨η, hη, fun y' hy' hdist => ?_⟩
      simp only [dif_pos hy, dif_pos hy']
      exact hfη ⟨y', hy'⟩ hdist
    exact hf_cont.aestronglyMeasurable hG.isClosed.measurableSet
  refine (hrpow_int.const_mul (C * ‖f‖)).mono' (hmeas_Kx.mul hmeas_f) ?_
  have hvol_x : volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      subst hn0
      simp only [Nat.cast_zero] at hα_lt
      linarith
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact measure_singleton x
  have hae_ne : ∀ᵐ y ∂(volume.restrict G), y ≠ x := by
    rw [ae_iff]
    have hsub : {y | ¬y ≠ x} ⊆ {x} := fun y hy => by simpa using hy
    exact measure_mono_null hsub
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hvol_x])) zero_le)
  filter_upwards [ae_restrict_mem hG.isClosed.measurableSet, hae_ne] with y hy hne
  rw [dif_pos hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hf_le : |f ⟨y, hy⟩| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
  have hKb := hK_bound x hx y hy hne.symm
  calc |K x y| * |f ⟨y, hy⟩|
      ≤ (C * ‖x - y‖ ^ (-α)) * ‖f‖ :=
        mul_le_mul hKb hf_le (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
    _ = C * ‖f‖ * ‖x - y‖ ^ (-α) := by ring

/-- Uniform difference bound between the weakly singular operator and its `ε`-truncation
(Friedman, §5.4, eq. (5.4.2), p. 197). -/
private theorem weaklySingular_trunc_diff_bound {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α ε : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ)) (hε : 0 < ε)
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ (f : C(G, ℝ)) (x : G),
      |(∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) -
        contKernelCLM hG (continuousOn_truncKernel hC hα_pos hα_lt hε hK_cont hK_bound) f x| ≤
        C * (∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α)) *
          ε ^ ((n : ℝ) - α) * ‖f‖ := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  intro f x
  have hL := continuousOn_truncKernel hC hα_pos hα_lt hε hK_cont hK_bound
  have hint_K := integrableOn_weaklySingular hG hC hα_pos hα_lt hK_cont hK_bound x.2 f
  have hint_L : IntegrableOn (fun y => truncKernel K α ε x.1 y *
      (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) G volume := by
    have hLz : ContinuousOn (fun y => truncKernel K α ε x.1 y) G := by
      have h1 : ContinuousOn (fun y => Function.uncurry (truncKernel K α ε) (x.1, y)) G :=
        hL.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨x.2, hy⟩
      exact h1
    have hf_ext : ContinuousOn (fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0) G := by
      intro y hy
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro r hr
      obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
      refine ⟨η, hη, fun y' hy' hdist => ?_⟩
      simp only [dite_eq_left, hy, hy', ↓reduceDIte]
      exact hfη ⟨y', hy'⟩ hdist
    exact (hLz.mul hf_ext).integrableOn_compact hG
  rw [contKernelCLM_apply hG hL f x, ← integral_sub hint_K hint_L, ← Real.norm_eq_abs]
  have hvol_x : volume ({x.1} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      subst hn0
      simp only [Nat.cast_zero] at hα_lt
      linarith
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact measure_singleton x.1
  have hβ_pos : 0 < (α + n) / 2 := by linarith
  have hpt_zero : ∀ y ∈ G \ closedBall x.1 ε,
      K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
        truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) = 0 := by
    intro y hy
    have hgt : ¬‖x.1 - y‖ ≤ ε := by
      intro hle
      exact hy.2 (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hle)
    simp [truncKernel, hgt]
  have hsub_ball : G ∩ closedBall x.1 ε ⊆ G := inter_subset_left
  have hres : (∫ y in G, (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
        truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))) =
      ∫ y in G ∩ closedBall x.1 ε, (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
        truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hG.isClosed.measurableSet.nullMeasurableSet
      hsub_ball ?_
    filter_upwards with y hy
    exact hpt_zero y ⟨hy.1, fun hc => hy.2 ⟨hy.1, hc⟩⟩
  rw [hres]
  have hint_rpow_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
      C * ‖f‖ * ‖x.1 - y‖ ^ (-α)) (G ∩ ball x.1 (2 * ε)) volume := by
    have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x.1 - y‖ ^ (-α))
        (ball x.1 (2 * ε)) volume := by
      have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x.1 + w) volume volume :=
        measurePreserving_add_left volume x.1
      have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x.1 + w) ⁻¹' ball x.1 (2 * ε) =
          ball 0 (2 * ε) := by ext w; simp [mem_ball, dist_eq_norm]
      rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x.1), hpre]
      have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x.1 - y‖ ^ (-α)) ∘ fun w => x.1 + w) =
          fun w => ‖w‖ ^ (-α) := by ext w; simp [norm_neg]
      rw [hcomp]
      exact integrableOn_ball_rpow_neg hα_pos hα_lt
    exact (hball.mono_set inter_subset_right).const_mul (C * ‖f‖)
  -- Actually, use `ball x.1 (ε + δ)` or directly `closedBall x.1 ε` = a.e. `ball x.1 ε`!
  -- Wait: on `G ∩ closedBall x.1 ε`, `‖x.1 - y‖ ≤ ε`, and on `sphere x.1 ε` (`‖x.1 - y‖ = ε`),
  -- `K x.1 y - truncKernel K α ε x.1 y = K x.1 y * (1 - 1) = 0`! So it vanishes on the sphere too!
  have hres_open : (∫ y in G ∩ closedBall x.1 ε,
        (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
          truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))) =
      ∫ y in G ∩ ball x.1 ε,
        (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
          truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (hG.isClosed.measurableSet.inter measurableSet_closedBall).nullMeasurableSet
      (inter_subset_inter_right G ball_subset_closedBall) ?_
    filter_upwards with y hy
    have hle : ‖x.1 - y‖ ≤ ε := by
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.1.2
    have hnotlt : ¬‖x.1 - y‖ < ε := fun hlt =>
      hy.2 ⟨hy.1.1, by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hlt⟩
    have heq : ‖x.1 - y‖ = ε := le_antisymm hle (not_lt.mp hnotlt)
    have hne : x.1 ≠ y := fun h => by subst h; simp at heq; linarith
    simp only [truncKernel, heq, le_refl, ↓reduceIte, hne, mul_assoc,
      ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one, sub_self]
  rw [hres_open]
  have hint_rpow_open : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
      C * ‖f‖ * ‖x.1 - y‖ ^ (-α)) (G ∩ ball x.1 ε) volume :=
    hint_rpow_ball.mono_set (inter_subset_inter_right G (ball_subset_ball (by linarith)))
  have hle_int : ‖∫ y in G ∩ ball x.1 ε,
        (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
          truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))‖ ≤
      ∫ y in G ∩ ball x.1 ε, C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((hint_K.sub hint_L).mono_set inter_subset_left).norm hint_rpow_open ?_
    have hae_ne : ∀ᵐ y ∂(volume.restrict (G ∩ ball x.1 ε)), y ≠ x.1 := by
      rw [ae_iff]
      have hsub : {y | ¬y ≠ x.1} ⊆ {x.1} := fun y hy => by simpa using hy
      exact measure_mono_null hsub
        (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hvol_x])) zero_le)
    filter_upwards [ae_restrict_mem (hG.isClosed.measurableSet.inter isOpen_ball.measurableSet),
      hae_ne] with y hy hne
    have hle : ‖x.1 - y‖ ≤ ε := by
      have hlt : ‖x.1 - y‖ < ε := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
      exact hlt.le
    have hne' : x.1 ≠ y := hne.symm
    rw [dif_pos hy.1, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hfactor : |K x.1 y - truncKernel K α ε x.1 y| ≤ C * ‖x.1 - y‖ ^ (-α) := by
      simp only [truncKernel, if_pos hle, if_neg hne']
      have h1 : K x.1 y - K x.1 y * ‖x.1 - y‖ ^ ((α + n) / 2) * ε ^ (-((α + n) / 2)) =
          K x.1 y * (1 - (‖x.1 - y‖ / ε) ^ ((α + n) / 2)) := by
        rw [Real.div_rpow (norm_nonneg _) hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
        ring
      rw [h1, abs_mul]
      have hratio_nn : 0 ≤ (‖x.1 - y‖ / ε) ^ ((α + n) / 2) :=
        Real.rpow_nonneg (div_nonneg (norm_nonneg _) hε.le) _
      have hratio_le1 : (‖x.1 - y‖ / ε) ^ ((α + n) / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (norm_nonneg _) hε.le) ((div_le_one hε).mpr hle) hβ_pos.le
      have habs1 : |1 - (‖x.1 - y‖ / ε) ^ ((α + n) / 2)| =
          1 - (‖x.1 - y‖ / ε) ^ ((α + n) / 2) := abs_of_nonneg (by linarith)
      rw [habs1]
      have hKb := hK_bound x.1 x.2 y hy.1 hne'
      calc |K x.1 y| * (1 - (‖x.1 - y‖ / ε) ^ ((α + n) / 2))
          ≤ |K x.1 y| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |K x.1 y| := mul_one _
        _ ≤ C * ‖x.1 - y‖ ^ (-α) := hKb
    have hf_le : |f ⟨y, hy.1⟩| ≤ ‖f‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy.1⟩
    calc |K x.1 y - truncKernel K α ε x.1 y| * |f ⟨y, hy.1⟩|
        ≤ (C * ‖x.1 - y‖ ^ (-α)) * ‖f‖ :=
          mul_le_mul hfactor hf_le (abs_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
      _ = C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := by ring
  calc ‖∫ y in G ∩ ball x.1 ε,
          (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) -
            truncKernel K α ε x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0))‖
      ≤ ∫ y in G ∩ ball x.1 ε, C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := hle_int
    _ = C * ‖f‖ * ∫ y in G ∩ ball x.1 ε, ‖x.1 - y‖ ^ (-α) := integral_const_mul _ _
    _ ≤ C * ‖f‖ * ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) ε, ‖w‖ ^ (-α) :=
        mul_le_mul_of_nonneg_left (setIntegral_rpow_neg_le_ball hα_pos hα_lt x.1)
          (mul_nonneg hC (norm_nonneg f))
    _ = C * ‖f‖ * (ε ^ ((n : ℝ) - α) *
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α)) := by
        rw [integral_ball_rpow_neg_scaling hε]
    _ = C * (∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α)) *
          ε ^ ((n : ℝ) - α) * ‖f‖ := by ring

/-- **Weakly singular integral operator on `C(G, ℝ)`** (Friedman, §5.4, Theorem 5.4.1 and
Problem 5.4.1, pp. 197–199): for compact `G ⊆ EuclideanSpace ℝ (Fin n)` and a kernel `K`
continuous off the diagonal on `G × G` with `|K x y| ≤ C * ‖x - y‖ ^ (-α)`, `0 < α < n`,
`(T f)(x) = ∫ y in G, K x y * f y` defines a bounded linear operator `C(G, ℝ) →L[ℝ] C(G, ℝ)`. -/
noncomputable def weaklySingularIntegralOp {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    C(G, ℝ) →L[ℝ] C(G, ℝ) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
  let I₁ : ℝ := ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  -- Continuity of `x ↦ ∫ y in G, K x y * f y` on `G` as uniform limit of `T_{K_{1/(k+1)}} f`.
  have hcont_f : ∀ f : C(G, ℝ), Continuous (fun x : G =>
      ∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
    intro f
    let seq : ℕ → G → ℝ := fun k x =>
      contKernelCLM hG (continuousOn_truncKernel hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound) f x
    have hseq_cont : ∀ k, Continuous (seq k) := fun k =>
      (contKernelCLM hG (continuousOn_truncKernel hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound) f).continuous
    have hunif : TendstoUniformly seq
        (fun x : G => ∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hlim : Tendsto (fun k : ℕ =>
          C * I₁ * (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) - α) * ‖f‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1)) ^ ((n : ℝ) - α))
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα_lt).ne'] using
            (Real.continuousAt_rpow_const 0 ((n : ℝ) - α)
              (Or.inr (sub_pos.mpr hα_lt).le)).tendsto.comp h1
        simpa only [mul_zero, zero_mul] using (h2.const_mul (C * I₁)).mul_const ‖f‖
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk x
      rw [Real.dist_eq]
      have hdiff := weaklySingular_trunc_diff_bound hG hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound f x
      exact lt_of_le_of_lt hdiff hk
    exact hunif.continuous (Filter.Eventually.of_forall hseq_cont).frequently
  -- Uniform operator bound using `G ⊆ ball x D`.
  have hG_bdd := hG.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := hG_bdd.choose
  have hR : G ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hG_bdd.choose_spec
  let D : ℝ := 2 * max R 0 + 1
  have hD_pos : 0 < D := by positivity
  refine LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun x => ∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0), hcont_f f⟩
      map_add' := fun f g => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hint_f := integrableOn_weaklySingular hG hC hα_pos hα_lt hK_cont hK_bound x.2 f
        have hint_g := integrableOn_weaklySingular hG hC hα_pos hα_lt hK_cont hK_bound x.2 g
        have hpt : ∀ y ∈ G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ + g ⟨y, hy⟩ else 0) =
            K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) +
              K x.1 y * (if hy : y ∈ G then g ⟨y, hy⟩ else 0) := by
          intro y hy; simp only [dif_pos hy]; ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_add hint_f hint_g]
      map_smul' := fun c f => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpt : ∀ y ∈ G, K x.1 y * (if hy : y ∈ G then c * f ⟨y, hy⟩ else 0) =
            c * (K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)) := by
          intro y hy; simp only [dif_pos hy]; ring
        rw [setIntegral_congr_fun hG_meas hpt, integral_const_mul] }
    (C * I₁ * D ^ ((n : ℝ) - α)) fun f => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have hG_sub : G ⊆ G ∩ ball x.1 D := fun y hy => by
        refine ⟨hy, ?_⟩
        rw [mem_ball]
        have hxR : dist x.1 0 ≤ R := mem_closedBall.mp (hR x.2)
        have hyR : dist y 0 ≤ R := mem_closedBall.mp (hR hy)
        have hdist : dist y x.1 ≤ 2 * max R 0 := by
          calc dist y x.1 ≤ dist y 0 + dist 0 x.1 := dist_triangle _ _ _
            _ = dist y 0 + dist x.1 0 := by rw [dist_comm 0 x.1]
            _ ≤ R + R := add_le_add hyR hxR
            _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
        dsimp [D]; linarith
      have hint_f := integrableOn_weaklySingular hG hC hα_pos hα_lt hK_cont hK_bound x.2 f
      have hvol_x : volume ({x.1} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
        have hn : 0 < n := by
          by_contra h
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
          subst hn0
          simp only [Nat.cast_zero] at hα_lt
          linarith
        haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact measure_singleton x.1
      have hrpow_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
          C * ‖f‖ * ‖x.1 - y‖ ^ (-α)) (G ∩ ball x.1 D) volume := by
        have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖x.1 - y‖ ^ (-α))
            (ball x.1 D) volume := by
          have hmp :
              MeasurePreserving (fun w : EuclideanSpace ℝ (Fin n) => x.1 + w) volume volume :=
            measurePreserving_add_left volume x.1
          have hpre : (fun w : EuclideanSpace ℝ (Fin n) => x.1 + w) ⁻¹' ball x.1 D =
              ball 0 D := by ext w; simp [mem_ball, dist_eq_norm]
          rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x.1), hpre]
          have hcomp : ((fun y : EuclideanSpace ℝ (Fin n) => ‖x.1 - y‖ ^ (-α)) ∘ fun w => x.1 + w) =
              fun w => ‖w‖ ^ (-α) := by ext w; simp [norm_neg]
          rw [hcomp]
          exact integrableOn_ball_rpow_neg hα_pos hα_lt
        exact (hball.mono_set inter_subset_right).const_mul (C * ‖f‖)
      have hG_eq : G ∩ ball x.1 D = G := Subset.antisymm inter_subset_left hG_sub
      rw [hG_eq] at hrpow_int
      have hle : ‖∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)‖ ≤
          ∫ y in G, C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_ae hint_f.norm hrpow_int ?_
        have hae_ne : ∀ᵐ y ∂(volume.restrict G), y ≠ x.1 := by
          rw [ae_iff]
          have hsub : {y | ¬y ≠ x.1} ⊆ {x.1} := fun y hy => by simpa using hy
          exact measure_mono_null hsub
            (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp [hvol_x])) zero_le)
        filter_upwards [ae_restrict_mem hG_meas, hae_ne] with y hy hne
        rw [dif_pos hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hf_le : |f ⟨y, hy⟩| ≤ ‖f‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
        calc |K x.1 y| * |f ⟨y, hy⟩|
            ≤ (C * ‖x.1 - y‖ ^ (-α)) * ‖f‖ :=
              mul_le_mul (hK_bound x.1 x.2 y hy hne.symm) hf_le (abs_nonneg _)
                (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
          _ = C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := by ring
      calc ‖∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0)‖
          ≤ ∫ y in G, C * ‖f‖ * ‖x.1 - y‖ ^ (-α) := hle
        _ = C * ‖f‖ * ∫ y in G ∩ ball x.1 D, ‖x.1 - y‖ ^ (-α) := by
            rw [hG_eq, integral_const_mul]
        _ ≤ C * ‖f‖ * ∫ w in ball (0 : EuclideanSpace ℝ (Fin n)) D, ‖w‖ ^ (-α) :=
            mul_le_mul_of_nonneg_left (setIntegral_rpow_neg_le_ball hα_pos hα_lt x.1)
              (mul_nonneg hC (norm_nonneg f))
        _ = C * ‖f‖ * (D ^ ((n : ℝ) - α) * I₁) := by
            rw [integral_ball_rpow_neg_scaling hD_pos]
        _ = C * I₁ * D ^ ((n : ℝ) - α) * ‖f‖ := by ring

/-- Pointwise evaluation formula for `weaklySingularIntegralOp`. -/
theorem weaklySingularIntegralOp_apply {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    ∀ (f : C(G, ℝ)) (x : G),
      weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound f x =
        ∫ y in G, K x.1 y * (if hy : y ∈ G then f ⟨y, hy⟩ else 0) :=
  fun _ _ => rfl

/-- **Friedman, Theorem 5.4.1 (first part) and Problem 5.4.1 (pp. 197–199)**:
for a compact set `G ⊆ EuclideanSpace ℝ (Fin n)` and a weakly singular kernel `K` continuous off
the diagonal on `G × G` with `|K x y| ≤ C * ‖x - y‖ ^ (-α)` (`0 < α < n`), the integral operator
`weaklySingularIntegralOp` on `C(G, ℝ)` is compact (`IsCompactOperator`). -/
theorem isCompactOperator_weaklySingularIntegralOp {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : IsCompact G) {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < (n : ℝ))
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ G ∧ p.2 ∈ G ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
    IsCompactOperator (weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound) := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let T := weaklySingularIntegralOp hG hC hα_pos hα_lt hK_cont hK_bound
  let Tseq : ℕ → C(G, ℝ) →L[ℝ] C(G, ℝ) := fun k =>
    contKernelCLM hG (continuousOn_truncKernel hC hα_pos hα_lt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound)
  have hcomp : ∀ k, IsCompactOperator (Tseq k) := fun k =>
    isCompactOperator_contKernelCLM hG (continuousOn_truncKernel hC hα_pos hα_lt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound)
  let I₁ : ℝ := ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖z‖ ^ (-α)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have htend : Tendsto Tseq atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖Tseq k - T‖ ≤ C * I₁ * (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) - α) := by
      intro k
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change |(Tseq k f x) - (T f x)| ≤ _
      rw [abs_sub_comm]
      exact weaklySingular_trunc_diff_bound hG hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound f x
    have hlim : Tendsto (fun k : ℕ => C * I₁ * (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) - α))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1)) ^ ((n : ℝ) - α)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα_lt).ne'] using
          (Real.continuousAt_rpow_const 0 ((n : ℝ) - α)
            (Or.inr (sub_pos.mpr hα_lt).le)).tendsto.comp h1
      simpa only [mul_zero] using h2.const_mul (C * I₁)
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hlim
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hcomp)

end AnalysisBase.FunctionalAnalysis
