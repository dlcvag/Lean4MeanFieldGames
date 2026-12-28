/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Consistency of Riemann and Lebesgue Integrals and Lebesgue's Criterion

This file proves the two theorems in Section 2.11 of Avner Friedman, *Foundations of Modern
Analysis* (Dover, 1982), printed p. 62 (PDF p. 35), characterizing Riemann integrability on a
compact interval `[a, b]` (`a < b`) of the real line and relating the Riemann integral to the
Lebesgue integral:

* `AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable` (Theorem 2.11.2, p. 62):
  every Riemann-integrable function `f : ℝ → ℝ` on `[a, b]` (`a < b`) is Lebesgue-integrable on
  `[a, b]`, and its Riemann integral equals its Lebesgue integral `∫ x in Icc a b, f x`.
* `AnalysisBase.Lp.riemannIntegrable_iff_continuousWithinAt_ae` (Theorem 2.11.1, p. 62):
  Lebesgue's criterion for Riemann integrability — a bounded function `f : ℝ → ℝ` on `[a, b]`
  (`a < b`) is Riemann-integrable if and only if it is continuous within `[a, b]` almost
  everywhere with respect to restricted Lebesgue measure on `[a, b]`.

Riemann integrability and the Riemann integral are expressed via Mathlib's `BoxIntegral` API with
`BoxIntegral.IntegrationParams.Riemann` and `BoxIntegral.BoxAdditiveMap.volume` on the
one-dimensional box `⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩`. Supporting lemmas establish
the box-level characterization on `BoxIntegral.Box ι` first, including automatic boundedness of
Riemann-integrable functions on `Box.Icc I`.
-/

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ## Box-level properties of Riemann-integrable functions -/

private theorem closure_box_coe_eq_Icc {ι : Type*} (I : BoxIntegral.Box ι) :
    closure (I : Set (ι → ℝ)) = BoxIntegral.Box.Icc I := by
  rw [BoxIntegral.Box.coe_eq_pi, BoxIntegral.Box.Icc_eq_pi, closure_pi_set]
  exact Set.pi_congr rfl fun i _ => closure_Ioc (I.lower_ne_upper i)

private theorem isOpen_box_Ioo {ι : Type*} [Finite ι] (I : BoxIntegral.Box ι) :
    IsOpen (BoxIntegral.Box.Ioo I) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem volume_box_pos {ι : Type*} [Fintype ι] (J : BoxIntegral.Box ι) :
    0 < (volume (J : Set (ι → ℝ))).toReal := by
  rw [BoxIntegral.Box.volume_apply']
  exact Finset.prod_pos fun i _ => sub_pos.mpr (J.lower_lt_upper i)

/-- If `f` is Riemann-integrable on a box `I`, then for every `ε > 0` there exists a partition `π`
of `I` such that *any* choice of Henstock tags `t J ∈ Box.Icc J` produces a Riemann sum within `ε`
of the Riemann integral. -/
private theorem exists_partition_forall_tag_dist_le {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → E}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : BoxIntegral.Prepartition I, π.IsPartition ∧
      ∀ t : BoxIntegral.Box ι → (ι → ℝ), (∀ J ∈ π.boxes, t J ∈ BoxIntegral.Box.Icc J) →
        dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t J))
          (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
            BoxIntegral.BoxAdditiveMap.volume) ≤ ε := by
  classical
  set c : ℝ≥0 := I.distortion
  set r := hf.convergenceR ε c
  have hr_cond : BoxIntegral.IntegrationParams.Riemann.RCond r := hf.convergenceR_cond ε c
  have hr_const : ∀ x, r x = r 0 := hr_cond rfl
  set r_half : (ι → ℝ) → Ioi (0 : ℝ) :=
    fun _ => ⟨(r 0 : ℝ) / 2, Set.mem_Ioi.mpr (half_pos (r 0).2)⟩
  obtain ⟨π₀, hπ₀_base, hπ₀_part⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I le_rfl r_half
  refine ⟨π₀.toPrepartition, hπ₀_part, fun t ht => ?_⟩
  let t' : BoxIntegral.Box ι → (ι → ℝ) := fun J => if J ∈ π₀.boxes then t J else I.upper
  have ht'_Icc : ∀ J, t' J ∈ BoxIntegral.Box.Icc I := by
    intro J
    dsimp only [t']
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem hJ) (ht J hJ)
    · exact I.upper_mem_Icc
  let πt : BoxIntegral.TaggedPrepartition I := ⟨π₀.toPrepartition, t', ht'_Icc⟩
  have hπt_hen : πt.IsHenstock := by
    intro J hJ
    have hJ_boxes : J ∈ π₀.boxes := hJ
    change (if J ∈ π₀.boxes then t J else I.upper) ∈ BoxIntegral.Box.Icc J
    split_ifs
    exact ht J hJ_boxes
  have hπt_sub : πt.IsSubordinate r := by
    intro J hJ z hz
    have hJ_boxes : J ∈ π₀.boxes := hJ
    have hdiam : Metric.diam (BoxIntegral.Box.Icc J) ≤ (r 0 : ℝ) := by
      have hd := hπ₀_base.isSubordinate.diam_le hJ_boxes
      change Metric.diam (BoxIntegral.Box.Icc J) ≤ 2 * ((r 0 : ℝ) / 2) at hd
      linarith
    have htag_mem : πt.tag J ∈ BoxIntegral.Box.Icc J := hπt_hen J hJ
    rw [Metric.mem_closedBall, hr_const (πt.tag J)]
    exact (Metric.dist_le_diam_of_mem J.isBounded_Icc hz htag_mem).trans hdiam
  have hπt_mem : BoxIntegral.IntegrationParams.Riemann.MemBaseSet I c r πt :=
    ⟨hπt_sub, fun _ => hπt_hen, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  have hdist := hf.dist_integralSum_integral_le_of_memBaseSet hε hπt_mem hπ₀_part
  convert hdist using 2
  change (∑ J ∈ π₀.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t J)) =
    ∑ J ∈ π₀.boxes, BoxIntegral.BoxAdditiveMap.volume J
      (f (if J ∈ π₀.boxes then t J else I.upper))
  refine Finset.sum_congr rfl fun J hJ => ?_
  split_ifs
  rfl

/-- Every function that is Riemann-integrable on a box `I` is bounded on the closed box
`Box.Icc I`. -/
theorem isBounded_image_Icc_of_boxIntegrable_riemann {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → E}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    Bornology.IsBounded (f '' BoxIntegral.Box.Icc I) := by
  classical
  obtain ⟨π, hπ_part, hπ_est⟩ := exists_partition_forall_tag_dist_le hf zero_lt_one
  have hIcc_cov : BoxIntegral.Box.Icc I = ⋃ J ∈ π.boxes, BoxIntegral.Box.Icc J := by
    calc BoxIntegral.Box.Icc I
        = closure (I : Set (ι → ℝ)) := (closure_box_coe_eq_Icc I).symm
      _ = closure π.iUnion := by rw [hπ_part.iUnion_eq]
      _ = closure (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) := rfl
      _ = ⋃ J ∈ π.boxes, closure (J : Set (ι → ℝ)) :=
          π.boxes.closure_biUnion fun J => (J : Set (ι → ℝ))
      _ = ⋃ J ∈ π.boxes, BoxIntegral.Box.Icc J :=
          Set.iUnion₂_congr fun J _ => closure_box_coe_eq_Icc J
  have hbox_bound : ∀ J₀ ∈ π.boxes, ∀ x ∈ BoxIntegral.Box.Icc J₀,
      ‖f x‖ ≤ ‖f J₀.upper‖ + 2 / (volume (J₀ : Set (ι → ℝ))).toReal := by
    intro J₀ hJ₀ x hx
    let t₀ : BoxIntegral.Box ι → (ι → ℝ) := fun J => J.upper
    let t₁ : BoxIntegral.Box ι → (ι → ℝ) := fun J => if J = J₀ then x else J.upper
    have ht₀ : ∀ J ∈ π.boxes, t₀ J ∈ BoxIntegral.Box.Icc J := fun J _ => J.upper_mem_Icc
    have ht₁ : ∀ J ∈ π.boxes, t₁ J ∈ BoxIntegral.Box.Icc J := by
      intro J _
      dsimp only [t₁]
      split_ifs with hJJ₀
      · exact hJJ₀ ▸ hx
      · exact J.upper_mem_Icc
    have hd₀ := hπ_est t₀ ht₀
    have hd₁ := hπ_est t₁ ht₁
    have hdiff : dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
        (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₀ J)) ≤ 2 := by
      calc dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
            (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₀ J))
          ≤ dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
              (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
                BoxIntegral.BoxAdditiveMap.volume) +
            dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₀ J))
              (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
                BoxIntegral.BoxAdditiveMap.volume) := dist_triangle_right _ _ _
        _ ≤ 1 + 1 := add_le_add hd₁ hd₀
        _ = 2 := by norm_num
    have hsum_eq :
        (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J)) -
          (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₀ J)) =
          (volume (J₀ : Set (ι → ℝ))).toReal • (f x - f J₀.upper) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ J ∈ π.boxes,
          (volume (J : Set (ι → ℝ))).toReal • f (t₁ J) -
            (volume (J : Set (ι → ℝ))).toReal • f (t₀ J) =
          if J = J₀ then (volume (J₀ : Set (ι → ℝ))).toReal • (f x - f J₀.upper) else 0 := by
        intro J _
        dsimp only [t₁, t₀]
        split_ifs with hJJ₀
        · subst hJJ₀; rw [smul_sub]
        · exact sub_self _
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' π.boxes J₀]
      split_ifs
      rfl
    rw [dist_eq_norm, hsum_eq, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hdiff
    have hv_pos : 0 < (volume (J₀ : Set (ι → ℝ))).toReal := volume_box_pos J₀
    have hsub_le : ‖f x - f J₀.upper‖ ≤ 2 / (volume (J₀ : Set (ι → ℝ))).toReal :=
      (le_div_iff₀' hv_pos).mpr hdiff
    have htri : ‖f x‖ ≤ ‖f x - f J₀.upper‖ + ‖f J₀.upper‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f x - f J₀.upper) (f J₀.upper)
    linarith
  let g_bound : BoxIntegral.Box ι → ℝ :=
    fun J => ‖f J.upper‖ + 2 / (volume (J : Set (ι → ℝ))).toReal
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ J ∈ π.boxes, g_bound J, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hIcc_cov, Set.mem_iUnion₂] at hx
  obtain ⟨J₀, hJ₀, hxJ₀⟩ := hx
  refine (hbox_bound J₀ hJ₀ x hxJ₀).trans ?_
  exact Finset.single_le_sum (f := g_bound)
    (fun J _ => add_nonneg (norm_nonneg _) (div_nonneg zero_le_two ENNReal.toReal_nonneg)) hJ₀

/-- Every real-valued function that is Riemann-integrable on a box `I` is continuous within
`Box.Icc I` at almost every point of `Box.Icc I`. -/
theorem continuousWithinAt_ae_of_boxIntegrable_riemann {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    ∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc I),
      ContinuousWithinAt f (BoxIntegral.Box.Icc I) x := by
  classical
  let E_set : ℕ → Set (ι → ℝ) := fun n =>
    {x ∈ BoxIntegral.Box.Icc I |
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) < oscillationWithin f (BoxIntegral.Box.Icc I) x}
  have hE_null : ∀ n : ℕ, volume (E_set n) = 0 := by
    intro n
    set η : ℝ := 1 / ((n : ℝ) + 1)
    have hη : 0 < η := by positivity
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    rw [zero_add]
    set ε : ℝ := (δ : ℝ) * η / 2
    have hε : 0 < ε := by
      have hδ' : (0 : ℝ) < δ := mod_cast hδ
      positivity
    obtain ⟨π, hπ_part, hπ_est⟩ := exists_partition_forall_tag_dist_le hf hε
    let B_bad : Finset (BoxIntegral.Box ι) :=
      {J ∈ π.boxes | (BoxIntegral.Box.Ioo J ∩ E_set n).Nonempty}
    have hB_sub : B_bad ⊆ π.boxes := Finset.filter_subset _ _
    have hex_pair : ∀ J ∈ B_bad, ∃ u v : ι → ℝ,
        u ∈ BoxIntegral.Box.Icc J ∧ v ∈ BoxIntegral.Box.Icc J ∧ η < f u - f v := by
      intro J hJ
      have hJ_mem := Finset.mem_filter.mp hJ
      obtain ⟨x₀, hx₀J, hx₀E⟩ := hJ_mem.2
      have hIcc_nhds : BoxIntegral.Box.Icc J ∈ 𝓝[BoxIntegral.Box.Icc I] x₀ :=
        nhdsWithin_le_nhds
          (Filter.mem_of_superset ((isOpen_box_Ioo J).mem_nhds hx₀J) J.Ioo_subset_Icc)
      have hosc_le : oscillationWithin f (BoxIntegral.Box.Icc I) x₀ ≤
          Metric.ediam (f '' BoxIntegral.Box.Icc J) :=
        biInf_le _ (Filter.image_mem_map hIcc_nhds)
      have hlt_ediam : ENNReal.ofReal η < Metric.ediam (f '' BoxIntegral.Box.Icc J) :=
        hx₀E.2.trans_le hosc_le
      have hex_yz : ∃ y ∈ BoxIntegral.Box.Icc J, ∃ z ∈ BoxIntegral.Box.Icc J,
          ENNReal.ofReal η < edist (f y) (f z) := by
        by_contra! hle
        exact (Metric.ediam_image_le_iff.mpr hle).not_gt hlt_ediam
      obtain ⟨y, hyJ, z, hzJ, hyz⟩ := hex_yz
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le] at hyz
      rcases le_total (f z) (f y) with hzy | hyz_le
      · refine ⟨y, z, hyJ, hzJ, ?_⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hzy)] at hyz
      · refine ⟨z, y, hzJ, hyJ, ?_⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyz_le)] at hyz
        exact hyz
    choose u_tag v_tag hu_mem hv_mem huv_gt using hex_pair
    let t₁ : BoxIntegral.Box ι → (ι → ℝ) := fun J => if h : J ∈ B_bad then u_tag J h else J.upper
    let t₂ : BoxIntegral.Box ι → (ι → ℝ) := fun J => if h : J ∈ B_bad then v_tag J h else J.upper
    have ht₁ : ∀ J ∈ π.boxes, t₁ J ∈ BoxIntegral.Box.Icc J := by
      intro J _
      dsimp only [t₁]
      split_ifs with hJ
      · exact hu_mem J hJ
      · exact J.upper_mem_Icc
    have ht₂ : ∀ J ∈ π.boxes, t₂ J ∈ BoxIntegral.Box.Icc J := by
      intro J _
      dsimp only [t₂]
      split_ifs with hJ
      · exact hv_mem J hJ
      · exact J.upper_mem_Icc
    have hsum_diff_le :
        (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J)) -
          (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₂ J)) ≤ 2 * ε := by
      have hd₁ := hπ_est t₁ ht₁
      have hd₂ := hπ_est t₂ ht₂
      have hdist : dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
          (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₂ J)) ≤ 2 * ε := by
        calc dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
              (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₂ J))
            ≤ dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J))
                (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
                  BoxIntegral.BoxAdditiveMap.volume) +
              dist (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₂ J))
                (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
                  BoxIntegral.BoxAdditiveMap.volume) := dist_triangle_right _ _ _
          _ ≤ ε + ε := add_le_add hd₁ hd₂
          _ = 2 * ε := (two_mul ε).symm
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans hdist
    have hsum_bad_le : (∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal) * η ≤ 2 * ε := by
      rw [Finset.sum_mul]
      calc ∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal * η
          ≤ ∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal * (f (t₁ J) - f (t₂ J)) := by
            refine Finset.sum_le_sum fun J hJ => ?_
            dsimp only [t₁, t₂]
            split_ifs
            exact mul_le_mul_of_nonneg_left (huv_gt J hJ).le ENNReal.toReal_nonneg
        _ = (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₁ J)) -
              (∑ J ∈ π.boxes, (volume (J : Set (ι → ℝ))).toReal • f (t₂ J)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hB_sub]
            have hzero : ∑ J ∈ π.boxes \ B_bad,
                ((volume (J : Set (ι → ℝ))).toReal • f (t₁ J) -
                  (volume (J : Set (ι → ℝ))).toReal • f (t₂ J)) = 0 := by
              refine Finset.sum_eq_zero fun J hJ => ?_
              have hJnot : J ∉ B_bad := (Finset.mem_sdiff.mp hJ).2
              dsimp only [t₁, t₂]
              split_ifs
              exact sub_self _
            rw [hzero, zero_add]
            refine Finset.sum_congr rfl fun J _ => ?_
            simp [smul_eq_mul, mul_sub]
        _ ≤ 2 * ε := hsum_diff_le
    have hvol_bad_real : ∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal ≤ (δ : ℝ) := by
      have hdiv : ∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal ≤ 2 * ε / η :=
        (le_div_iff₀ hη).mpr hsum_bad_le
      have heq : 2 * ε / η = (δ : ℝ) := by
        dsimp only [ε]
        field_simp
      linarith
    have hcover : E_set n ⊆
        (BoxIntegral.Box.Icc I \ (I : Set (ι → ℝ))) ∪
          (⋃ J ∈ π.boxes, ((J : Set (ι → ℝ)) \ BoxIntegral.Box.Ioo J)) ∪
          (⋃ J ∈ B_bad, (J : Set (ι → ℝ))) := by
      intro x hx
      by_cases hxI : x ∈ (I : Set (ι → ℝ))
      · have hxU : x ∈ π.iUnion := by rwa [hπ_part.iUnion_eq]
        rw [BoxIntegral.Prepartition.mem_iUnion] at hxU
        obtain ⟨J, hJπ, hxJ⟩ := hxU
        by_cases hxIoo : x ∈ BoxIntegral.Box.Ioo J
        · right
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hJπ, ⟨x, hxIoo, hx⟩⟩) hxJ
        · left; right
          exact Set.mem_biUnion hJπ ⟨hxJ, hxIoo⟩
      · left; left
        exact ⟨hx.1, hxI⟩
    have hnull₁ : volume (BoxIntegral.Box.Icc I \ (I : Set (ι → ℝ))) = 0 :=
      (ae_eq_set.mp (BoxIntegral.Box.coe_ae_eq_Icc (I := I)).symm).1
    have hnull₂ : volume (⋃ J ∈ π.boxes, ((J : Set (ι → ℝ)) \ BoxIntegral.Box.Ioo J)) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_biUnion_finset_le π.boxes _).trans (le_of_eq ?_)
      rw [Finset.sum_eq_zero]
      intro J _
      have hJ_ae : BoxIntegral.Box.Ioo J =ᵐ[volume] (J : Set (ι → ℝ)) :=
        (BoxIntegral.Box.Ioo_ae_eq_Icc (I := J)).trans
          (BoxIntegral.Box.coe_ae_eq_Icc (I := J)).symm
      exact (ae_eq_set.mp hJ_ae).2
    calc volume (E_set n)
        ≤ volume ((BoxIntegral.Box.Icc I \ (I : Set (ι → ℝ))) ∪
            (⋃ J ∈ π.boxes, ((J : Set (ι → ℝ)) \ BoxIntegral.Box.Ioo J)) ∪
            (⋃ J ∈ B_bad, (J : Set (ι → ℝ)))) := measure_mono hcover
      _ ≤ volume ((BoxIntegral.Box.Icc I \ (I : Set (ι → ℝ))) ∪
            (⋃ J ∈ π.boxes, ((J : Set (ι → ℝ)) \ BoxIntegral.Box.Ioo J))) +
          volume (⋃ J ∈ B_bad, (J : Set (ι → ℝ))) := measure_union_le _ _
      _ ≤ (volume (BoxIntegral.Box.Icc I \ (I : Set (ι → ℝ))) +
            volume (⋃ J ∈ π.boxes, ((J : Set (ι → ℝ)) \ BoxIntegral.Box.Ioo J))) +
          ∑ J ∈ B_bad, volume (J : Set (ι → ℝ)) :=
            add_le_add (measure_union_le _ _) (measure_biUnion_finset_le B_bad _)
      _ = ∑ J ∈ B_bad, volume (J : Set (ι → ℝ)) := by rw [hnull₁, hnull₂, zero_add, zero_add]
      _ = ENNReal.ofReal (∑ J ∈ B_bad, (volume (J : Set (ι → ℝ))).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
          refine Finset.sum_congr rfl fun J _ => ?_
          exact (ENNReal.ofReal_toReal (J.measure_coe_lt_top volume).ne).symm
      _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hvol_bad_real
      _ = δ := ENNReal.ofReal_coe_nnreal
  have hD_sub : {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} ⊆
      ⋃ n : ℕ, E_set n := by
    intro x ⟨hxIcc, hnot_cont⟩
    rw [← OscillationWithin.eq_zero_iff_continuousWithinAt f hxIcc] at hnot_cont
    rcases eq_or_ne (oscillationWithin f (BoxIntegral.Box.Icc I) x) ∞ with htop | hfin
    · refine Set.mem_iUnion.mpr ⟨0, hxIcc, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hpos_real : 0 < (oscillationWithin f (BoxIntegral.Box.Icc I) x).toReal :=
        ENNReal.toReal_pos hnot_cont hfin
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos_real
      refine Set.mem_iUnion.mpr ⟨n, hxIcc, ?_⟩
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr hn
  have hD_null :
      volume {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} = 0 :=
    measure_mono_null hD_sub (measure_iUnion_null hE_null)
  rw [ae_iff, Measure.restrict_apply' I.measurableSet_Icc]
  have hset_eq :
      {x : ι → ℝ | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} ∩ BoxIntegral.Box.Icc I =
        {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} := by
    ext x
    exact and_comm
  rw [hset_eq, hD_null]

/-- Box-level Lebesgue criterion: `f : (ι → ℝ) → ℝ` is Riemann-integrable on `I` if and only if
`f` is bounded on `Box.Icc I` and continuous within `Box.Icc I` almost everywhere on `Box.Icc I`. -/
theorem boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ} :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume ↔
      Bornology.IsBounded (f '' BoxIntegral.Box.Icc I) ∧
        ∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc I),
          ContinuousWithinAt f (BoxIntegral.Box.Icc I) x := by
  refine ⟨fun hf => ⟨isBounded_image_Icc_of_boxIntegrable_riemann hf,
      continuousWithinAt_ae_of_boxIntegrable_riemann hf⟩, ?_⟩
  rintro ⟨hb, hc⟩
  rw [isBounded_iff_forall_norm_le] at hb
  obtain ⟨C, hC⟩ := hb
  exact BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
    BoxIntegral.IntegrationParams.Riemann ⟨C, fun x hx => hC (f x) (Set.mem_image_of_mem f hx)⟩
    volume hc

/-- Box-level consistency of Riemann and Lebesgue integrals: every Riemann-integrable function
`f : (ι → ℝ) → ℝ` on a box `I` is Lebesgue-integrable on `Box.Icc I` with the same integral. -/
theorem integrableOn_and_boxIntegral_eq_of_riemannIntegrable {ι : Type*} [Fintype ι]
    {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ}
    (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f
      BoxIntegral.BoxAdditiveMap.volume) :
    IntegrableOn f (BoxIntegral.Box.Icc I) volume ∧
      BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume = ∫ x in BoxIntegral.Box.Icc I, f x := by
  have hb := isBounded_image_Icc_of_boxIntegrable_riemann hf
  have hc := continuousWithinAt_ae_of_boxIntegrable_riemann hf
  rw [isBounded_iff_forall_norm_le] at hb
  obtain ⟨C, hC⟩ := hb
  let g : (ι → ℝ) → ℝ := (BoxIntegral.Box.Icc I).indicator f
  have hfg_Icc : Set.EqOn f g (BoxIntegral.Box.Icc I) :=
    fun x hx => (Set.indicator_of_mem hx f).symm
  have hg_bdd : ∃ C' : ℝ, ∀ x ∈ BoxIntegral.Box.Icc I, ‖g x‖ ≤ C' :=
    ⟨C, fun x hx => by rw [← hfg_Icc hx]; exact hC (f x) (Set.mem_image_of_mem f hx)⟩
  have hg_cont_ae : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), ContinuousAt g x := by
    have hfront_null : volume (BoxIntegral.Box.Icc I \ BoxIntegral.Box.Ioo I) = 0 :=
      (ae_eq_set.mp (BoxIntegral.Box.Ioo_ae_eq_Icc (I := I)).symm).1
    have hbad_Ioo_null :
        volume {x ∈ BoxIntegral.Box.Ioo I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} =
          0 := by
      have hc_null :
          volume {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} =
            0 := by
        rw [ae_iff, Measure.restrict_apply' I.measurableSet_Icc] at hc
        have hset_eq :
            {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} =
              {x : ι → ℝ | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} ∩
                BoxIntegral.Box.Icc I := by
          ext x
          exact and_comm
        rw [hset_eq, hc]
      have hsub_Ioo :
          {x ∈ BoxIntegral.Box.Ioo I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} ⊆
            {x ∈ BoxIntegral.Box.Icc I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} :=
        fun _ hx => ⟨I.Ioo_subset_Icc hx.1, hx.2⟩
      exact measure_mono_null hsub_Ioo hc_null
    have hsub_discont : {x : ι → ℝ | ¬ ContinuousAt g x} ⊆
        (BoxIntegral.Box.Icc I \ BoxIntegral.Box.Ioo I) ∪
          {x ∈ BoxIntegral.Box.Ioo I | ¬ ContinuousWithinAt f (BoxIntegral.Box.Icc I) x} := by
      intro x hx_not_cont
      change ¬ ContinuousAt g x at hx_not_cont
      by_cases hxIcc : x ∈ BoxIntegral.Box.Icc I
      · by_cases hxIoo : x ∈ BoxIntegral.Box.Ioo I
        · right
          refine ⟨hxIoo, fun hcont_within => hx_not_cont ?_⟩
          have hIcc_nhds : BoxIntegral.Box.Icc I ∈ 𝓝 x :=
            Filter.mem_of_superset ((isOpen_box_Ioo I).mem_nhds hxIoo) I.Ioo_subset_Icc
          have hf_cont : ContinuousAt f x :=
            (continuousWithinAt_iff_continuousAt hIcc_nhds).mp hcont_within
          refine hf_cont.congr ?_
          filter_upwards [hIcc_nhds] with y hy
          exact (Set.indicator_of_mem hy f).symm
        · left
          exact ⟨hxIcc, hxIoo⟩
      · exfalso
        apply hx_not_cont
        have hcompl_nhds : (BoxIntegral.Box.Icc I)ᶜ ∈ 𝓝 x :=
          I.isCompact_Icc.isClosed.isOpen_compl.mem_nhds hxIcc
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hcompl_nhds] with y hy
        exact (Set.indicator_of_notMem hy f).symm
    rw [ae_iff]
    exact measure_mono_null hsub_discont (measure_union_null hfront_null hbad_Ioo_null)
  have hg_hasBox :
      BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann g
        (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul (∫ x in (I : Set (ι → ℝ)), g x) :=
    MeasureTheory.AEContinuous.hasBoxIntegral (volume : Measure (ι → ℝ)) hg_bdd hg_cont_ae
      BoxIntegral.IntegrationParams.Riemann
  have hvol_eq :
      Set.EqOn (BoxIntegral.BoxAdditiveMap.volume (ι := ι) (E := ℝ))
        (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul (Set.Iic I) := by
    intro J _
    ext
    simp only [BoxIntegral.BoxAdditiveMap.volume_apply, smul_eq_mul, mul_one,
      BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply]
    rw [measureReal_def, BoxIntegral.Box.volume_apply']
  have hf_hasBox :
      BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume (∫ x in (I : Set (ι → ℝ)), g x) :=
    (BoxIntegral.hasIntegral_congr I BoxIntegral.IntegrationParams.Riemann hfg_Icc
      hvol_eq _).mpr hg_hasBox
  have hg_aemeas : AEStronglyMeasurable g volume := by
    let v := {x : ι → ℝ | ContinuousAt g x}
    have hv : AEStronglyMeasurable g (volume.restrict v) :=
      (continuousOn_of_forall_continuousAt fun _ h => h).aestronglyMeasurable
        (measurableSet_of_continuousAt g)
    refine hv.mono_measure (Measure.le_iff.mpr fun s hs => ?_)
    rw [Measure.restrict_apply hs]
    refine le_of_eq (measure_eq_measure_of_null_sdiff Set.inter_subset_left ?_).symm
    rw [sdiff_self_inter, Set.sdiff_eq]
    exact measure_mono_null Set.inter_subset_right hg_cont_ae
  have hg_int_Icc : IntegrableOn g (BoxIntegral.Box.Icc I) volume := by
    have : IsFiniteMeasure (volume.restrict (BoxIntegral.Box.Icc I)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact I.measure_Icc_lt_top volume⟩
    refine ⟨hg_aemeas.restrict, .of_bounded (C := max C 0) ?_⟩
    filter_upwards [ae_restrict_mem I.measurableSet_Icc] with x hx
    rw [← hfg_Icc hx]
    exact (hC (f x) (Set.mem_image_of_mem f hx)).trans (le_max_left C 0)
  have hf_int_Icc : IntegrableOn f (BoxIntegral.Box.Icc I) volume :=
    hg_int_Icc.congr_fun hfg_Icc.symm I.measurableSet_Icc
  have hint_eq : ∫ x in (I : Set (ι → ℝ)), g x = ∫ x in BoxIntegral.Box.Icc I, f x := by
    rw [setIntegral_congr_set I.coe_ae_eq_Icc]
    exact setIntegral_congr_fun I.measurableSet_Icc fun x hx => (hfg_Icc hx).symm
  exact ⟨hf_int_Icc, hf_hasBox.integral_eq.trans hint_eq⟩

/-! ## One-dimensional theorems on `[a, b]` (Friedman, Section 2.11, p. 62) -/

private theorem preimage_funUnique_Icc (a b : ℝ) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b =
      Icc (fun _ : Fin 1 => a) (fun _ => b) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Unique.forall_iff]
  rfl

private theorem image_funUnique_Icc (a b : ℝ) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) '' Icc (fun _ : Fin 1 => a) (fun _ => b) = Icc a b := by
  rw [← preimage_funUnique_Icc a b]
  exact (MeasurableEquiv.funUnique (Fin 1) ℝ).image_preimage (Icc a b)

private theorem continuousWithinAt_box_iff {a b : ℝ} {f : ℝ → ℝ} (x : Fin 1 → ℝ) :
    ContinuousWithinAt (fun y : Fin 1 → ℝ => f (y 0))
      (Icc (fun _ : Fin 1 => a) (fun _ => b)) x ↔
      ContinuousWithinAt f (Icc a b) (x 0) := by
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have he_symm_apply : ∀ t : ℝ, e.symm t = fun _ : Fin 1 => t := fun _ => rfl
  constructor
  · intro h
    have hx_eq : e.symm (x 0) = x := by
      ext i
      rw [Subsingleton.elim i 0, he_symm_apply]
    have hmaps : MapsTo e.symm (Icc a b) (Icc (fun _ : Fin 1 => a) (fun _ => b)) := by
      intro t ht
      exact ⟨fun _ => ht.1, fun _ => ht.2⟩
    exact (hx_eq ▸ h).comp e.symm.continuous.continuousWithinAt hmaps
  · intro h
    have hmaps : MapsTo e (Icc (fun _ : Fin 1 => a) (fun _ => b)) (Icc a b) := by
      intro y hy
      exact ⟨hy.1 0, hy.2 0⟩
    exact (show ContinuousWithinAt f (Icc a b) (e x) from h).comp
      e.continuous.continuousWithinAt hmaps

/-- **Consistency of the Riemann and Lebesgue integrals** (Friedman, *Foundations of Modern
Analysis*, Theorem 2.11.2, p. 62):
If `f : ℝ → ℝ` is Riemann-integrable on the compact interval `[a, b]` (`a < b`), then `f` is
Lebesgue-integrable on `[a, b]` and its Riemann integral equals its Lebesgue integral
`∫ x in Icc a b, f x`.

Friedman states boundedness of `f` on `[a, b]` explicitly because Section 2.11 introduces the
integral through Darboux sums; for tagged Riemann sums (`BoxIntegral.IntegrationParams.Riemann`),
Riemann integrability already implies boundedness on `[a, b]`
(`isBounded_image_Icc_of_boxIntegrable_riemann`), so the boundedness hypothesis is redundant and
omitted. -/
theorem integrableOn_and_integral_eq_of_riemannIntegrable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    IntegrableOn f (Icc a b) volume ∧
      BoxIntegral.integral ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
        BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
        BoxIntegral.BoxAdditiveMap.volume = ∫ x in Icc a b, f x := by
  set I : BoxIntegral.Box (Fin 1) := ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
  obtain ⟨hf_int_box, hf_eq_box⟩ := integrableOn_and_boxIntegral_eq_of_riemannIntegrable hf
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b = BoxIntegral.Box.Icc I :=
    preimage_funUnique_Icc a b
  have hf_int : IntegrableOn f (Icc a b) volume := by
    rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding,
      hpre]
    exact hf_int_box
  have hf_int_eq : ∫ x in BoxIntegral.Box.Icc I, f (x 0) = ∫ t in Icc a b, f t := by
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      f (Icc a b)
  exact ⟨hf_int, hf_eq_box.trans hf_int_eq⟩

/-- Unconditional characterization of Riemann integrability on `[a, b]` (`a < b`): `f : ℝ → ℝ` is
Riemann-integrable on `[a, b]` if and only if `f` is bounded on `[a, b]` and continuous within
`[a, b]` at Lebesgue-almost every point of `[a, b]`. -/
theorem riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} :
    BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume ↔
      Bornology.IsBounded (f '' Icc a b) ∧
        ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x := by
  set I : BoxIntegral.Box (Fin 1) := ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
  rw [boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae]
  have himg : (fun x : Fin 1 → ℝ => f (x 0)) '' BoxIntegral.Box.Icc I = f '' Icc a b := by
    change (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) '' Icc (fun _ : Fin 1 => a) (fun _ => b) =
      f '' Icc a b
    rw [Set.image_comp, image_funUnique_Icc]
  have hmp_rest : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume.restrict (BoxIntegral.Box.Icc I)) (volume.restrict (Icc a b)) := by
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b = BoxIntegral.Box.Icc I :=
      preimage_funUnique_Icc a b
    rw [← hpre]
    exact hmp.restrict_preimage measurableSet_Icc
  have hae_iff :
      (∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc I),
        ContinuousWithinAt (fun y : Fin 1 → ℝ => f (y 0)) (BoxIntegral.Box.Icc I) x) ↔
      (∀ᵐ t ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) t) := by
    simp_rw [show BoxIntegral.Box.Icc I = Icc (fun _ : Fin 1 => a) (fun _ => b) from rfl,
      continuousWithinAt_box_iff]
    rw [← hmp_rest.map_eq, (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.ae_map_iff]
    rfl
  rw [himg]
  exact and_congr_right fun _ => hae_iff

/-- **Lebesgue's criterion for Riemann integrability** (Friedman, *Foundations of Modern Analysis*,
Theorem 2.11.1, p. 62):
A bounded function `f : ℝ → ℝ` on the compact interval `[a, b]` (`a < b`) is Riemann-integrable on
`[a, b]` if and only if `f` is continuous within `[a, b]` at Lebesgue-almost every point of
`[a, b]`.

Continuity is stated as `ContinuousWithinAt f (Icc a b) x` under `volume.restrict (Icc a b)` so
that the statement depends only on the values of `f` on `[a, b]`, matching Friedman's domain
`[a, b]`. Because `Ioo a b` is open and `{a, b}` has Lebesgue measure zero, this is equivalent to
`∀ᵐ x ∂volume.restrict (Icc a b), ContinuousAt f x` when `f` is totalized on `ℝ`. -/
theorem riemannIntegrable_iff_continuousWithinAt_ae {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hb : Bornology.IsBounded (f '' Icc a b)) :
    BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, fun _ => hab⟩
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0))
      BoxIntegral.BoxAdditiveMap.volume ↔
      ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x := by
  rw [riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae hab]
  simp [hb]

end AnalysisBase.Lp
