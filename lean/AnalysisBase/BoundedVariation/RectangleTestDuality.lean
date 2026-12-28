/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.RectangleCutoff
import AnalysisBase.BoundedVariation.RectangleCoordinates

/-! # One-dimensional `L¹` duality against `C¹` test functions

On an interval `Ioo c d`, the `L¹` norm of an integrable function is the supremum of its pairings
with `C¹` test functions with compact support in `Ioo c d` bounded by `1`
(`integral_abs_le_of_c1_pairing_le`), and a function whose pairings all vanish is zero almost
everywhere (`ae_eq_zero_of_c1_pairing_eq_zero`). These are the one-dimensional estimates behind
uniqueness and strip convergence of the traces in `AnalysisBase.BoundedVariation.RectangleTrace`
and `AnalysisBase.BoundedVariation.RectangleTraceSlices`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation.RectangleTestDuality

open RectangleCutoff RectangleCoordinates

noncomputable section

/-- A continuous function with compact support in `Ioo c d`, bounded by `1`, is uniformly
approximated by `C¹` functions with compact support in `Ioo c d`, bounded by `1`. -/
theorem exists_c1_compactSupport_1d_approx {c d : ℝ}
    {v : ℝ → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ Ioo c d)
    (hvb : ∀ x, |v x| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo c d ∧
      (∀ x, |ψ x| ≤ 1) ∧ ∀ x, |v x - ψ x| ≤ η := by
  have huc : UniformContinuous v := hvc.uniformContinuous_of_continuous hv
  obtain ⟨r₀, hr₀, hdist⟩ := Metric.uniformContinuous_iff.mp huc η hη
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hvc.exists_thickening_subset_open isOpen_Ioo hvs
  let r : ℝ := min r₀ (δ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hδ_pos)
  let B : ContDiffBump (0 : ℝ) :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let ψ : ℝ → ℝ := B.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hψ_reg : ContDiff ℝ 1 ψ :=
    HasCompactSupport.contDiff_convolution_left _
      B.hasCompactSupport_normed B.contDiff_normed hv.locallyIntegrable
  have hψ_comp : HasCompactSupport ψ :=
    B.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hvc
  have hsupp_sub : Function.support ψ ⊆ Metric.thickening r (tsupport v) := by
    intro x hx
    by_contra hx_not
    have hball_zero : ∀ y ∈ Metric.ball x B.rOut, v y = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hyK
      apply hx_not
      rw [Metric.mem_thickening_iff]
      exact ⟨y, hyK, by rw [dist_comm]; simpa [B] using hy⟩
    have hx_zero : v x = 0 := hball_zero x (Metric.mem_ball_self B.rOut_pos)
    have hconv_eq : ψ x = v x :=
      B.normed_convolution_eq_right fun y hy => (hball_zero y hy).trans hx_zero.symm
    exact hx (hconv_eq.trans hx_zero)
  have htsupp_sub : tsupport ψ ⊆ Ioo c d := by
    intro x hx
    have hx_cl : x ∈ closure (Metric.thickening r (tsupport v)) :=
      closure_mono hsupp_sub hx
    rw [Metric.mem_closure_iff] at hx_cl
    obtain ⟨y, hy_th, hxy⟩ := hx_cl (δ / 2) (half_pos hδ_pos)
    rw [Metric.mem_thickening_iff] at hy_th
    obtain ⟨w, hwK, hyw⟩ := hy_th
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨w, hwK, ?_⟩
    calc
      dist x w ≤ dist x y + dist y w := dist_triangle x y w
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hxy (hyw.le.trans (min_le_right _ _))
      _ = δ := add_halves δ
  have hψ_bd : ∀ x, |ψ x| ≤ 1 := by
    intro x
    have hconv : ψ x = ∫ y, B.normed volume y * v (x - y) := rfl
    rw [hconv]
    calc
      |∫ y, B.normed volume y * v (x - y)|
          ≤ ∫ y, |B.normed volume y * v (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, B.normed volume y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          B.integrable_normed (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (B.nonneg_normed y)]
        exact mul_le_of_le_one_right (B.nonneg_normed y) (hvb (x - y))
      _ = 1 := B.integral_normed
  refine ⟨ψ, hψ_reg, hψ_comp, htsupp_sub, hψ_bd, fun x => ?_⟩
  rw [← Real.dist_eq, dist_comm]
  exact B.dist_normed_convolution_le hv.aestronglyMeasurable fun y hy =>
    (hdist (hy.trans_le (min_le_left _ _))).le

/-- `L¹` duality on an interval: if `|∫ g ψ| ≤ M` for every `C¹` test function `ψ` with compact
support in `Ioo c d` and `|ψ| ≤ 1`, then `∫ |g| ≤ M` on `Ioo c d`. -/
theorem integral_abs_le_of_c1_pairing_le {c d M : ℝ} (hcd : c < d)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo c d) volume) (hM : 0 ≤ M)
    (hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo c d →
      (∀ x, |ψ x| ≤ 1) → |∫ x in Ioo c d, g x * ψ x| ≤ M) :
    (∫ x in Ioo c d, |g x|) ≤ M := by
  let g₀ : ℝ → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgeq : g =ᵐ[volume.restrict (Ioo c d)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀ : IntegrableOn g₀ (Ioo c d) volume := hg.congr hgeq
  have habs_eq : (∫ x in Ioo c d, |g x|) = ∫ x in Ioo c d, |g₀ x| :=
    integral_congr_ae (hgeq.mono fun x hx => congrArg abs hx)
  rw [habs_eq]
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (∫ x in Ioo c d, |g₀ x|) - M
  have hε : 0 < ε := by dsimp [ε]; linarith
  -- 1. Choose K ≥ 1 so the tail {|g₀| > K} has small integral
  have htail : Tendsto (fun n : ℕ =>
      ∫ x in Ioo c d, ({x | (n : ℝ) < |g₀ x|}).indicator (fun x => |g₀ x|) x) atTop (𝓝 0) := by
    have h0 : (∫ _ in Ioo c d, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => |g₀ x|)
      (fun n => (hg₀_m.abs.indicator
        (measurableSet_lt measurable_const hg₀_m.abs)).aestronglyMeasurable)
      hg₀.abs (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases hx : (n : ℝ) < |g₀ x| <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |g₀ x|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : ¬ ((n : ℝ) < |g₀ x|) := by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [hnot]
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail (ε / 8) (by positivity)
  let K : ℕ := max K₀ 1
  have hK_ge : K₀ ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1))
  have htail_K :
      (∫ x in Ioo c d, ({x | (K : ℝ) < |g₀ x|}).indicator (fun x => |g₀ x|) x) < ε / 8 := by
    have hnn : 0 ≤ ∫ x in Ioo c d, ({x | (K : ℝ) < |g₀ x|}).indicator (fun x => |g₀ x|) x :=
      integral_nonneg fun x => by by_cases hx : (K : ℝ) < |g₀ x| <;> simp [hx]
    have hd := hK₀ K hK_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  -- 2. Choose δ > 0 with 4*δ < d - c so the boundary strips have small integral
  have hbdry : Tendsto (fun n : ℕ =>
      ∫ x in Ioo c d, (Icc (c + (d - c) / (n + 4 : ℝ)) (d - (d - c) / (n + 4 : ℝ)))ᶜ.indicator
        (fun x => |g₀ x|) x) atTop (𝓝 0) := by
    have h0 : (∫ _ in Ioo c d, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => |g₀ x|)
      (fun n => (hg₀_m.abs.indicator isClosed_Icc.measurableSet.compl).aestronglyMeasurable)
      hg₀.abs (fun n => Eventually.of_forall fun x => ?_) ?_
    · by_cases hx : x ∈ (Icc (c + (d - c) / (n + 4 : ℝ)) (d - (d - c) / (n + 4 : ℝ)))ᶜ <;> simp [hx]
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < min (x - c) (d - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      obtain ⟨N, hN⟩ := exists_nat_gt ((d - c) / min (x - c) (d - x))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn_pos : (0 : ℝ) < (n + 4 : ℝ) := by positivity
      have hfrac : (d - c) / (n + 4 : ℝ) < min (x - c) (d - x) := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : (d - c) / min (x - c) (d - x) < (n + 4 : ℝ) := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hx_in : x ∈ Icc (c + (d - c) / (n + 4 : ℝ)) (d - (d - c) / (n + 4 : ℝ)) := by
        refine ⟨?_, ?_⟩
        · have := lt_of_lt_of_le hfrac (min_le_left _ _); linarith
        · have := lt_of_lt_of_le hfrac (min_le_right _ _); linarith
      simp [hx_in]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hbdry (ε / 8) (by positivity)
  let δ : ℝ := (d - c) / (N₁ + 4 : ℝ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hcd) (by positivity)
  have hδ_small : 4 * δ ≤ d - c := by
    dsimp [δ]
    have h4 : (4 : ℝ) ≤ (N₁ + 4 : ℝ) := by linarith
    have hpos : (0 : ℝ) < (N₁ + 4 : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [sub_pos.mpr hcd]
  have hbdry_δ :
      (∫ x in Ioo c d, (Icc (c + δ) (d - δ))ᶜ.indicator (fun x => |g₀ x|) x) < ε / 8 := by
    have hnn : 0 ≤ ∫ x in Ioo c d, (Icc (c + δ) (d - δ))ᶜ.indicator (fun x => |g₀ x|) x :=
      integral_nonneg fun x => by by_cases hx : x ∈ (Icc (c + δ) (d - δ))ᶜ <;> simp [hx]
    have hd := hN₁ N₁ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  -- 3. Approximate the sign function `s` in L¹(ℝ) by a continuous compactly supported `u`
  let s : ℝ → ℝ := fun x => if x ∈ Ioo c d then (if 0 ≤ g₀ x then 1 else -1) else 0
  have hs_m : Measurable s :=
    Measurable.ite isOpen_Ioo.measurableSet
      (Measurable.ite (measurableSet_le measurable_const hg₀_m) measurable_const measurable_const)
      measurable_const
  have hs_int : Integrable s volume := by
    have hbd : ∀ x, ‖s x‖ ≤ (Ioo c d).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      dsimp [s]
      by_cases hx : x ∈ Ioo c d
      · simp only [hx, ↓reduceIte, indicator_of_mem]
        split_ifs <;> norm_num
      · simp [hx]
    exact ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      isOpen_Ioo.measurableSet).mono' hs_m.aestronglyMeasurable (Eventually.of_forall hbd)
  obtain ⟨u, _, hu_L1, hu_cont, hu_int⟩ :=
    hs_int.exists_hasCompactSupport_integral_sub_le (ε := ε / (16 * (K : ℝ))) (by positivity)
  -- 4. Clamp `u` to [-1, 1] and cut off inside `Ioo c d`
  let χ : ℝ → ℝ := trap (c + δ / 2) (d - δ / 2) (δ / 2)
  let v : ℝ → ℝ := fun x => max (-1) (min 1 (u x)) * χ x
  have hv_cont : Continuous v := by
    dsimp [v, χ]
    exact ((continuous_const.max (continuous_const.min hu_cont)).mul (continuous_trap _ _ _))
  have hv_supp : Function.support v ⊆ Icc (c + δ / 2) (d - δ / 2) := by
    intro x hx
    by_contra hnot
    have hχ0 : χ x = 0 := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact trap_eq_zero_of_le (half_pos hδ_pos) (le_of_not_ge h1)
      · exact trap_eq_zero_of_ge (half_pos hδ_pos) (le_of_not_ge h2)
    exact hx (by simp [v, hχ0])
  have hv_tsupp : tsupport v ⊆ Icc (c + δ / 2) (d - δ / 2) :=
    closure_minimal hv_supp isClosed_Icc
  have hv_comp : HasCompactSupport v :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hv_tsupp
  have hv_sub : tsupport v ⊆ Ioo c d :=
    hv_tsupp.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv_bd : ∀ x, |v x| ≤ 1 := by
    intro x
    dsimp [v, χ]
    rw [abs_mul, abs_of_nonneg (trap_nonneg _ _ _ _)]
    have hcl : |max (-1 : ℝ) (min 1 (u x))| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) (trap_le_one _ _ _ _)).trans hcl
  -- 5. Smooth `v` into `ψ ∈ C_c^1(Ioo c d)`
  let η : ℝ := ε / (8 * ((∫ x in Ioo c d, |g₀ x|) + 1))
  have hη_pos : 0 < η := by
    have hnn : 0 ≤ ∫ x in Ioo c d, |g₀ x| := integral_nonneg fun _ => abs_nonneg _
    positivity
  obtain ⟨ψ, hψr, hψc, hψs, hψb, hψd⟩ :=
    exists_c1_compactSupport_1d_approx hv_cont hv_comp hv_sub hv_bd hη_pos
  -- 6. Bound `|(∫ |g₀|) - ∫ g₀ * ψ|`
  have hpair_g₀ : |∫ x in Ioo c d, g₀ x * ψ x| ≤ M := by
    have heq : (∫ x in Ioo c d, g x * ψ x) = ∫ x in Ioo c d, g₀ x * ψ x :=
      integral_congr_ae (hgeq.mono fun x hx => by dsimp only; rw [hx])
    rw [← heq]
    exact hpair ψ hψr hψc hψs hψb
  have hψ_int : IntegrableOn (fun x => g₀ x * ψ x) (Ioo c d) volume :=
    integrableOn_mul_bdd hg₀ hψr.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψb x)
  have hdiff_le : (∫ x in Ioo c d, |g₀ x|) - (∫ x in Ioo c d, g₀ x * ψ x) < ε := by
    have hsub_eq : (∫ x in Ioo c d, |g₀ x|) - (∫ x in Ioo c d, g₀ x * ψ x) =
        ∫ x in Ioo c d, g₀ x * (s x - ψ x) := by
      rw [← integral_sub hg₀.abs hψ_int]
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx => ?_
      have hgs : g₀ x * s x = |g₀ x| := by
        dsimp [s]
        simp only [hx, ↓reduceIte]
        split_ifs with h0
        · rw [mul_one, abs_of_nonneg h0]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
      linarith
    rw [hsub_eq]
    have hpt : ∀ x ∈ Ioo c d,
        g₀ x * (s x - ψ x) ≤
          2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
          2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
          (K : ℝ) * |s x - u x| + η * |g₀ x| := by
      intro x hx
      have h1 : g₀ x * (s x - ψ x) ≤ |g₀ x| * |s x - v x| + |g₀ x| * |v x - ψ x| := by
        calc
          g₀ x * (s x - ψ x) ≤ |g₀ x * (s x - ψ x)| := le_abs_self _
          _ = |g₀ x| * |s x - ψ x| := abs_mul _ _
          _ ≤ |g₀ x| * (|s x - v x| + |v x - ψ x|) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sub_le (s x) (v x) (ψ x)) (abs_nonneg _)
          _ = |g₀ x| * |s x - v x| + |g₀ x| * |v x - ψ x| := mul_add _ _ _
      have h2 : |g₀ x| * |v x - ψ x| ≤ η * |g₀ x| := by
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left (hψd x) (abs_nonneg _)
      have hs_bd : |s x| ≤ 1 := by
        dsimp [s]; simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
      have hsv2 : |s x - v x| ≤ 2 := by
        calc |s x - v x| ≤ |s x| + |v x| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hs_bd (hv_bd x)
          _ = 2 := by norm_num
      have h3 : |g₀ x| * |s x - v x| ≤
          2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
          2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
          (K : ℝ) * |s x - u x| := by
        have hnn1 : 0 ≤ (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x := by
          by_cases h : x ∈ (Icc (c + δ) (d - δ))ᶜ <;> simp [h]
        have hnn2 : 0 ≤ ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x := by
          by_cases h : (K : ℝ) < |g₀ x| <;> simp [h]
        have hnn3 : 0 ≤ (K : ℝ) * |s x - u x| := by positivity
        by_cases hxI : x ∈ Icc (c + δ) (d - δ)
        · by_cases hxK : (K : ℝ) < |g₀ x|
          · simp only [mem_ofPred_eq, hxK, indicator_of_mem]
            have := mul_le_mul_of_nonneg_left hsv2 (abs_nonneg (g₀ x))
            linarith
          · push Not at hxK
            have hχ1 : χ x = 1 :=
              trap_eq_one_of_mem (half_pos hδ_pos) (by linarith [hxI.1]) (by linarith [hxI.2])
            have hv_eq : v x = max (-1) (min 1 (u x)) := by simp [v, hχ1]
            have hcl_dist : |s x - v x| ≤ |s x - u x| := by
              rw [hv_eq]
              have hs1 : -1 ≤ s x ∧ s x ≤ 1 := abs_le.mp hs_bd
              rcases le_total (u x) (-1) with hu1 | hu1
              · rw [min_eq_right (by linarith), max_eq_left hu1]
                rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rcases le_total (u x) 1 with hu2 | hu2
                · rw [min_eq_right hu2, max_eq_right hu1]
                · rw [min_eq_left hu2, max_eq_right (by norm_num)]
                  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            have hmul : |g₀ x| * |s x - v x| ≤ (K : ℝ) * |s x - u x| :=
              mul_le_mul hxK hcl_dist (abs_nonneg _) hK_pos.le
            linarith
        · have hmem : x ∈ (Icc (c + δ) (d - δ))ᶜ := hxI
          simp only [hmem, indicator_of_mem]
          have := mul_le_mul_of_nonneg_left hsv2 (abs_nonneg (g₀ x))
          linarith
      linarith
    have hi_lhs : IntegrableOn (fun x => g₀ x * (s x - ψ x)) (Ioo c d) volume := by
      have heq : EqOn (fun x => g₀ x * (s x - ψ x)) (fun x => |g₀ x| - g₀ x * ψ x) (Ioo c d) := by
        intro x hx
        have hgs : g₀ x * s x = |g₀ x| := by
          dsimp [s]; simp only [hx, ↓reduceIte]; split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
        linarith
      exact IntegrableOn.congr_fun (hg₀.abs.sub hψ_int) heq.symm isOpen_Ioo.measurableSet
    have hi_b : IntegrableOn (fun x => (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x)
        (Ioo c d) volume := hg₀.abs.indicator isClosed_Icc.measurableSet.compl
    have hi_t : IntegrableOn (fun x => ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x)
        (Ioo c d) volume := hg₀.abs.indicator (measurableSet_lt measurable_const hg₀_m.abs)
    have hi_su : IntegrableOn (fun x => |s x - u x|) (Ioo c d) volume :=
      (hs_int.sub hu_int).abs.integrableOn
    have hi_rhs : IntegrableOn (fun x =>
        2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
        2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
        (K : ℝ) * |s x - u x| + η * |g₀ x|) (Ioo c d) volume :=
      (((hi_b.const_mul 2).add (hi_t.const_mul 2)).add (hi_su.const_mul (K : ℝ))).add
        (hg₀.abs.const_mul η)
    have hint_le : (∫ x in Ioo c d, g₀ x * (s x - ψ x)) ≤
        ∫ x in Ioo c d,
          (2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
          2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
          (K : ℝ) * |s x - u x| + η * |g₀ x|) :=
      setIntegral_mono_on hi_lhs hi_rhs isOpen_Ioo.measurableSet hpt
    have hrhs_eq : (∫ x in Ioo c d,
        (2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
        2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
        (K : ℝ) * |s x - u x| + η * |g₀ x|)) =
        2 * (∫ x in Ioo c d, (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x) +
        2 * (∫ x in Ioo c d, ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x) +
        (K : ℝ) * (∫ x in Ioo c d, |s x - u x|) +
        η * (∫ x in Ioo c d, |g₀ x|) := by
      rw [integral_add (f := fun x =>
          2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
          2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x +
          (K : ℝ) * |s x - u x|) (g := fun x => η * |g₀ x|)
          (((hi_b.const_mul 2).add (hi_t.const_mul 2)).add (hi_su.const_mul (K : ℝ)))
          (hg₀.abs.const_mul η),
        integral_add (f := fun x =>
          2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x +
          2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x)
          (g := fun x => (K : ℝ) * |s x - u x|)
          ((hi_b.const_mul 2).add (hi_t.const_mul 2)) (hi_su.const_mul (K : ℝ)),
        integral_add (f := fun x => 2 * (Icc (c + δ) (d - δ))ᶜ.indicator (fun y => |g₀ y|) x)
          (g := fun x => 2 * ({y | (K : ℝ) < |g₀ y|}).indicator (fun y => |g₀ y|) x)
          (hi_b.const_mul 2) (hi_t.const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hsu_le : (∫ x in Ioo c d, |s x - u x|) ≤ ε / (16 * (K : ℝ)) := by
      have h1 : (∫ x in Ioo c d, |s x - u x|) ≤ ∫ x, |s x - u x| :=
        setIntegral_le_integral (hs_int.sub hu_int).abs (Eventually.of_forall fun _ => abs_nonneg _)
      exact h1.trans (by simpa [Real.norm_eq_abs] using hu_L1)
    have hK_su : (K : ℝ) * (∫ x in Ioo c d, |s x - u x|) ≤ ε / 16 := by
      calc
        (K : ℝ) * (∫ x in Ioo c d, |s x - u x|)
            ≤ (K : ℝ) * (ε / (16 * (K : ℝ))) := mul_le_mul_of_nonneg_left hsu_le hK_pos.le
        _ = ε / 16 := by field_simp [hK_pos.ne']
    have hη_g : η * (∫ x in Ioo c d, |g₀ x|) < ε / 8 := by
      have hnn : 0 ≤ ∫ x in Ioo c d, |g₀ x| := integral_nonneg fun _ => abs_nonneg _
      have hden : 0 < (∫ x in Ioo c d, |g₀ x|) + 1 := by linarith
      dsimp [η]
      rw [mul_comm, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hle_M : (∫ x in Ioo c d, g₀ x * ψ x) ≤ M := (le_abs_self _).trans hpair_g₀
  linarith

/-- An integrable function on `Ioo c d` whose pairing with every `C¹` test function with
compact support in `Ioo c d` vanishes is zero almost everywhere there. -/
theorem ae_eq_zero_of_c1_pairing_eq_zero {c d : ℝ} (hcd : c < d)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo c d) volume)
    (hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo c d →
      (∫ x in Ioo c d, g x * ψ x) = 0) :
    g =ᵐ[volume.restrict (Ioo c d)] 0 := by
  have habs_le : (∫ x in Ioo c d, |g x|) ≤ 0 :=
    integral_abs_le_of_c1_pairing_le hcd hg le_rfl fun ψ hψr hψc hψs _ => by
      simp [hpair ψ hψr hψc hψs]
  have habs_eq : (∫ x in Ioo c d, |g x|) = 0 :=
    le_antisymm habs_le (integral_nonneg fun _ => abs_nonneg _)
  have h0 : (fun x => |g x|) =ᵐ[volume.restrict (Ioo c d)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hg.abs).mp habs_eq
  exact h0.mono fun x hx => abs_eq_zero.mp hx

end

end AnalysisBase.BoundedVariation.RectangleTestDuality
