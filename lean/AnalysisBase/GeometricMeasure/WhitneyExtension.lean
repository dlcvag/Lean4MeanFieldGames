/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.GeometricMeasure.WhitneyCover

/-!
# Whitney's $C^1$ Extension Theorem

This file proves Whitney's $C^1$ extension theorem for real-valued functions on a closed subset
$C \subseteq \mathbb{R}^n$, following Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised edition (`evansgariepy2015`), Section 6.5, Theorem 6.10 (printed pp. 277–282):

- `AnalysisBase.GeometricMeasure.whitney_extension_c1`: given a closed set
  $C \subseteq \mathbb{R}^n$, continuous $f : \mathbb{R}^n \to \mathbb{R}$ and
  $d : \mathbb{R}^n \to \mathbb{R}^n$ on $C$ satisfying the uniform first-order Taylor remainder
  condition on every compact $K \subseteq C$, there exists $\bar{f} \in C^1(\mathbb{R}^n)$ such
  that $\bar{f} = f$ and $D\bar{f}(x) = \langle d(x), \cdot \rangle$ on $C$.
-/

set_option autoImplicit false

open Metric Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology

namespace AnalysisBase.GeometricMeasure

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma norm_innerSL_le {n : ℕ} (v : Euc n) :
    ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w

private lemma inner_sub_eq {n : ℕ} (u v x y z : Euc n) :
    inner ℝ u (x - z) - inner ℝ v (x - y) =
      inner ℝ u (y - z) + inner ℝ (u - v) (x - y) := by
  have h1 : x - z = (x - y) + (y - z) := by abel
  rw [h1, inner_add_right, inner_sub_left]
  ring

/-- **Whitney's $C^1$ extension theorem** (Evans–Gariepy, `evansgariepy2015`, Section 6.5,
Theorem 6.10, printed p. 277).

Let $C \subseteq \mathbb{R}^n$ be closed, and let $f : \mathbb{R}^n \to \mathbb{R}$ and
$d : \mathbb{R}^n \to \mathbb{R}^n$ be continuous on $C$. Assume that on every compact subset
$K \subseteq C$, the first-order Taylor remainder vanishes uniformly: for every $\varepsilon > 0$
there exists $\delta > 0$ such that
$$|f(y) - f(x) - \langle d(x), y - x \rangle| \le \varepsilon \|x - y\|$$
for all $x, y \in K$ with $\|x - y\| \le \delta$. Then there exists a $C^1$ function
$\bar{f} : \mathbb{R}^n \to \mathbb{R}$ such that $\bar{f}(x) = f(x)$ and
$D\bar{f}(x) = \langle d(x), \cdot \rangle$ for all $x \in C$. -/
theorem whitney_extension_c1 {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsClosed C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f C)
    (hd : ContinuousOn d C)
    (htaylor : ∀ K ⊆ C, IsCompact K → ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ δ →
        |f y - f x - inner ℝ (d x) (y - x)| ≤ ε * ‖x - y‖) :
    ∃ fbar : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 fbar ∧
      (∀ x ∈ C, fbar x = f x) ∧
      (∀ x ∈ C, fderiv ℝ fbar x = innerSL ℝ (d x)) := by
  classical
  -- Note: `hf` is part of the theorem hypothesis; the extension uses it through `htaylor`.
  let _ := hf
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · exact ⟨fun _ => 0, contDiff_const, by simp, by simp⟩
  obtain ⟨W⟩ := exists_whitneyPartitionOfUnity hC hC_ne
  -- Step 4: choose a nearest point `s j ∈ C` for each Whitney ball center `W.center j`.
  have hs_ex : ∀ j : W.index, ∃ p ∈ C, Metric.infDist (W.center j) C = dist (W.center j) p :=
    fun j => hC.exists_infDist_eq_dist hC_ne (W.center j)
  choose s hs_mem hs_dist using hs_ex
  let P : W.index → Euc n → ℝ := fun j y => f (s j) + inner ℝ (d (s j)) (y - s j)
  let fbar : Euc n → ℝ := fun x =>
    if x ∈ C then f x else ∑ j ∈ W.active x, W.v j x * P j x
  have hfbar_on_C : ∀ x ∈ C, fbar x = f x := fun x hx => by simp [fbar, hx]
  -- Local finite-sum representation of `fbar` on `B(x, 10 r(x)) ∩ Cᶜ` for `x ∈ Cᶜ`.
  have hfbar_local : ∀ x ∈ Cᶜ, ∀ y ∈ Metric.ball x (10 * whitneyRadius C x) ∩ Cᶜ,
      fbar y = ∑ j ∈ W.active x, W.v j y * P j y := by
    intro x hx y ⟨hy_ball, hy_compl⟩
    have hy_notC : y ∉ C := hy_compl
    simp only [fbar, hy_notC, ↓reduceIte]
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.inter_subset_left (s₂ := W.active x)) ?_ (fun _ _ => rfl) |>.symm.trans ?_
    · intro j hj
      rw [Finset.mem_sdiff] at hj
      have hj_notx : j ∉ W.active x := fun h => hj.2 (Finset.mem_inter.mpr ⟨hj.1, h⟩)
      rw [W.v_zero_of_notMem_active x hx j hj_notx y hy_ball, zero_mul]
    · refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ => rfl)
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hj_noty : j ∉ W.active y := fun h => hj.2 (Finset.mem_inter.mpr ⟨h, hj.1⟩)
      have hy_self : y ∈ Metric.ball y (10 * whitneyRadius C y) :=
        Metric.mem_ball_self (by linarith [whitneyRadius_pos hC hC_ne hy_compl])
      rw [W.v_zero_of_notMem_active y hy_compl j hj_noty y hy_self, zero_mul]
  -- Smoothness and derivative of each affine Taylor polynomial `P j`.
  have hP_hasFDeriv : ∀ j y, HasFDerivAt (P j) (innerSL ℝ (d (s j))) y := by
    intro j y
    have h1 : HasFDerivAt (fun _ : Euc n => f (s j)) (0 : Euc n →L[ℝ] ℝ) y :=
      hasFDerivAt_const _ y
    have h2 : HasFDerivAt (fun z : Euc n => innerSL ℝ (d (s j)) (z - s j))
        ((innerSL ℝ (d (s j))).comp (ContinuousLinearMap.id ℝ (Euc n) - 0)) y :=
      (innerSL ℝ (d (s j))).hasFDerivAt.comp y ((hasFDerivAt_id y).sub (hasFDerivAt_const _ y))
    have hsum := h1.fun_add h2
    have heq_f : (fun z => f (s j) + innerSL ℝ (d (s j)) (z - s j)) = P j := rfl
    rw [heq_f] at hsum
    have heq_d : (0 : Euc n →L[ℝ] ℝ) +
        (innerSL ℝ (d (s j))).comp (ContinuousLinearMap.id ℝ (Euc n) - 0) =
        innerSL ℝ (d (s j)) := by
      ext v
      simp
    rwa [heq_d] at hsum
  have hP_cd : ∀ j, ContDiff ℝ 1 (P j) := by
    intro j
    have hlin : ContDiff ℝ 1 (fun y : Euc n => innerSL ℝ (d (s j)) (y - s j)) :=
      (innerSL ℝ (d (s j))).contDiff.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.add hlin
  -- `fbar` is `C¹` on `Cᶜ`, with explicit Fréchet derivative.
  have hfbar_cd_compl : ContDiffOn ℝ 1 fbar Cᶜ := by
    intro x hx
    let U := Metric.ball x (10 * whitneyRadius C x) ∩ Cᶜ
    have hU_open : IsOpen U := Metric.isOpen_ball.inter hC.isOpen_compl
    have hxU : x ∈ U := ⟨Metric.mem_ball_self (by linarith [whitneyRadius_pos hC hC_ne hx]), hx⟩
    have hg_cd : ContDiffOn ℝ 1 (fun y => ∑ j ∈ W.active x, W.v j y * P j y) U := by
      refine ContDiffOn.sum fun j _ => ?_
      exact ((W.v_contDiffOn j).mono Set.inter_subset_right).mul (hP_cd j).contDiffOn
    exact (hg_cd.congr (fun y hy => hfbar_local x hx y hy)).contDiffWithinAt hxU
      |>.contDiffAt (hU_open.mem_nhds hxU) |>.contDiffWithinAt
  have hfbar_hasFDeriv_compl : ∀ x ∈ Cᶜ,
      HasFDerivAt fbar
        (∑ j ∈ W.active x, (P j x • fderiv ℝ (W.v j) x + W.v j x • innerSL ℝ (d (s j)))) x := by
    intro x hx
    let U := Metric.ball x (10 * whitneyRadius C x) ∩ Cᶜ
    have hU_open : IsOpen U := Metric.isOpen_ball.inter hC.isOpen_compl
    have hxU : x ∈ U := ⟨Metric.mem_ball_self (by linarith [whitneyRadius_pos hC hC_ne hx]), hx⟩
    have heq : fbar =ᶠ[𝓝 x] fun y => ∑ j ∈ W.active x, W.v j y * P j y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hxU,
        fun y hy => hfbar_local x hx y hy⟩
    have hterm : ∀ j ∈ W.active x,
        HasFDerivAt (fun y => W.v j y * P j y)
          (P j x • fderiv ℝ (W.v j) x + W.v j x • innerSL ℝ (d (s j))) x := by
      intro j _
      have hv_diff : DifferentiableAt ℝ (W.v j) x :=
        ((W.v_contDiffOn j).contDiffAt (hC.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
      have hmul := hv_diff.hasFDerivAt.mul (hP_hasFDeriv j x)
      convert hmul using 1
      rw [add_comm]
    exact (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq heq
  -- Key geometric estimate: for `x ∈ Cᶜ`, `c ∈ C` with `dist x c ≤ 1/6`, and `j ∈ W.active x`,
  -- we have `dist x (s j) ≤ 100 * r(x)` and `dist c (s j) ≤ 6 * dist x c ≤ 1`.
  have hgeom : ∀ {x c : Euc n}, x ∈ Cᶜ → c ∈ C → dist x c ≤ 1 / 6 →
      whitneyRadius C x = (1 / 20 : ℝ) * Metric.infDist x C ∧
      whitneyRadius C x ≤ (1 / 20 : ℝ) * dist x c ∧
      ∀ j ∈ W.active x,
        dist x (s j) ≤ 100 * whitneyRadius C x ∧
        dist c (s j) ≤ dist x c + 100 * whitneyRadius C x ∧
        dist c (s j) ≤ 6 * dist x c := by
    intro x c hx hc hxc
    have hinf_le : Metric.infDist x C ≤ dist x c := Metric.infDist_le_dist_of_mem hc
    have hinf_lt1 : Metric.infDist x C ≤ 1 := by linarith
    have hrx_eq : whitneyRadius C x = (1 / 20 : ℝ) * Metric.infDist x C := by
      unfold whitneyRadius
      rw [min_eq_right hinf_lt1]
    have hrx_le : whitneyRadius C x ≤ (1 / 20 : ℝ) * dist x c := by linarith
    refine ⟨hrx_eq, hrx_le, ?_⟩
    intro j hj
    have hrj_le : whitneyRadius C (W.center j) ≤ 3 * whitneyRadius C x := W.active_rad_le x hx j hj
    have hrj_lt : whitneyRadius C (W.center j) < 1 / 20 := by linarith
    have hinfj_lt1 : Metric.infDist (W.center j) C < 1 := by
      by_contra h
      push Not at h
      have : whitneyRadius C (W.center j) = 1 / 20 := by
        unfold whitneyRadius
        rw [min_eq_left h, mul_one]
      linarith
    have hrj_eq : whitneyRadius C (W.center j) = (1 / 20 : ℝ) * dist (W.center j) (s j) := by
      unfold whitneyRadius
      rw [min_eq_right hinfj_lt1.le, hs_dist j]
    have hdist_js : dist (W.center j) (s j) ≤ 60 * whitneyRadius C x := by linarith
    obtain ⟨z, hzx, hzj⟩ := W.active_ball_inter x hx j hj
    rw [Metric.mem_ball] at hzx hzj
    have hdist_xj : dist x (W.center j) ≤ 40 * whitneyRadius C x := by
      linarith [dist_triangle x z (W.center j), dist_comm x z]
    have hdist_xs : dist x (s j) ≤ 100 * whitneyRadius C x := by
      linarith [dist_triangle x (W.center j) (s j)]
    have hdist_cs : dist c (s j) ≤ dist x c + 100 * whitneyRadius C x := by
      linarith [dist_triangle c x (s j), dist_comm c x]
    have hdist_cs6 : dist c (s j) ≤ 6 * dist x c := by linarith
    exact ⟨hdist_xs, hdist_cs, hdist_cs6⟩
  -- Step 5 (Claim #2): `HasFDerivAt fbar (innerSL ℝ (d a)) a` for every `a ∈ C`.
  have hfbar_hasFDeriv_C : ∀ a ∈ C, HasFDerivAt fbar (innerSL ℝ (d a)) a := by
    intro a ha
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let ε' : ℝ := ε / 7
    have hε' : 0 < ε' := by positivity
    let K : Set (Euc n) := C ∩ Metric.closedBall a 1
    have hK_comp : IsCompact K := (isCompact_closedBall a 1).inter_left hC
    have haK : a ∈ K := ⟨ha, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htaylor K Set.inter_subset_left hK_comp ε' hε'
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hd a ha) ε' hε'
    let δ : ℝ := min (1 / 6) (min (δ₁ / 6) (δ₂ / 12))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hδ_le_sixth : δ ≤ 1 / 6 := min_le_left _ _
    have hδ_le_δ₁ : 6 * δ ≤ δ₁ := by
      have : δ ≤ δ₁ / 6 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδ_lt_δ₂ : 6 * δ < δ₂ := by
      have : δ ≤ δ₂ / 12 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    filter_upwards [Metric.ball_mem_nhds a hδ_pos] with x hx_ball
    rw [Metric.mem_ball] at hx_ball
    have hxa_le : dist x a ≤ 1 / 6 := hx_ball.le.trans hδ_le_sixth
    rw [hfbar_on_C a ha, innerSL_apply_apply, Real.norm_eq_abs]
    by_cases hxC : x ∈ C
    · rw [hfbar_on_C x hxC]
      have hxK : x ∈ K := ⟨hxC, Metric.mem_closedBall.mpr (by linarith)⟩
      have hnorm_le : ‖a - x‖ ≤ δ₁ := by
        rw [← dist_eq_norm, dist_comm]
        linarith
      have h1 := hδ₁ a haK x hxK hnorm_le
      rw [norm_sub_rev] at h1
      calc |f x - f a - inner ℝ (d a) (x - a)|
          ≤ ε' * ‖x - a‖ := h1
        _ ≤ ε * ‖x - a‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp only [ε']
            linarith
    · have hx_compl : x ∈ Cᶜ := hxC
      have hsum1 : ∑ j ∈ W.active x, W.v j x = 1 :=
        W.sum_active_eq_one x hx_compl x
          ⟨Metric.mem_ball_self (by linarith [whitneyRadius_pos hC hC_ne hx_compl]), hx_compl⟩
      have hdiff_eq : fbar x - f a - inner ℝ (d a) (x - a) =
          ∑ j ∈ W.active x, W.v j x *
            ((f (s j) - f a + inner ℝ (d (s j)) (a - s j)) +
              inner ℝ (d (s j) - d a) (x - a)) := by
        simp only [fbar, hxC, ↓reduceIte]
        have hrew : f a + inner ℝ (d a) (x - a) =
            ∑ j ∈ W.active x, W.v j x * (f a + inner ℝ (d a) (x - a)) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        rw [sub_sub, hrew, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub]
        congr 1
        dsimp only [P]
        have hin := inner_sub_eq (d (s j)) (d a) x a (s j)
        linarith
      rw [hdiff_eq]
      obtain ⟨_, _, hgeom_j⟩ := hgeom hx_compl ha hxa_le
      have hterm_le : ∀ j ∈ W.active x,
          |W.v j x * ((f (s j) - f a + inner ℝ (d (s j)) (a - s j)) +
            inner ℝ (d (s j) - d a) (x - a))| ≤ W.v j x * (ε * ‖x - a‖) := by
        intro j hj
        rw [abs_mul, abs_of_nonneg (W.v_nonneg j x)]
        refine mul_le_mul_of_nonneg_left ?_ (W.v_nonneg j x)
        obtain ⟨_, _, hdist_as⟩ := hgeom_j j hj
        have hsj_dist_a : dist (s j) a ≤ 6 * dist x a := by rwa [dist_comm]
        have hsjK : s j ∈ K := ⟨hs_mem j, Metric.mem_closedBall.mpr (by linarith)⟩
        have hnorm_sa : ‖s j - a‖ ≤ δ₁ := by
          rw [← dist_eq_norm]
          linarith
        have htay := hδ₁ (s j) hsjK a haK hnorm_sa
        have hpart1 : |f (s j) - f a + inner ℝ (d (s j)) (a - s j)| ≤ 6 * ε' * ‖x - a‖ := by
          have heq : f (s j) - f a + inner ℝ (d (s j)) (a - s j) =
              -(f a - f (s j) - inner ℝ (d (s j)) (a - s j)) := by ring
          rw [heq, abs_neg]
          calc |f a - f (s j) - inner ℝ (d (s j)) (a - s j)|
              ≤ ε' * ‖s j - a‖ := htay
            _ = ε' * dist (s j) a := by rw [dist_eq_norm]
            _ ≤ ε' * (6 * dist x a) := mul_le_mul_of_nonneg_left hsj_dist_a hε'.le
            _ = 6 * ε' * ‖x - a‖ := by rw [dist_eq_norm]; ring
        have hd_le : ‖d (s j) - d a‖ ≤ ε' := by
          rw [← dist_eq_norm]
          exact (hδ₂ (hs_mem j) (by linarith)).le
        have hpart2 : |inner ℝ (d (s j) - d a) (x - a)| ≤ ε' * ‖x - a‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hd_le (norm_nonneg _))
        calc |(f (s j) - f a + inner ℝ (d (s j)) (a - s j)) +
                inner ℝ (d (s j) - d a) (x - a)|
            ≤ |f (s j) - f a + inner ℝ (d (s j)) (a - s j)| +
                |inner ℝ (d (s j) - d a) (x - a)| := abs_add_le _ _
          _ ≤ 6 * ε' * ‖x - a‖ + ε' * ‖x - a‖ := add_le_add hpart1 hpart2
          _ = ε * ‖x - a‖ := by dsimp only [ε']; ring
      calc |∑ j ∈ W.active x, W.v j x *
              ((f (s j) - f a + inner ℝ (d (s j)) (a - s j)) +
                inner ℝ (d (s j) - d a) (x - a))|
          ≤ ∑ j ∈ W.active x, |W.v j x *
              ((f (s j) - f a + inner ℝ (d (s j)) (a - s j)) +
                inner ℝ (d (s j) - d a) (x - a))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ W.active x, W.v j x * (ε * ‖x - a‖) := Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ W.active x, W.v j x) * (ε * ‖x - a‖) := (Finset.sum_mul _ _ _).symm
        _ = ε * ‖x - a‖ := by rw [hsum1, one_mul]
  have hfbar_fderiv_C : ∀ a ∈ C, fderiv ℝ fbar a = innerSL ℝ (d a) :=
    fun a ha => (hfbar_hasFDeriv_C a ha).fderiv
  have hfbar_diff : Differentiable ℝ fbar := by
    intro x
    by_cases hx : x ∈ C
    · exact (hfbar_hasFDeriv_C x hx).differentiableAt
    · exact (hfbar_hasFDeriv_compl x hx).differentiableAt
  -- Step 6 (Claim #3): `Continuous (fderiv ℝ fbar)`, hence `ContDiff ℝ 1 fbar`.
  have hfderiv_cont : Continuous (fderiv ℝ fbar) := by
    rw [continuous_iff_continuousAt]
    intro a
    by_cases ha : a ∈ C
    · rw [Metric.continuousAt_iff]
      intro ε hε
      let M : ℝ := (129 ^ n : ℝ) * (160 * W.const_fderiv) + 3
      have hM_pos : 0 < M := by
        have h1 : 0 ≤ (129 ^ n : ℝ) * (160 * W.const_fderiv) :=
          mul_nonneg (by positivity) (mul_nonneg (by norm_num) W.const_fderiv_nonneg)
        linarith
      let ε' : ℝ := ε / (2 * M)
      have hε' : 0 < ε' := by positivity
      let K : Set (Euc n) := C ∩ Metric.closedBall a 1
      have hK_comp : IsCompact K := (isCompact_closedBall a 1).inter_left hC
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htaylor K Set.inter_subset_left hK_comp ε' hε'
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hd a ha) ε' hε'
      let δ : ℝ := min (1 / 6) (min (δ₁ / 6) (δ₂ / 12))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hδ_le_sixth : δ ≤ 1 / 6 := min_le_left _ _
      have hδ_le_δ₁ : 6 * δ ≤ δ₁ := by
        have : δ ≤ δ₁ / 6 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hδ_lt_δ₂ : 6 * δ < δ₂ := by
        have : δ ≤ δ₂ / 12 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hxa
      rw [dist_eq_norm, hfbar_fderiv_C a ha]
      by_cases hxC : x ∈ C
      · rw [hfbar_fderiv_C x hxC, ← map_sub]
        have hd_le : ‖d x - d a‖ ≤ ε' := by
          rw [← dist_eq_norm]
          exact (hδ₂ hxC (by linarith)).le
        calc ‖innerSL ℝ (d x - d a)‖
            ≤ ‖d x - d a‖ := norm_innerSL_le _
          _ ≤ ε' := hd_le
          _ < ε := by
              dsimp only [ε']
              have hM_ge : 1 ≤ M := by
                have h1 : 0 ≤ (129 ^ n : ℝ) * (160 * W.const_fderiv) :=
                  mul_nonneg (by positivity) (mul_nonneg (by norm_num) W.const_fderiv_nonneg)
                linarith
              have : 2 * M ≥ 2 := by linarith
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
      · have hx_compl : x ∈ Cᶜ := hxC
        have hrx_pos : 0 < whitneyRadius C x := whitneyRadius_pos hC hC_ne hx_compl
        obtain ⟨b, hbC, hxb_inf⟩ := hC.exists_infDist_eq_dist hC_ne x
        have hxb_le_xa : dist x b ≤ dist x a := by
          rw [← hxb_inf]
          exact Metric.infDist_le_dist_of_mem ha
        have hxb_sixth : dist x b ≤ 1 / 6 := hxb_le_xa.trans (hxa.le.trans hδ_le_sixth)
        have hxa_sixth : dist x a ≤ 1 / 6 := hxa.le.trans hδ_le_sixth
        obtain ⟨hrx_eq, _, hgeom_b⟩ := hgeom hx_compl hbC hxb_sixth
        obtain ⟨_, _, hgeom_a⟩ := hgeom hx_compl ha hxa_sixth
        have hxb_eq : dist x b = 20 * whitneyRadius C x := by
          rw [hrx_eq, hxb_inf]; ring
        have hba_le : dist b a ≤ 2 * dist x a := by
          linarith [dist_triangle b x a, dist_comm b x]
        have hbK : b ∈ K := ⟨hbC, Metric.mem_closedBall.mpr (by linarith)⟩
        have hdb_da : ‖d b - d a‖ ≤ ε' := by
          rw [← dist_eq_norm]
          exact (hδ₂ hbC (by linarith)).le
        have hsum1 : ∑ j ∈ W.active x, W.v j x = 1 :=
          W.sum_active_eq_one x hx_compl x
            ⟨Metric.mem_ball_self (by linarith), hx_compl⟩
        have hsum_fd0 : ∑ j ∈ W.active x, fderiv ℝ (W.v j) x = 0 :=
          W.sum_fderiv_active_eq_zero x hx_compl
        have hfd_x : fderiv ℝ fbar x =
            ∑ j ∈ W.active x, (P j x • fderiv ℝ (W.v j) x + W.v j x • innerSL ℝ (d (s j))) :=
          (hfbar_hasFDeriv_compl x hx_compl).fderiv
        -- Decompose `fderiv ℝ fbar x - innerSL ℝ (d b)` using `∑ D v_j = 0` and `∑ v_j = 1`.
        have hdecomp : fderiv ℝ fbar x - innerSL ℝ (d b) =
            ∑ j ∈ W.active x,
              ((P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x +
                W.v j x • innerSL ℝ (d (s j) - d b)) := by
          rw [hfd_x]
          have hzero : (0 : Euc n →L[ℝ] ℝ) =
              ∑ j ∈ W.active x, (f b + inner ℝ (d b) (x - b)) • fderiv ℝ (W.v j) x := by
            rw [← Finset.smul_sum, hsum_fd0, smul_zero]
          have hdb_sum : innerSL ℝ (d b) =
              ∑ j ∈ W.active x, W.v j x • innerSL ℝ (d b) := by
            rw [← Finset.sum_smul, hsum1, one_smul]
          calc (∑ j ∈ W.active x,
                  (P j x • fderiv ℝ (W.v j) x + W.v j x • innerSL ℝ (d (s j)))) -
                innerSL ℝ (d b)
              = (∑ j ∈ W.active x,
                  (P j x • fderiv ℝ (W.v j) x + W.v j x • innerSL ℝ (d (s j)))) -
                (∑ j ∈ W.active x,
                  ((f b + inner ℝ (d b) (x - b)) • fderiv ℝ (W.v j) x +
                    W.v j x • innerSL ℝ (d b))) := by
                  congr 1
                  rw [Finset.sum_add_distrib, ← hzero, zero_add, ← hdb_sum]
            _ = ∑ j ∈ W.active x,
                  ((P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x +
                    W.v j x • innerSL ℝ (d (s j) - d b)) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [sub_smul, map_sub, smul_sub]
                  abel
        have hbound_b : ‖fderiv ℝ fbar x - innerSL ℝ (d b)‖ ≤
            ((129 ^ n : ℝ) * (160 * W.const_fderiv) + 2) * ε' := by
          rw [hdecomp]
          have hsplit : ∑ j ∈ W.active x,
              ((P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x +
                W.v j x • innerSL ℝ (d (s j) - d b)) =
              (∑ j ∈ W.active x,
                (P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x) +
              (∑ j ∈ W.active x, W.v j x • innerSL ℝ (d (s j) - d b)) :=
            Finset.sum_add_distrib
          rw [hsplit]
          have hterm1 : ∀ j ∈ W.active x,
              ‖(P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x‖ ≤
                160 * W.const_fderiv * ε' := by
            intro j hj
            obtain ⟨_, hdist_bs_rx, hdist_bs6⟩ := hgeom_b j hj
            obtain ⟨_, _, hdist_as6⟩ := hgeom_a j hj
            have hdist_sja : dist (s j) a ≤ 6 * dist x a := by rwa [dist_comm]
            have hdist_sjb_rx : dist (s j) b ≤ 120 * whitneyRadius C x := by
              rw [dist_comm]
              linarith
            have hsjK : s j ∈ K := ⟨hs_mem j, Metric.mem_closedBall.mpr (by linarith)⟩
            have hnorm_sjb : ‖s j - b‖ ≤ δ₁ := by
              rw [← dist_eq_norm, dist_comm]
              linarith
            have htay := hδ₁ (s j) hsjK b hbK hnorm_sjb
            have hdsj_da : ‖d (s j) - d a‖ ≤ ε' := by
              rw [← dist_eq_norm]
              exact (hδ₂ (hs_mem j) (by linarith)).le
            have hdsj_db : ‖d (s j) - d b‖ ≤ 2 * ε' := by
              calc ‖d (s j) - d b‖
                  = ‖(d (s j) - d a) - (d b - d a)‖ := by abel_nf
                _ ≤ ‖d (s j) - d a‖ + ‖d b - d a‖ := norm_sub_le _ _
                _ ≤ ε' + ε' := add_le_add hdsj_da hdb_da
                _ = 2 * ε' := by ring
            have hPdiff : P j x - (f b + inner ℝ (d b) (x - b)) =
                (f (s j) - f b + inner ℝ (d (s j)) (b - s j)) +
                  inner ℝ (d (s j) - d b) (x - b) := by
              dsimp only [P]
              have hin := inner_sub_eq (d (s j)) (d b) x b (s j)
              linarith
            have habs_P : |P j x - (f b + inner ℝ (d b) (x - b))| ≤
                160 * ε' * whitneyRadius C x := by
              rw [hPdiff]
              have hp1 : |f (s j) - f b + inner ℝ (d (s j)) (b - s j)| ≤
                  120 * ε' * whitneyRadius C x := by
                have heq : f (s j) - f b + inner ℝ (d (s j)) (b - s j) =
                    -(f b - f (s j) - inner ℝ (d (s j)) (b - s j)) := by ring
                rw [heq, abs_neg]
                calc |f b - f (s j) - inner ℝ (d (s j)) (b - s j)|
                    ≤ ε' * ‖s j - b‖ := htay
                  _ = ε' * dist (s j) b := by rw [dist_eq_norm]
                  _ ≤ ε' * (120 * whitneyRadius C x) :=
                      mul_le_mul_of_nonneg_left hdist_sjb_rx hε'.le
                  _ = 120 * ε' * whitneyRadius C x := by ring
              have hp2 : |inner ℝ (d (s j) - d b) (x - b)| ≤
                  40 * ε' * whitneyRadius C x := by
                calc |inner ℝ (d (s j) - d b) (x - b)|
                    ≤ ‖d (s j) - d b‖ * ‖x - b‖ := abs_real_inner_le_norm _ _
                  _ ≤ (2 * ε') * ‖x - b‖ :=
                      mul_le_mul_of_nonneg_right hdsj_db (norm_nonneg _)
                  _ = (2 * ε') * (20 * whitneyRadius C x) := by
                      rw [← dist_eq_norm, hxb_eq]
                  _ = 40 * ε' * whitneyRadius C x := by ring
              calc |(f (s j) - f b + inner ℝ (d (s j)) (b - s j)) +
                      inner ℝ (d (s j) - d b) (x - b)|
                  ≤ |f (s j) - f b + inner ℝ (d (s j)) (b - s j)| +
                      |inner ℝ (d (s j) - d b) (x - b)| := abs_add_le _ _
                _ ≤ 120 * ε' * whitneyRadius C x + 40 * ε' * whitneyRadius C x :=
                    add_le_add hp1 hp2
                _ = 160 * ε' * whitneyRadius C x := by ring
            rw [norm_smul, Real.norm_eq_abs]
            calc |P j x - (f b + inner ℝ (d b) (x - b))| * ‖fderiv ℝ (W.v j) x‖
                ≤ (160 * ε' * whitneyRadius C x) * (W.const_fderiv / whitneyRadius C x) :=
                  mul_le_mul habs_P (W.norm_fderiv_le x hx_compl j) (norm_nonneg _) (by positivity)
              _ = 160 * W.const_fderiv * ε' := by
                  field_simp [hrx_pos.ne']
          have hsum1_le : ‖∑ j ∈ W.active x,
              (P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x‖ ≤
              (129 ^ n : ℝ) * (160 * W.const_fderiv) * ε' := by
            calc ‖∑ j ∈ W.active x,
                    (P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x‖
                ≤ ∑ j ∈ W.active x,
                    ‖(P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _j ∈ W.active x, (160 * W.const_fderiv * ε') :=
                  Finset.sum_le_sum hterm1
              _ = ((W.active x).card : ℝ) * (160 * W.const_fderiv * ε') := by
                  simp
              _ ≤ (129 ^ n : ℝ) * (160 * W.const_fderiv * ε') := by
                  refine mul_le_mul_of_nonneg_right ?_
                    (mul_nonneg (mul_nonneg (by norm_num) W.const_fderiv_nonneg) hε'.le)
                  exact_mod_cast W.active_card_le x hx_compl
              _ = (129 ^ n : ℝ) * (160 * W.const_fderiv) * ε' := by ring
          have hterm2 : ∀ j ∈ W.active x,
              ‖W.v j x • innerSL ℝ (d (s j) - d b)‖ ≤ W.v j x * (2 * ε') := by
            intro j hj
            obtain ⟨_, _, hdist_as6⟩ := hgeom_a j hj
            have hdist_sja : dist (s j) a ≤ 6 * dist x a := by rwa [dist_comm]
            have hdsj_da : ‖d (s j) - d a‖ ≤ ε' := by
              rw [← dist_eq_norm]
              exact (hδ₂ (hs_mem j) (by linarith)).le
            have hdsj_db : ‖d (s j) - d b‖ ≤ 2 * ε' := by
              calc ‖d (s j) - d b‖
                  = ‖(d (s j) - d a) - (d b - d a)‖ := by abel_nf
                _ ≤ ‖d (s j) - d a‖ + ‖d b - d a‖ := norm_sub_le _ _
                _ ≤ ε' + ε' := add_le_add hdsj_da hdb_da
                _ = 2 * ε' := by ring
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (W.v_nonneg j x)]
            exact mul_le_mul_of_nonneg_left ((norm_innerSL_le _).trans hdsj_db) (W.v_nonneg j x)
          have hsum2_le : ‖∑ j ∈ W.active x, W.v j x • innerSL ℝ (d (s j) - d b)‖ ≤ 2 * ε' := by
            calc ‖∑ j ∈ W.active x, W.v j x • innerSL ℝ (d (s j) - d b)‖
                ≤ ∑ j ∈ W.active x, ‖W.v j x • innerSL ℝ (d (s j) - d b)‖ := norm_sum_le _ _
              _ ≤ ∑ j ∈ W.active x, W.v j x * (2 * ε') := Finset.sum_le_sum hterm2
              _ = (∑ j ∈ W.active x, W.v j x) * (2 * ε') := (Finset.sum_mul _ _ _).symm
              _ = 2 * ε' := by rw [hsum1, one_mul]
          calc ‖(∑ j ∈ W.active x,
                  (P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x) +
                (∑ j ∈ W.active x, W.v j x • innerSL ℝ (d (s j) - d b))‖
              ≤ ‖∑ j ∈ W.active x,
                  (P j x - (f b + inner ℝ (d b) (x - b))) • fderiv ℝ (W.v j) x‖ +
                ‖∑ j ∈ W.active x, W.v j x • innerSL ℝ (d (s j) - d b)‖ := norm_add_le _ _
            _ ≤ (129 ^ n : ℝ) * (160 * W.const_fderiv) * ε' + 2 * ε' :=
                add_le_add hsum1_le hsum2_le
            _ = ((129 ^ n : ℝ) * (160 * W.const_fderiv) + 2) * ε' := by ring
        calc ‖fderiv ℝ fbar x - innerSL ℝ (d a)‖
            = ‖(fderiv ℝ fbar x - innerSL ℝ (d b)) + (innerSL ℝ (d b) - innerSL ℝ (d a))‖ := by
                abel_nf
          _ ≤ ‖fderiv ℝ fbar x - innerSL ℝ (d b)‖ + ‖innerSL ℝ (d b) - innerSL ℝ (d a)‖ :=
              norm_add_le _ _
          _ ≤ ((129 ^ n : ℝ) * (160 * W.const_fderiv) + 2) * ε' + ε' := by
              refine add_le_add hbound_b ?_
              rw [← map_sub]
              exact (norm_innerSL_le _).trans hdb_da
          _ = M * ε' := by dsimp only [M]; ring
          _ = ε / 2 := by dsimp only [ε']; field_simp [hM_pos.ne']
          _ < ε := by linarith
    · -- On `Cᶜ`, `fbar` is `C¹` on an open neighborhood of `a`, so `fderiv ℝ fbar` is continuous.
      have hcd_a : ContDiffAt ℝ 1 fbar a :=
        hfbar_cd_compl.contDiffAt (hC.isOpen_compl.mem_nhds ha)
      exact (hcd_a.continuousAt_fderiv (by simp))
  exact ⟨fbar, contDiff_one_iff_fderiv.mpr ⟨hfbar_diff, hfderiv_cont⟩, hfbar_on_C, hfbar_fderiv_C⟩

end

end AnalysisBase.GeometricMeasure
