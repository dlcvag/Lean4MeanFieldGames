/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Interpolation and `C²` limits (packet `S5-EXIST`, step 3, analysis part)

Plan: see `ViscousHJStaticGlobal.lean`.  Free of PDE content.

* `interp_fderiv_le`: the Landau-type inequality `‖Dg(x)‖ ≤ 2a/τ + Mτ` for `|g| ≤ a` and
  `‖D²g‖ ≤ M`.
* `interp_small`: the form used for Cauchy sequences.
* `cauchy_limit_unif`: a uniformly Cauchy sequence of maps into a complete space converges
  uniformly.
* `c2_limit`: if `F k ∈ C³` converge pointwise to `u`, with `‖D²F k‖ ≤ K₂` and
  `‖D(D F k · e)‖`-second derivatives `≤ K₃`, then `DF k` and `D²F k` converge uniformly and `u` is
  `C²` with the limits as derivatives.  The proof is by interpolation twice, with no use of the
  Arzelà–Ascoli theorem.
-/

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.Parabolic

section Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Landau-type interpolation inequality.**  If `g ∈ C²`, `|g| ≤ a` and `‖D²g‖ ≤ M` on `E`,
then `‖Dg(x)‖ ≤ 2a/τ + Mτ` for every `τ > 0`. -/
theorem interp_fderiv_le {g : E → ℝ} (hg : ContDiff ℝ 2 g) {a M : ℝ} (ha : ∀ y, |g y| ≤ a)
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M) {τ : ℝ} (hτ : 0 < τ) (x : E) :
    ‖fderiv ℝ g x‖ ≤ 2 * a / τ + M * τ := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha x)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hd1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hlip : ∀ y, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ M * ‖y - x‖ := fun y =>
    (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd1 z)
      (fun z _ => hM z) (mem_univ x) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (add_nonneg (div_nonneg (by linarith) hτ.le) (mul_nonneg hM0 hτ.le)) (fun v hv => ?_)
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => g (x + s • v) - g x - s * fderiv ℝ g x v)
      (fderiv ℝ g (x + s • v) v - fderiv ℝ g x v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
      have := ((hasDerivAt_id s).smul_const v).const_add x
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g (x + s • v) v) s :=
      (hdg (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => s * fderiv ℝ g x v) (fderiv ℝ g x v) s := by
      simpa using (hasDerivAt_id s).mul_const (fderiv ℝ g x v)
    exact (h2.sub_const (g x)).sub h3
  have hbound : ∀ s ∈ Ico (0 : ℝ) τ,
      ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖ ≤ M * τ := by
    intro s hs
    have hn : ‖x + s • v - x‖ = s := by
      rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have h1 := hlip (x + s • v)
    rw [hn] at h1
    have e : fderiv ℝ g (x + s • v) v - fderiv ℝ g x v =
        (fderiv ℝ g (x + s • v) - fderiv ℝ g x) v := rfl
    rw [e]
    calc ‖(fderiv ℝ g (x + s • v) - fderiv ℝ g x) v‖
        ≤ ‖fderiv ℝ g (x + s • v) - fderiv ℝ g x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * s := by rw [hv, mul_one]; exact h1
      _ ≤ M * τ := mul_le_mul_of_nonneg_left hs.2.le hM0
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => g (x + s • v) - g x - s * fderiv ℝ g x v)
    (f' := fun s => fderiv ℝ g (x + s • v) v - fderiv ℝ g x v) (a := 0) (b := τ) (C := M * τ)
    (fun s _ => (hψ s).hasDerivWithinAt) hbound τ ⟨hτ.le, le_rfl⟩
  simp only [zero_smul, add_zero, sub_self, zero_mul, sub_zero, Real.norm_eq_abs] at key
  rw [Real.norm_eq_abs]
  set d := fderiv ℝ g x v with hd
  have k1 := abs_le.mp key
  have k2 := abs_le.mp (ha (x + τ • v))
  have k3 := abs_le.mp (ha x)
  have h1 : τ * d ≤ 2 * a + M * τ * τ := by nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  have h2 : -(τ * d) ≤ 2 * a + M * τ * τ := by nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  have h3 : |d| * τ ≤ 2 * a + M * τ * τ := by
    rw [← abs_of_pos hτ, ← abs_mul, abs_of_pos hτ, mul_comm]
    exact abs_le.mpr ⟨by linarith, h1⟩
  have h4 : |d| ≤ (2 * a + M * τ * τ) / τ := by rw [le_div_iff₀ hτ]; exact h3
  calc |d| ≤ (2 * a + M * τ * τ) / τ := h4
    _ = 2 * a / τ + M * τ := by field_simp

/-- **The interpolation inequality in the form used for Cauchy sequences.**  If `g ∈ C²`,
`‖D²g‖ ≤ M` and `|g| ≤ δ² / (16 (M + 1))`, then `‖Dg‖ ≤ δ`. -/
theorem interp_small {g : E → ℝ} (hg : ContDiff ℝ 2 g) {M δ : ℝ} (hM0 : 0 ≤ M) (hδ : 0 < δ)
    (ha : ∀ y, |g y| ≤ δ ^ 2 / (16 * (M + 1)))
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M) (x : E) : ‖fderiv ℝ g x‖ ≤ δ := by
  have hM1 : 0 < M + 1 := by linarith
  have hτ : 0 < δ / (4 * (M + 1)) := by positivity
  have h := interp_fderiv_le hg ha hM hτ x
  have e1 : 2 * (δ ^ 2 / (16 * (M + 1))) / (δ / (4 * (M + 1))) = δ / 2 := by
    field_simp
    ring
  have e2 : M * (δ / (4 * (M + 1))) ≤ δ / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Interp

section Cauchy

/-- A uniformly Cauchy sequence of maps into a complete space converges uniformly. -/
theorem cauchy_limit_unif {X V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {f : ℕ → X → V}
    (h : ∀ δ > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → ∀ y, ‖f k y - f m y‖ ≤ δ) :
    ∃ g : X → V, TendstoUniformly f g atTop := by
  have hex : ∀ y : X, ∃ l : V, Tendsto (fun k => f k y) atTop (𝓝 l) := by
    intro y
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ => ?_)
    obtain ⟨N, hN⟩ := h (δ / 2) (by linarith)
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have := hN k m hk hm y
    linarith
  choose g hg using hex
  refine ⟨g, Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := h (δ / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with k hk y
  have hlim : Tendsto (fun m => ‖f m y - f k y‖) atTop (𝓝 ‖g y - f k y‖) :=
    ((hg y).sub tendsto_const_nhds).norm
  have : ‖g y - f k y‖ ≤ δ / 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hN m k hm hk y
  rw [dist_eq_norm]
  linarith

end Cauchy

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first derivative of a difference. -/
theorem fderiv_sub_fun {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y :=
  funext fun y => fderiv_fun_sub (hf y) (hg y)

/-- **`C²` limits by interpolation.**  Let `F k ∈ C³` converge pointwise to `u`, uniformly in the
sense `hc`, with `‖D²F k‖ ≤ K₂` and `‖D²(DF k · e)‖ ≤ K₃` for `‖e‖ ≤ 1`.  Then `DF k` and `D²F k`
converge uniformly to `g₁` and `g₂`, `u` has the derivative `g₁` and `g₁` has the derivative `g₂`,
and `u ∈ C²`. -/
theorem c2_limit {F : ℕ → E → ℝ} {u : E → ℝ} (hF : ∀ k, ContDiff ℝ 3 (F k)) {K2 K3 : ℝ}
    (hK2 : ∀ k y, ‖fderiv ℝ (fderiv ℝ (F k)) y‖ ≤ K2)
    (hK3 : ∀ k, ∀ e : E, ‖e‖ ≤ 1 → ∀ y,
      ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (F k) z e)) y‖ ≤ K3)
    (hc : ∀ δ > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → ∀ y, |F k y - F m y| ≤ δ)
    (hlim : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (u y))) :
    ∃ (g1 : E → E →L[ℝ] ℝ) (g2 : E → E →L[ℝ] (E →L[ℝ] ℝ)),
      TendstoUniformly (fun k => fderiv ℝ (F k)) g1 atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (fderiv ℝ (F k))) g2 atTop ∧
      (∀ y, HasFDerivAt u (g1 y) y) ∧ (∀ y, HasFDerivAt g1 (g2 y) y) ∧ ContDiff ℝ 2 u := by
  have hK20 : 0 ≤ K2 := (norm_nonneg _).trans (hK2 0 0)
  have hK30 : 0 ≤ K3 := (norm_nonneg _).trans (hK3 0 0 (by simp) 0)
  have hF2 : ∀ k, ContDiff ℝ 2 (F k) := fun k => (hF k).of_le (by norm_num)
  have hFd : ∀ k, Differentiable ℝ (F k) := fun k => (hF k).differentiable (by norm_num)
  have hDF1 : ∀ k, ContDiff ℝ 2 (fderiv ℝ (F k)) := fun k =>
    (hF k).fderiv_right (m := 2) (by norm_num)
  have hDFd : ∀ k, Differentiable ℝ (fderiv ℝ (F k)) := fun k =>
    (hDF1 k).differentiable (by norm_num)
  -- first derivatives are uniformly Cauchy
  have S1 : ∀ δ > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → ∀ y,
      ‖fderiv ℝ (F k) y - fderiv ℝ (F m) y‖ ≤ δ := by
    intro δ hδ
    have hpos : 0 < δ ^ 2 / (16 * (2 * K2 + 1)) := by positivity
    obtain ⟨N, hN⟩ := hc _ hpos
    refine ⟨N, fun k m hk hm y => ?_⟩
    have hg2 : ContDiff ℝ 2 (fun z => F k z - F m z) := (hF2 k).sub (hF2 m)
    have e1 := fderiv_sub_fun (hFd k) (hFd m)
    have hM : ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => F k z - F m z)) z‖ ≤ 2 * K2 := by
      intro z
      rw [e1, fderiv_fun_sub (hDFd k z) (hDFd m z)]
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (F k)) z‖ + ‖fderiv ℝ (fderiv ℝ (F m)) z‖ := norm_sub_le _ _
        _ ≤ 2 * K2 := by linarith [hK2 k z, hK2 m z]
    have := interp_small hg2 (by linarith) hδ (fun z => hN k m hk hm z) hM y
    rwa [e1] at this
  obtain ⟨g1, hg1⟩ := cauchy_limit_unif (f := fun k y => fderiv ℝ (F k) y) S1
  -- second derivatives are uniformly Cauchy
  have S3 : ∀ δ > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → ∀ y,
      ‖fderiv ℝ (fderiv ℝ (F k)) y - fderiv ℝ (fderiv ℝ (F m)) y‖ ≤ δ := by
    intro δ hδ
    have hpos : 0 < δ ^ 2 / (16 * (2 * K3 + 1)) := by positivity
    obtain ⟨N, hN⟩ := S1 _ hpos
    refine ⟨N, fun k m hk hm y => ?_⟩
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le (fun e' he' => ?_)
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le (fun e he => ?_)
    have hh : ∀ j, ContDiff ℝ 2 (fun z => fderiv ℝ (F j) z e) := fun j =>
      (hDF1 j).clm_apply contDiff_const
    have hhd : ∀ j z, HasFDerivAt (fun z => fderiv ℝ (F j) z e)
        ((fderiv ℝ (fderiv ℝ (F j)) z).flip e) z := by
      intro j z
      have := (hDFd j z).hasFDerivAt.clm_apply (hasFDerivAt_const e z)
      simpa using this
    have hgd : ContDiff ℝ 2 (fun z => fderiv ℝ (F k) z e - fderiv ℝ (F m) z e) :=
      (hh k).sub (hh m)
    have hM : ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (F k) z e - fderiv ℝ (F m) z e)) z‖
        ≤ 2 * K3 := by
      intro z
      have e1 := fderiv_sub_fun ((hh k).differentiable (by norm_num))
        ((hh m).differentiable (by norm_num))
      have hd1 : ∀ j, Differentiable ℝ (fderiv ℝ (fun z => fderiv ℝ (F j) z e)) := fun j =>
        ((hh j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      rw [e1, fderiv_fun_sub (hd1 k z) (hd1 m z)]
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (F k) z e)) z‖ +
            ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (F m) z e)) z‖ := norm_sub_le _ _
        _ ≤ 2 * K3 := by linarith [hK3 k e he.le z, hK3 m e he.le z]
    have hsmall : ∀ z, |fderiv ℝ (F k) z e - fderiv ℝ (F m) z e| ≤
        δ ^ 2 / (16 * (2 * K3 + 1)) := by
      intro z
      have h1 := hN k m hk hm z
      have h2 : |(fderiv ℝ (F k) z - fderiv ℝ (F m) z) e| ≤
          ‖fderiv ℝ (F k) z - fderiv ℝ (F m) z‖ * ‖e‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      rw [he, mul_one] at h2
      have : (fderiv ℝ (F k) z - fderiv ℝ (F m) z) e =
          fderiv ℝ (F k) z e - fderiv ℝ (F m) z e := rfl
      rw [this] at h2
      exact h2.trans h1
    have hfin := interp_small hgd (by linarith) hδ hsmall hM y
    have e1 := fderiv_sub_fun ((hh k).differentiable (by norm_num))
      ((hh m).differentiable (by norm_num))
    rw [e1] at hfin
    have hev : ((fderiv ℝ (fun z => fderiv ℝ (F k) z e) y -
        fderiv ℝ (fun z => fderiv ℝ (F m) z e) y) e') =
        ((fderiv ℝ (fderiv ℝ (F k)) y - fderiv ℝ (fderiv ℝ (F m)) y) e') e := by
      rw [(hhd k y).fderiv, (hhd m y).fderiv]
      rfl
    have := ((fderiv ℝ (fun z => fderiv ℝ (F k) z e) y -
        fderiv ℝ (fun z => fderiv ℝ (F m) z e) y)).le_opNorm e'
    rw [he', mul_one, hev] at this
    exact (this.trans hfin)
  obtain ⟨g2, hg2⟩ := cauchy_limit_unif (f := fun k y => fderiv ℝ (fderiv ℝ (F k)) y) S3
  have hD1 : ∀ y, HasFDerivAt u (g1 y) y := fun y =>
    hasFDerivAt_of_tendstoUniformly hg1 (fun k x => (hFd k x).hasFDerivAt) hlim y
  have hD2 : ∀ y, HasFDerivAt g1 (g2 y) y := fun y =>
    hasFDerivAt_of_tendstoUniformly hg2 (fun k x => (hDFd k x).hasFDerivAt)
      (fun x => hg1.tendsto_at x) y
  refine ⟨g1, g2, hg1, hg2, hD1, hD2, ?_⟩
  have hfd : fderiv ℝ u = g1 := funext fun y => (hD1 y).fderiv
  have hfd2 : fderiv ℝ g1 = g2 := funext fun y => (hD2 y).fderiv
  have hg2c : Continuous g2 := by
    refine hg2.continuous (Eventually.of_forall fun k => ?_).frequently
    exact (((hF k).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).continuous
  have hc1 : ContDiff ℝ 1 g1 :=
    contDiff_one_iff_fderiv.mpr ⟨fun y => (hD2 y).differentiableAt, by rw [hfd2]; exact hg2c⟩
  have hdu : Differentiable ℝ u := fun y => (hD1 y).differentiableAt
  have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [this, contDiff_succ_iff_fderiv]
  exact ⟨hdu, by simp, by rw [hfd]; exact hc1⟩

end Limit

end PDEBase.Parabolic

end
