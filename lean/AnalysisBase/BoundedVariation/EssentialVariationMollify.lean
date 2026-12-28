/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.EssentialVariation

/-!
# Mollification in one variable, for Evans–Gariepy Theorem 5.21

Evans–Gariepy, Theorem 5.21 (p. 245), step 2: for `g` integrable on `ℝ` and a mollifying kernel
`k` the function `g ⋆ k` is smooth, and its derivative pairs with a test function `ψ` as
`∫ (g ⋆ k)' ψ = - ∫ g (ψ ⋆ k)'`.

## Main results

* `AnalysisBase.BoundedVariation.integral_deriv_mol_mul`: the pairing identity.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The mollification `g ⋆ k` of `g` by `k`: `x ↦ ∫ g t * k (x - t) dt`. -/
abbrev mulConv (g k : ℝ → ℝ) : ℝ → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k

theorem mulConv_apply (g k : ℝ → ℝ) (x : ℝ) : mulConv g k x = ∫ t, g t * k (x - t) := by
  simp [mulConv, convolution_def]

variable {g k : ℝ → ℝ}

theorem hasDerivAt_mol (hg : Integrable g volume) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (x : ℝ) : HasDerivAt (mulConv g k) (mulConv g (deriv k) x) x :=
  hkc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg.locallyIntegrable hk x

theorem contDiff_mol (hg : Integrable g volume) (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    ContDiff ℝ 2 (mulConv g k) :=
  hkc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg.locallyIntegrable hk

/-- Fubini: the pairing of `g ⋆ k` with `ψ'` is the pairing of `g` with `ψ' ⋆ k`, for even `k`. -/
theorem integral_mol_mul (hg : Integrable g volume) (hk : Continuous k) (hkc : HasCompactSupport k)
    (hke : ∀ x, k (-x) = k x) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, mulConv g k x * ψ x = ∫ t, g t * mulConv ψ k t := by
  have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have h1 : Integrable (fun p : ℝ × ℝ => g p.2 * k (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hkI
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have h2 : Integrable (fun p : ℝ × ℝ => g p.2 * k (p.1 - p.2) * ψ p.1) (volume.prod volume) :=
    h1.mul_bdd (c := M) (hψ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa using hM p.1)
  have h3 : ∫ x, mulConv g k x * ψ x = ∫ x, ∫ t, g t * k (x - t) * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mulConv_apply]
    rw [← integral_mul_const]
  rw [h3, integral_integral_swap h2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [mulConv_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : k (x - t) = k (t - x) := by rw [← hke, neg_sub]
  simp only [this]
  ring

/-- Integration by parts on `ℝ` for a `C¹` function against a compactly supported `C¹` function. -/
theorem integral_deriv_mul_eq_neg {F ψ : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : ∫ x, deriv F x * ψ x = - ∫ x, F x * deriv ψ x := by
  have hFd : ∀ x, HasDerivAt F (deriv F x) x := fun x =>
    ((hF.differentiable one_ne_zero) x).hasDerivAt
  have hψd : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x =>
    ((hψ.differentiable one_ne_zero) x).hasDerivAt
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hc1 : HasCompactSupport (fun x => deriv F x * ψ x) := hψc.mul_left
  have hc2 : HasCompactSupport (fun x => F x * deriv ψ x) := (hψc.deriv).mul_left
  have hi1 : Integrable (fun x => deriv F x * ψ x) volume :=
    (hF'c.mul hψ.continuous).integrable_of_hasCompactSupport hc1
  have hi2 : Integrable (fun x => F x * deriv ψ x) volume :=
    (hFc.mul hψ'c).integrable_of_hasCompactSupport hc2
  have hi0 : Integrable (fun x => F x * ψ x) volume :=
    (hFc.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => F x * ψ x) (f' := fun x => deriv F x * ψ x + F x * deriv ψ x)
    (fun x => (hFd x).mul (hψd x)) (hi1.add hi2) hi0
  rw [integral_add hi1 hi2] at h
  linarith

/-- **The pairing identity** (Evans–Gariepy, Theorem 5.21, step 2):
`∫ (g ⋆ k)' ψ = - ∫ g (ψ ⋆ k)'`, for an even `C²` kernel `k` with compact support. -/
theorem integral_deriv_mol_mul (hg : Integrable g volume) (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) (hke : ∀ x, k (-x) = k x) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, deriv (mulConv g k) x * ψ x = - ∫ t, g t * deriv (mulConv ψ k) t := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hmol : ContDiff ℝ 1 (mulConv g k) := (contDiff_mol hg hk hkc).of_le (by norm_num)
  rw [integral_deriv_mul_eq_neg hmol hψ hψc]
  congr 1
  have hd : deriv (mulConv ψ k) = mulConv (deriv ψ) k := by
    funext t
    exact (HasCompactSupport.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hψc hψ
      (hk1.continuous.locallyIntegrable) t).deriv
  rw [hd]
  exact integral_mol_mul hg hk1.continuous hkc hke (hψ.continuous_deriv le_rfl) hψc.deriv

/-- An even, nonnegative `C²` kernel of integral one supported in `[-ε, ε]`. -/
structure IsKernel (ε : ℝ) (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 k
  compact : HasCompactSupport k
  even : ∀ x, k (-x) = k x
  nonneg : ∀ x, 0 ≤ k x
  integral_eq_one : ∫ x, k x = 1
  supp : ∀ x, k x ≠ 0 → |x| ≤ ε

theorem IsKernel.integrable {ε : ℝ} {k : ℝ → ℝ} (hk : IsKernel ε k) : Integrable k volume :=
  (hk.smooth.continuous).integrable_of_hasCompactSupport hk.compact

/-- Mollifying a test function by a kernel gives a test function, supported `ε` further out. -/
theorem IsKernel.testFunction {ε : ℝ} {k : ℝ → ℝ} (hk : IsKernel ε k) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {c d : ℝ}
    (hs : tsupport ψ ⊆ Icc c d) (hb : ∀ x, |ψ x| ≤ 1) :
    ContDiff ℝ 1 (mulConv ψ k) ∧ HasCompactSupport (mulConv ψ k) ∧ tsupport (mulConv ψ k) ⊆
        Icc (c - ε) (d + ε)
      ∧ ∀ x, |mulConv ψ k x| ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hψc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hψ
      (hk.smooth.continuous.locallyIntegrable)
  · exact hψc.convolution (ContinuousLinearMap.mul ℝ ℝ) hk.compact
  · refine closure_minimal (fun t ht => ?_) isClosed_Icc
    by_contra hnot
    apply ht
    rw [mulConv_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.zero_apply]
    by_contra hne
    have h1 : ψ x ≠ 0 := left_ne_zero_of_mul hne
    have h2 : k (t - x) ≠ 0 := right_ne_zero_of_mul hne
    have hx := hs (subset_tsupport ψ h1)
    have hxt := hk.supp _ h2
    rw [abs_le] at hxt
    exact hnot ⟨by linarith [hx.2, hxt.1, hx.1], by linarith [hx.2, hxt.2, hx.1]⟩
  · intro t
    rw [mulConv_apply]
    have hint : Integrable (fun x => k (t - x)) volume :=
      (hk.integrable.comp_sub_left t)
    calc |∫ x, ψ x * k (t - x)| ≤ ∫ x, |ψ x * k (t - x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, k (t - x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
          (Eventually.of_forall fun x => ?_)
        change |ψ x * k (t - x)| ≤ k (t - x)
        rw [abs_mul, abs_of_nonneg (hk.nonneg _)]
        exact mul_le_of_le_one_left (hk.nonneg _) (hb x)
      _ = 1 := by
        rw [integral_sub_left_eq_self (fun x => k x) volume t]; exact hk.integral_eq_one

/-- **The duality bound** (Evans–Gariepy, Theorem 5.21, step 2): the pairing of the derivative of
the mollification `g ⋆ k` of `g = f 1_{(a,b)}` with a test function `ψ` supported in `[c, d]`,
`a + ε < c`, `d < b - ε`, `|ψ| ≤ 1`, is at most the variation `‖Df‖(a, b)`. -/
theorem ofReal_integral_deriv_mol_le {f : ℝ → ℝ} {a b ε : ℝ} {k : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hk : IsKernel ε k) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {c d : ℝ} (hs : tsupport ψ ⊆ Icc c d)
    (hb : ∀ x, |ψ x| ≤ 1) (hca : a < c - ε) (hdb : d + ε < b) :
    ENNReal.ofReal (∫ x, deriv (mulConv ((Ioo a b).indicator f) k) x * ψ x) ≤
        testVariation f a b := by
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  obtain ⟨h1, h2, h3, h4⟩ := hk.testFunction hψ hψc hs hb
  rw [integral_deriv_mol_mul hg hk.smooth hk.compact hk.even hψ hψc]
  have hsub : tsupport (mulConv ψ k) ⊆ Ioo a b := fun x hx => by
    have := h3 hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hφ : ContDiff ℝ 1 (fun x => -mulConv ψ k x) := h1.neg
  have hIg : ∫ x in Ioo a b, f x * deriv (fun x => -mulConv ψ k x) x =
      ∫ x, g x * deriv (fun x => -mulConv ψ k x) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)
      (f := fun x => g x * deriv (fun x => -mulConv ψ k x) x)
      (fun x hx => by simp [hgdef, indicator_of_notMem hx])]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun x hx => by simp [hgdef, indicator_of_mem hx])
  have e : ∫ x, g x * deriv (fun x => -mulConv ψ k x) x = - ∫ t, g t * deriv (mulConv ψ k) t := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [deriv.fun_neg]
  refine le_iSup_of_le ⟨fun x => -mulConv ψ k x, hφ, h2.neg, by simpa [tsupport_neg] using hsub,
    fun x => by simpa using h4 x⟩ ?_
  simp only
  rw [hIg, e]

/-- The distance of the mollification from `g x`, as an integral over the ball. -/
theorem abs_mol_sub_le_setIntegral {g k : ℝ → ℝ} {ε : ℝ} (hg : Integrable g volume)
    (hk : IsKernel ε k)
    (hε : 0 < ε) (hkb : ∀ y, k y ≤ 1 / ε) (x : ℝ) :
    |mulConv g k x - g x| ≤ ∫ t in closedBall x ε, |g t - g x| * k (x - t) := by
  have hkcont : Continuous k := hk.smooth.continuous
  have hkbd : ∀ y, ‖k y‖ ≤ 1 / ε := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk.nonneg y)]; exact hkb y
  have hkx : Integrable (fun t => k (x - t)) volume := hk.integrable.comp_sub_left x
  have int1 : Integrable (fun t => g t * k (x - t)) volume :=
    hg.mul_bdd (c := 1 / ε) (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hkbd _)
  have int2 : Integrable (fun t => g x * k (x - t)) volume := hkx.const_mul _
  have e : mulConv g k x - g x = ∫ t, (g t - g x) * k (x - t) := by
    have h1 : ∫ t, g x * k (x - t) = g x := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun y => k y) volume x,
        hk.integral_eq_one, mul_one]
    rw [mulConv_apply]
    conv_lhs => rw [← h1]
    rw [← integral_sub int1 int2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; ring
  have hB : ∀ t ∉ closedBall x ε, |g t - g x| * k (x - t) = 0 := by
    intro t ht
    by_contra hne
    have := hk.supp _ (right_ne_zero_of_mul hne)
    apply ht
    rw [mem_closedBall, Real.dist_eq, ← abs_neg, neg_sub]
    exact this
  have hint : IntegrableOn (fun t => |g t - g x|) (closedBall x ε) volume := by
    have := (hg.integrableOn (s := closedBall x ε)).sub
      (integrableOn_const (μ := volume) (s := closedBall x ε) (C := g x)
        (measure_closedBall_lt_top.ne))
    exact this.abs
  calc |mulConv g k x - g x| = |∫ t, (g t - g x) * k (x - t)| := by rw [e]
    _ ≤ ∫ t, |(g t - g x) * k (x - t)| := abs_integral_le_integral_abs
    _ = ∫ t in closedBall x ε, |(g t - g x) * k (x - t)| :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          rw [abs_mul, abs_of_nonneg (hk.nonneg _)]; exact hB t ht)).symm
    _ = ∫ t in closedBall x ε, |g t - g x| * k (x - t) := by
        refine setIntegral_congr_fun measurableSet_closedBall (fun t _ => ?_)
        simp only [abs_mul, abs_of_nonneg (hk.nonneg _)]

/-- The mollification is close to `g` at points where the averages of `|g - g x|` are small. -/
theorem abs_mol_sub_le {g k : ℝ → ℝ} {ε : ℝ} (hg : Integrable g volume) (hk : IsKernel ε k)
    (hε : 0 < ε) (hkb : ∀ y, k y ≤ 1 / ε) (x : ℝ) :
    |mulConv g k x - g x| ≤ 2 * ⨍ y in closedBall x ε, ‖g y - g x‖ := by
  have hkcont : Continuous k := hk.smooth.continuous
  have hkbd : ∀ y, ‖k y‖ ≤ 1 / ε := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk.nonneg y)]; exact hkb y
  have hint : IntegrableOn (fun t => |g t - g x|) (closedBall x ε) volume := by
    have := (hg.integrableOn (s := closedBall x ε)).sub
      (integrableOn_const (μ := volume) (s := closedBall x ε) (C := g x)
        (measure_closedBall_lt_top.ne))
    exact this.abs
  have hint2 : IntegrableOn (fun t => |g t - g x| * k (x - t)) (closedBall x ε) volume :=
    hint.mul_bdd (c := 1 / ε)
        (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hkbd _)
  have hvol : volume.real (closedBall x ε) = 2 * ε := by
    rw [Real.volume_real_closedBall]
    exact hε.le
  calc |mulConv g k x - g x| ≤ ∫ t in closedBall x ε, |g t - g x| * k (x - t) :=
        abs_mol_sub_le_setIntegral hg hk hε hkb x
    _ ≤ ∫ t in closedBall x ε, |g t - g x| * (1 / ε) :=
        setIntegral_mono_on hint2 (hint.mul_const _) measurableSet_closedBall
          (fun t _ => mul_le_mul_of_nonneg_left (hkb _) (abs_nonneg _))
    _ = 2 * ⨍ y in closedBall x ε, ‖g y - g x‖ := by
        rw [integral_mul_const, setAverage_eq, hvol]
        simp only [Real.norm_eq_abs, smul_eq_mul]
        field_simp

/-- For every `ε > 0` there is a kernel supported in `[-ε, ε]` bounded by `1 / ε`. -/
theorem exists_kernel {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ → ℝ, IsKernel ε k ∧ ∀ y, k y ≤ 1 / ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.nonneg_normed,
    b.integral_normed, ?_⟩, ?_⟩
  · exact fun x => b.normed_neg x
  · intro x hx
    have : x ∈ Function.support (b.normed volume) := hx
    rw [b.support_normed_eq] at this
    rw [mem_ball, Real.dist_eq, sub_zero] at this
    exact this.le
  · intro y
    refine (b.normed_le_div_measure_closedBall_rIn volume y).trans ?_
    have : volume.real (closedBall (0 : ℝ) (ε / 2)) = ε := by
      rw [Real.volume_real_closedBall]
      · ring
      · positivity
    simp only [b, this]
    exact le_rfl

open Classical in
/-- A chosen kernel supported in `[-ε, ε]` and bounded by `1 / ε`, for `ε > 0`. -/
def kern (ε : ℝ) : ℝ → ℝ := if h : 0 < ε then Classical.choose (exists_kernel h) else 0

theorem kern_spec {ε : ℝ} (hε : 0 < ε) : IsKernel ε (kern ε) ∧ ∀ y, kern ε y ≤ 1 / ε := by
  simp only [kern, dif_pos hε]
  exact Classical.choose_spec (exists_kernel hε)

/-- At a Lebesgue point `x` of `g`, the mollifications `g ⋆ kern ε` converge to `g x`. -/
theorem tendsto_mol_of_lebesgue {g : ℝ → ℝ} (hg : Integrable g volume) {x : ℝ}
    (hx : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖g y - g x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => mulConv g (kern ε) x) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun r : ℝ => 2 * ⨍ y in closedBall x r, ‖g y - g x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hx.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [Real.norm_eq_abs]
  exact abs_mol_sub_le hg (kern_spec hε').1 hε' (kern_spec hε').2 x

end

end AnalysisBase.BoundedVariation
