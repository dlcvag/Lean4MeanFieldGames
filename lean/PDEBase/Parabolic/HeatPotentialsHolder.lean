/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatKernelIntegrals
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatSmoothing
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.HeatKernelDerivativeMoments

/-!
# Parabolic Hölder estimates for the Duhamel and Cauchy heat potentials

Parabolic Schauder-type bounds on `ℝⁿ × [0, T]` (`ParabolicPoint`, `parabolicSlab`) for
`w = heatDuhamel f` under bounded spatially `α`-Hölder forcing `IsHolderForcingOn` (no time
continuity assumed), `∂_t w - Δ w = f` when `t ↦ f(y, t)` is continuous on `[0, T]`, and
parabolic `α`-Hölder regularity of `D²_x (heatSemigroupExt 1 g)` for `g ∈ C^{2, α}(ℝⁿ)`.
Sources: Evans §2.3.1, Ladyženskaja–Solonnikov–Ural'ceva Ch. IV §§2–3, Gilbarg–Trudinger §4.1.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-! ### Parabolic metric, Hölder forcing, and metric helpers -/

/-- A point `(x, t) ∈ ℝⁿ × ℝ` equipped with the parabolic distance
`d((x₁, t₁), (x₂, t₂)) = ‖x₁ - x₂‖ + √|t₁ - t₂|`. -/
@[ext]
structure ParabolicPoint (n : ℕ) where
  /-- Spatial coordinate in `ℝⁿ`. -/
  space : EuclideanSpace ℝ (Fin n)
  /-- Time coordinate in `ℝ`. -/
  time : ℝ

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

instance instMetricSpaceParabolicPoint (n : ℕ) : MetricSpace (ParabolicPoint n) where
  dist p q := dist p.space q.space + Real.sqrt (dist p.time q.time)
  dist_self p := by simp
  dist_comm p q := by simp only [dist_comm]
  dist_triangle p q r := by
    have htm := (Real.sqrt_le_sqrt (dist_triangle p.time q.time r.time)).trans
      (sqrt_add_le_add_sqrt dist_nonneg dist_nonneg)
    linarith [dist_triangle p.space q.space r.space]
  eq_of_dist_eq_zero {p q} h := by
    have : 0 ≤ dist p.space q.space := dist_nonneg
    have : 0 ≤ Real.sqrt (dist p.time q.time) := Real.sqrt_nonneg _
    exact ParabolicPoint.ext (eq_of_dist_eq_zero (by linarith))
      (eq_of_dist_eq_zero ((Real.sqrt_eq_zero dist_nonneg).mp (by linarith)))

@[simp]
theorem parabolicPoint_dist_eq {n : ℕ} (p q : ParabolicPoint n) :
    dist p q = dist p.space q.space + Real.sqrt (dist p.time q.time) := rfl

/-- The parabolic slab `ℝⁿ × [0, T]` as a subset of `ParabolicPoint n`. -/
def parabolicSlab (n : ℕ) (T : ℝ) : Set (ParabolicPoint n) :=
  {p | p.time ∈ Icc 0 T}

/-- Hypotheses on a jointly measurable forcing `f : ℝⁿ → ℝ → ℝ` on `ℝⁿ × [0, T]`:
bounded by `M` and `α`-Hölder continuous in space with constant `H`, uniformly in `s ∈ [0, T]`,
with no continuity in time assumed. -/
structure IsHolderForcingOn {n : ℕ} (T : ℝ) (α : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (M : ℝ) (H : ℝ≥0) : Prop where
  /-- Joint Borel measurability in `(y, s)`. -/
  meas : Measurable (Function.uncurry f)
  /-- Uniform bound `‖f y s‖ ≤ M` for `s ∈ [0, T]`. -/
  bound : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s ∈ Icc 0 T, ‖f y s‖ ≤ M
  /-- Uniform spatial `α`-Hölder condition for `s ∈ [0, T]`. -/
  holder : ∀ s ∈ Icc 0 T, HolderWith H α (fun y => f y s)

private lemma isHolderForcingOn_nonneg_M {n : ℕ} {T : ℝ} {α : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (hT : 0 ≤ T) : 0 ≤ M :=
  (norm_nonneg _).trans (hf.bound 0 0 ⟨le_rfl, hT⟩)

private lemma isHolderForcingOn_continuous_slice {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun y => f y s) :=
  (hf.holder s hs).continuous hα

private lemma holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {u : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r u s := fun x hx y hy => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {u : X → Y}
    (h : ∀ x y : X, dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r u :=
  holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => h x y)

private lemma holderOnWith_of_one_bounded {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C1 CB r : ℝ≥0} {u : X → Y} {s : Set X} (h1 : HolderOnWith C1 1 u s)
    (hbd : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤ (CB : ℝ)) (hr1 : r ≤ 1) :
    HolderOnWith (C1 + CB) r u s := by
  refine holderOnWith_of_dist_le fun x hx y hy => ?_
  have hlip : dist (u x) (u y) ≤ (C1 : ℝ) * dist x y := by
    simpa [NNReal.coe_one, Real.rpow_one] using h1.dist_le hx hy
  by_cases hd0 : dist x y = 0
  · rw [hd0] at hlip ⊢; exact hlip.trans (by simp only [mul_zero]; positivity)
  have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
  by_cases hd1 : dist x y ≤ 1
  · have hdr : dist x y ≤ dist x y ^ (r : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hdp hd1 hr1
    exact hlip.trans ((mul_le_mul_of_nonneg_left hdr C1.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right CB.coe_nonneg) (by positivity)))
  · have h1dr : 1 ≤ dist x y ^ (r : ℝ) := Real.one_le_rpow (le_of_not_ge hd1) r.coe_nonneg
    exact ((hbd x hx y hy).trans_eq (mul_one _).symm).trans
      ((mul_le_mul_of_nonneg_left h1dr CB.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C1.coe_nonneg) (by positivity)))

private lemma holderOnWith_parabolic_of_split_one {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {u : ParabolicPoint n → Y} {s : Set (ParabolicPoint n)} {Cx Ct C : ℝ≥0}
    (hCx : (Cx : ℝ) ≤ (C : ℝ)) (hCt : (Ct : ℝ) ≤ (C : ℝ))
    (hsp : ∀ p ∈ s, ∀ q ∈ s, dist (u p) (u ⟨q.space, p.time⟩) ≤ (Cx : ℝ) * dist p.space q.space)
    (htm : ∀ p ∈ s, ∀ q ∈ s,
      dist (u ⟨q.space, p.time⟩) (u q) ≤ (Ct : ℝ) * Real.sqrt (dist p.time q.time)) :
    HolderOnWith C 1 u s := by
  refine holderOnWith_of_dist_le fun p hp q hq =>
    (dist_triangle _ _ _).trans ((add_le_add (hsp p hp q hq) (htm p hp q hq)).trans ?_)
  simp only [parabolicPoint_dist_eq, NNReal.coe_one, Real.rpow_one]
  exact (add_le_add (mul_le_mul_of_nonneg_right hCx dist_nonneg)
    (mul_le_mul_of_nonneg_right hCt (Real.sqrt_nonneg _))).trans_eq (by ring)

private lemma rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : b ^ p - a ^ p ≤ (b - a) ^ p := by
  let a0 : ℝ≥0 := NNReal.mk a ha; let d0 : ℝ≥0 := NNReal.mk (b - a) (sub_nonneg.mpr hab)
  have h : ((a0 + d0 : ℝ≥0) : ℝ) ^ p ≤ (a0 : ℝ) ^ p + (d0 : ℝ) ^ p := by
    exact_mod_cast NNReal.rpow_add_le_add_rpow a0 d0 hp0 hp1
  rw [show ((a0 + d0 : ℝ≥0) : ℝ) = a + (b - a) from rfl, add_sub_cancel] at h
  simp only [a0, d0, NNReal.coe_mk] at h; linarith

private lemma norm_sum_single_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖∑ i : Fin n, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
      (n : ℝ) * ‖B‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  have hs : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by rw [norm_eq_sqrt_real_inner]; simp
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hs (norm_nonneg B)) hs (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

private lemma intervalIntegrable_const_mul_sub_rpow_ab {C a b t p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ => C * (t - s) ^ p) volume a b := by
  simpa only [sub_sub_cancel] using (((intervalIntegral.intervalIntegrable_rpow'
    (a := t - b) (b := t - a) hp).const_mul C).comp_sub_left t).symm

private lemma intervalIntegrable_const_mul_sub_rpow {C t a p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ => C * (t - s) ^ p) volume a t :=
  intervalIntegrable_const_mul_sub_rpow_ab hp

private lemma intervalIntegral_const_mul_sub_rpow_eq {A p t a b : ℝ} (hp : -1 < p) :
    ∫ s in a..b, A * (t - s) ^ p = (A / (p + 1)) * ((t - a) ^ (p + 1) - (t - b) ^ (p + 1)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ p) t,
    integral_rpow (Or.inl hp)]; ring

private lemma intervalIntegral_zero_t_const_mul_sub_rpow {C t p : ℝ} (hp : -1 < p) :
    ∫ s in (0 : ℝ)..t, C * (t - s) ^ p = C * t ^ (p + 1) / (p + 1) := by
  rw [intervalIntegral_const_mul_sub_rpow_eq hp, sub_zero, sub_self,
    Real.zero_rpow (by linarith), sub_zero]; ring

private lemma integral_rpow_half_diff_le {α t₁ t₂ T : ℝ} (hα0 : 0 < α)
    (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ (α / 2) - (t₁ - s) ^ (α / 2)) ≤
      T ^ (α / 2) * (t₂ - t₁) := by
  have hi : ∀ t : ℝ, IntervalIntegrable (fun s : ℝ => (t - s) ^ (α / 2)) volume 0 t₁ :=
    fun t => by
      simpa [one_mul] using intervalIntegrable_const_mul_sub_rpow_ab (C := 1) (a := 0) (b := t₁)
        (t := t) (by linarith : -1 < α / 2)
  have h1 := intervalIntegral_const_mul_sub_rpow_eq (A := 1) (p := α / 2) (t := t₂) (a := 0)
    (b := t₁) (by linarith)
  have h2 := intervalIntegral_zero_t_const_mul_sub_rpow (C := 1) (t := t₁) (p := α / 2)
    (by linarith)
  simp only [one_mul, sub_zero] at h1 h2
  have : 0 ≤ (t₂ - t₁) ^ (α / 2 + 1) / (α / 2 + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht12) _) (by linarith)
  have hdrop : (1 / (α / 2 + 1)) * (t₂ ^ (α / 2 + 1) - (t₂ - t₁) ^ (α / 2 + 1)) -
      t₁ ^ (α / 2 + 1) / (α / 2 + 1) ≤ (t₂ ^ (α / 2 + 1) - t₁ ^ (α / 2 + 1)) / (α / 2 + 1) := by
    linarith [show (1 / (α / 2 + 1)) * (t₂ ^ (α / 2 + 1) - (t₂ - t₁) ^ (α / 2 + 1)) -
        t₁ ^ (α / 2 + 1) / (α / 2 + 1) = (t₂ ^ (α / 2 + 1) - t₁ ^ (α / 2 + 1)) / (α / 2 + 1) -
          (t₂ - t₁) ^ (α / 2 + 1) / (α / 2 + 1) by ring]
  have hmono : ∫ u in t₁..t₂, u ^ (α / 2) ≤ ∫ _ in t₁..t₂, T ^ (α / 2) :=
    intervalIntegral.integral_mono_on ht12 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      intervalIntegrable_const fun u hu => Real.rpow_le_rpow (ht₁.trans hu.1) (hu.2.trans ht₂)
        (by linarith)
  rw [intervalIntegral.integral_sub (hi t₂) (hi t₁), h1, h2]
  exact hdrop.trans ((integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α / 2))).symm.trans_le
    (hmono.trans_eq (by simp [smul_eq_mul, mul_comm])))

/-! ### Duhamel potential: measurability, bounds, first & second derivatives -/

private lemma ae_mem_Ioo_of_Ioc (a t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc a t)), s ∈ Ioo a t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [show ∀ᵐ s ∂volume, s ≠ t by simp [ae_iff] ] with s hne hs
  exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩

private lemma measurable_heatKernel_slice {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n (x - p.1) (t - p.2)) :=
  by unfold heatKernel; fun_prop

private lemma stronglyMeasurable_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    StronglyMeasurable (fun s : ℝ => heatCauchy (fun y => f y s) x (t - s)) :=
  ((measurable_heatKernel_slice x t).mul hf.meas).stronglyMeasurable.integral_prod_left'

private lemma aestronglyMeasurable_fderiv_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (htT : t ≤ T) :
    AEStronglyMeasurable (fun s : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s)) x)
      (volume.restrict (Ioc 0 t)) := by
  let L₁ := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  let a := fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    (-(heatKernel n (x - p.1) (t - p.2) / (2 * (t - p.2)))) * f p.1 p.2
  have ha_meas : Measurable a :=
    (((measurable_heatKernel_slice x t).div (by fun_prop)).neg).mul hf.meas
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => L₁ (x - p.1)) :=
    L₁.continuous.comp (continuous_const.sub continuous_fst)
  have : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := secondCountableTopologyEither_of_left _ _
  refine ((ha_meas.stronglyMeasurable.smul
    hsub.stronglyMeasurable).integral_prod_left' (μ := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩; have hτ : 0 < t - s := sub_pos.mpr hs.2
  rw [(hasFDerivAt_heatCauchy_of_memLp le_top
    (memLp_top_of_bounded (isHolderForcingOn_continuous_slice hα hf hsT)
      (fun y => hf.bound y s hsT)) x hτ).2.fderiv]
  congr 1; ext y u
  have hisl : ∀ w, L₁ w = innerSL ℝ w := fun _ => rfl
  simp only [Pi.smul_apply', smul_apply, (hasFDerivAt_heatKernel (x - y) hτ).fderiv,
    a, smul_eq_mul, hisl]; ring

private lemma aestronglyMeasurable_fderiv_fderiv_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (htT : t ≤ T) :
    AEStronglyMeasurable (fun s : ℝ =>
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x)
      (volume.restrict (Ioc 0 t)) := by
  let L₁ := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun w => (innerSL ℝ w).smulRight (innerSL ℝ w)
  let a := fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    (-(heatKernel n (x - p.1) (t - p.2) / (2 * (t - p.2)))) * f p.1 p.2
  let b := fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    (heatKernel n (x - p.1) (t - p.2) / (4 * (t - p.2) ^ 2)) * f p.1 p.2
  have ha_meas : Measurable a :=
    (((measurable_heatKernel_slice x t).div (by fun_prop)).neg).mul hf.meas
  have hb_meas : Measurable b := ((measurable_heatKernel_slice x t).div (by fun_prop)).mul hf.meas
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => L₁ (x - p.1)) :=
    L₁.continuous.comp (continuous_const.sub continuous_fst)
  have : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    secondCountableTopologyEither_of_left _ _
  have hL₂_sm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ => L₂ (x - p.1)) :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.comp₂ hsub hsub).stronglyMeasurable
  refine (((ha_meas.stronglyMeasurable.smul_const L₁).add
    (hb_meas.stronglyMeasurable.smul hL₂_sm)).integral_prod_left'
    (μ := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩; have hτ : 0 < t - s := sub_pos.mpr hs.2
  rw [fderiv_fderiv_heatCauchy_eq_integral (isHolderForcingOn_continuous_slice hα hf hsT)
    (fun y => hf.bound y s hsT) x hτ]
  congr 1; ext y u v
  simp only [Pi.add_apply, Pi.smul_apply', fderiv_fderiv_heatKernel_eq (x - y) hτ, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, L₁, L₂, a, b]; ring

private lemma intervalIntegrable_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s => heatCauchy (fun y => f y s) x (t - s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
    (stronglyMeasurable_heatCauchy_slice hf x t).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
  exact heatCauchy_norm_le (isHolderForcingOn_continuous_slice hα hf hsT)
    (fun y => hf.bound y s hsT) x (sub_pos.mpr hs.2)

private lemma intervalIntegrable_fderiv_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s =>
      fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s)) x) volume 0 t := by
  have hg_int := intervalIntegrable_const_mul_sub_rpow (C := heatKernelDerivMoment n 1 0 * M)
    (t := t) (a := 0) (by norm_num : (-1 : ℝ) < -(1 / 2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0] at hg_int ⊢
  refine hg_int.mono' (aestronglyMeasurable_fderiv_heatCauchy_slice hα hf x htT) ?_
  filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
  simpa only [norm_iteratedFDeriv_one, Nat.cast_one, neg_div] using
    norm_iteratedFDeriv_heatCauchy_le (k := 1)
      (isHolderForcingOn_continuous_slice hα hf hsT).aestronglyMeasurable
      (fun y => hf.bound y s hsT) x (sub_pos.mpr hs.2)

private lemma intervalIntegrable_fderiv_fderiv_heatCauchy_slice {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s =>
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x) volume 0 t := by
  have : (0 : ℝ) < α := hα
  have hg_int := intervalIntegrable_const_mul_sub_rpow
    (C := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)) (t := t) (a := 0)
    (p := (α : ℝ) / 2 - 1) (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0] at hg_int ⊢
  refine hg_int.mono' (aestronglyMeasurable_fderiv_fderiv_heatCauchy_slice hα hf x htT) ?_
  filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
  exact norm_fderiv_fderiv_heatCauchy_le_holder
    (isHolderForcingOn_continuous_slice hα hf hsT).aestronglyMeasurable
    (fun y => hf.bound y s hsT) (hf.holder s hsT) x (sub_pos.mpr hs.2)

/-- `heatDuhamel f x 0 = 0`. -/
@[simp]
theorem heatDuhamel_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatDuhamel f x 0 = 0 := by simp [heatDuhamel]

/-- **Duhamel item (a), value bound:** `|w(x, t)| ≤ t * M` for `t ∈ [0, T]`. -/
theorem abs_heatDuhamel_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |heatDuhamel f x t| ≤ t * M := by
  rw [heatDuhamel, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht0 (by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
    exact heatCauchy_norm_le
      (isHolderForcingOn_continuous_slice hα hf ⟨hs.1.le, hs.2.le.trans htT⟩)
      (fun y => hf.bound y s ⟨hs.1.le, hs.2.le.trans htT⟩) x (sub_pos.mpr hs.2))
    intervalIntegrable_const).trans_eq (by simp [smul_eq_mul])

/-- **Duhamel item (a), spatial differentiability:** for `t ∈ [0, T]`, `w(·, t)` is Fréchet
differentiable everywhere on `ℝⁿ` with `D_x w(x, t) = ∫₀ᵗ D_x (Φ(t - s) ⋆ f(·, s))(x) ds`. -/
theorem hasFDerivAt_heatDuhamel_holder {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    HasFDerivAt (fun z => heatDuhamel f z t)
      (∫ s in (0 : ℝ)..t,
        fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s)) x) x := by
  rcases ht0.eq_or_lt with rfl | _
  · simp [heatDuhamel_zero, hasFDerivAt_const]
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z s => fderiv ℝ (fun w => heatCauchy (fun y => f y s) w (t - s)) z)
    (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z => Set.uIoc_of_le ht0 ▸
      (stronglyMeasurable_heatCauchy_slice hf z t).aestronglyMeasurable.restrict)
    (intervalIntegrable_heatCauchy_slice hα hf x ht0 htT)
    (Set.uIoc_of_le ht0 ▸ aestronglyMeasurable_fderiv_heatCauchy_slice hα hf x htT)
    ?_ (intervalIntegrable_const_mul_sub_rpow (C := heatKernelDerivMoment n 1 0 * M)
      (t := t) (a := 0) (by norm_num : (-1 : ℝ) < -(1 / 2))) ?_ <;>
  · filter_upwards [show ∀ᵐ s ∂volume, s ≠ t by simp [ae_iff] ] with s hne hs z _
    have hlt := lt_of_le_of_ne (Set.uIoc_of_le ht0 ▸ hs).2 hne
    have hsT : s ∈ Icc 0 T := ⟨(Set.uIoc_of_le ht0 ▸ hs).1.le, hlt.le.trans htT⟩
    have hcs := isHolderForcingOn_continuous_slice hα hf hsT
    first
    | simpa only [norm_iteratedFDeriv_one, Nat.cast_one, neg_div] using
        norm_iteratedFDeriv_heatCauchy_le (k := 1) hcs.aestronglyMeasurable
          (fun y => hf.bound y s hsT) z (sub_pos.mpr hlt)
    | exact ((contDiff_heatCauchy hcs.aestronglyMeasurable (fun y => hf.bound y s hsT)
        (sub_pos.mpr hlt)).differentiable (by simp) z).hasFDerivAt

/-- **Duhamel item (a), gradient bound:**
`‖D_x w(x, t)‖ ≤ 2 * heatKernelDerivMoment n 1 0 * √t * M` for `t ∈ [0, T]`. -/
theorem norm_fderiv_heatDuhamel_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖fderiv ℝ (fun z => heatDuhamel f z t) x‖ ≤
      2 * heatKernelDerivMoment n 1 0 * √t * M := by
  rw [(hasFDerivAt_heatDuhamel_holder hα hf x ht0 htT).fderiv]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht0 (by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one, neg_div] using
      norm_iteratedFDeriv_heatCauchy_le (k := 1)
        (isHolderForcingOn_continuous_slice hα hf ⟨hs.1.le, hs.2.le.trans htT⟩).aestronglyMeasurable
        (fun y => hf.bound y s ⟨hs.1.le, hs.2.le.trans htT⟩) x (sub_pos.mpr hs.2))
    (intervalIntegrable_const_mul_sub_rpow (C := heatKernelDerivMoment n 1 0 * M) (t := t)
      (a := 0) (by norm_num : (-1 : ℝ) < -(1 / 2)))).trans_eq (by
        rw [intervalIntegral_zero_t_const_mul_sub_rpow (by norm_num : (-1 : ℝ) < -(1 / 2)),
          show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)

/-- Uniform gradient bound over `[0, T]`:
`‖D_x w(x, t)‖ ≤ 2 * heatKernelDerivMoment n 1 0 * √T * M`. -/
theorem norm_fderiv_heatDuhamel_le_T {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖fderiv ℝ (fun z => heatDuhamel f z t) x‖ ≤
      2 * heatKernelDerivMoment n 1 0 * √T * M := by
  have := isHolderForcingOn_nonneg_M hf (ht0.trans htT)
  have := heatKernelDerivMoment_nonneg n 1 0; have := Real.sqrt_le_sqrt htT
  exact (norm_fderiv_heatDuhamel_le hα hf x ht0 htT).trans (by gcongr)

/-- **Duhamel item (b), second spatial differentiability:** for `t ∈ [0, T]`, `D_x w(·, t)` is
Fréchet differentiable everywhere on `ℝⁿ` with
`D²_x w(x, t) = ∫₀ᵗ D²_x (Φ(t - s) ⋆ f(·, s))(x) ds`. -/
theorem hasFDerivAt_fderiv_heatDuhamel_holder {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    HasFDerivAt (fun z => fderiv ℝ (fun w => heatDuhamel f w t) z)
      (∫ s in (0 : ℝ)..t,
        fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t - s))) x) x := by
  rw [show (fun z => fderiv ℝ (fun w => heatDuhamel f w t) z) = fun z =>
    ∫ s in (0 : ℝ)..t, fderiv ℝ (fun w => heatCauchy (fun y => f y s) w (t - s)) z from
    funext fun z => (hasFDerivAt_heatDuhamel_holder hα hf z ht0 htT).fderiv]
  rcases ht0.eq_or_lt with rfl | _
  · simp [hasFDerivAt_const]
  have : (0 : ℝ) < α := hα
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z s => fderiv ℝ (fderiv ℝ (fun w => heatCauchy (fun y => f y s) w (t - s))) z)
    (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z =>
      Set.uIoc_of_le ht0 ▸ aestronglyMeasurable_fderiv_heatCauchy_slice hα hf z htT)
    (intervalIntegrable_fderiv_heatCauchy_slice hα hf x ht0 htT)
    (Set.uIoc_of_le ht0 ▸ aestronglyMeasurable_fderiv_fderiv_heatCauchy_slice hα hf x htT)
    ?_ (intervalIntegrable_const_mul_sub_rpow (C := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ))
      (t := t) (a := 0) (p := (α : ℝ) / 2 - 1) (by linarith)) ?_ <;>
  · filter_upwards [show ∀ᵐ s ∂volume, s ≠ t by simp [ae_iff] ] with s hne hs z _
    have hlt := lt_of_le_of_ne (Set.uIoc_of_le ht0 ▸ hs).2 hne
    have hsT : s ∈ Icc 0 T := ⟨(Set.uIoc_of_le ht0 ▸ hs).1.le, hlt.le.trans htT⟩
    have hcs := isHolderForcingOn_continuous_slice hα hf hsT
    first
    | exact norm_fderiv_fderiv_heatCauchy_le_holder hcs.aestronglyMeasurable
        (fun y => hf.bound y s hsT) (hf.holder s hsT) z (sub_pos.mpr hlt)
    | exact (((contDiff_heatCauchy hcs.aestronglyMeasurable (fun y => hf.bound y s hsT)
        (sub_pos.mpr hlt)).fderiv_right (m := 1) (by simp)).differentiable (by simp) z).hasFDerivAt

/-- **Duhamel item (b), Hessian bound:**
`‖D²_x w(x, t)‖ ≤ (2 / α) * heatKernelDerivMoment n 2 α * t ^ (α / 2) * H` for `t ∈ [0, T]`. -/
theorem norm_fderiv_fderiv_heatDuhamel_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x‖ ≤
      (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * t ^ ((α : ℝ) / 2) * (H : ℝ) := by
  have hα_pos : (0 : ℝ) < α := hα
  rw [(hasFDerivAt_fderiv_heatDuhamel_holder hα hf x ht0 htT).fderiv]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht0 (by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with s hs
    exact norm_fderiv_fderiv_heatCauchy_le_holder
      (isHolderForcingOn_continuous_slice hα hf ⟨hs.1.le, hs.2.le.trans htT⟩).aestronglyMeasurable
      (fun y => hf.bound y s ⟨hs.1.le, hs.2.le.trans htT⟩)
      (hf.holder s ⟨hs.1.le, hs.2.le.trans htT⟩) x (sub_pos.mpr hs.2))
    (intervalIntegrable_const_mul_sub_rpow (C := heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ))
      (t := t) (a := 0) (p := (α : ℝ) / 2 - 1) (by linarith))).trans_eq
    (by rw [intervalIntegral_zero_t_const_mul_sub_rpow (by linarith),
      show (α : ℝ) / 2 - 1 + 1 = (α : ℝ) / 2 by ring]; field_simp [hα_pos.ne'])

/-- Uniform Hessian bound over `[0, T]`:
`‖D²_x w(x, t)‖ ≤ (2 / α) * heatKernelDerivMoment n 2 α * T ^ (α / 2) * H`. -/
theorem norm_fderiv_fderiv_heatDuhamel_le_T {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x‖ ≤
      (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T ^ ((α : ℝ) / 2) * (H : ℝ) := by
  have := heatKernelDerivMoment_nonneg n 2 (α : ℝ); have : (0 : ℝ) < α := hα
  have := Real.rpow_le_rpow ht0 htT (by positivity)
  exact (norm_fderiv_fderiv_heatDuhamel_le hα hf x ht0 htT).trans (by gcongr)

/-! ### Duhamel potential items (c)–(d): parabolic Hölder regularity of `w` and `Dw` -/

/-- **Duhamel item (c), spatial Lipschitz estimate:**
`|w(x₁, t) - w(x₂, t)| ≤ 2 * heatKernelDerivMoment n 1 0 * √T * M * ‖x₁ - x₂‖`. -/
theorem norm_heatDuhamel_space_sub_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |heatDuhamel f x₁ t - heatDuhamel f x₂ t| ≤
      (2 * heatKernelDerivMoment n 1 0 * √T * M) * ‖x₁ - x₂‖ := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_heatDuhamel_holder hα hf z ht0 htT).differentiableAt)
    (fun z _ => norm_fderiv_heatDuhamel_le_T hα hf z ht0 htT) (mem_univ x₂) (mem_univ x₁)

/-- **Duhamel item (c), temporal Lipschitz estimate:** for `0 ≤ t₁ ≤ t₂ ≤ T`,
`|w(x, t₂) - w(x, t₁)| ≤ (M + (2 / α) * n * C_{2,α} * H * T^{α/2}) * (t₂ - t₁)`. -/
theorem norm_heatDuhamel_time_sub_le {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    |heatDuhamel f x t₂ - heatDuhamel f x t₁| ≤
      (M + (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
        T ^ ((α : ℝ) / 2)) * (t₂ - t₁) := by
  have hα_pos : (0 : ℝ) < α := hα
  let k₂ : ℝ → ℝ := fun s => heatCauchy (fun y => f y s) x (t₂ - s)
  let k₁ : ℝ → ℝ := fun s => heatCauchy (fun y => f y s) x (t₁ - s)
  have hk2_int := intervalIntegrable_heatCauchy_slice hα hf x (ht₁.trans ht12) ht₂
  have hk2_01 : IntervalIntegrable k₂ volume 0 t₁ := hk2_int.mono_set
    (Set.uIcc_of_le (ht₁.trans ht12) ▸ Set.uIcc_of_le ht₁ ▸ Icc_subset_Icc_right ht12)
  have hk2_12 : IntervalIntegrable k₂ volume t₁ t₂ := hk2_int.mono_set
    (Set.uIcc_of_le (ht₁.trans ht12) ▸ Set.uIcc_of_le ht12 ▸ Icc_subset_Icc_left ht₁)
  have hk1_01 := intervalIntegrable_heatCauchy_slice hα hf x ht₁ (ht12.trans ht₂)
  have hsplit : heatDuhamel f x t₂ - heatDuhamel f x t₁ =
      (∫ s in (0 : ℝ)..t₁, (k₂ s - k₁ s)) + ∫ s in t₁..t₂, k₂ s := by
    change (∫ s in (0 : ℝ)..t₂, k₂ s) - (∫ s in (0 : ℝ)..t₁, k₁ s) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hk2_01 hk2_12,
      intervalIntegral.integral_sub hk2_01 hk1_01]; ring
  let C₂ : ℝ := (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)
  have hC₂_nn : 0 ≤ C₂ := by have := heatKernelDerivMoment_nonneg n 2 (α : ℝ); positivity
  have hint_g1 : IntervalIntegrable (fun s : ℝ =>
      (2 / (α : ℝ)) * C₂ * ((t₂ - s) ^ ((α : ℝ) / 2) - (t₁ - s) ^ ((α : ℝ) / 2)))
      volume 0 t₁ := by
    have h2 : IntervalIntegrable (fun s => (1 : ℝ) * (t₂ - s) ^ ((α : ℝ) / 2)) volume 0 t₁ :=
      intervalIntegrable_const_mul_sub_rpow_ab (by linarith)
    have h1 : IntervalIntegrable (fun s => (1 : ℝ) * (t₁ - s) ^ ((α : ℝ) / 2)) volume 0 t₁ :=
      intervalIntegrable_const_mul_sub_rpow (by linarith)
    simpa only [one_mul] using (h2.sub h1).const_mul ((2 / (α : ℝ)) * C₂)
  have hmain : |∫ s in (0 : ℝ)..t₁, (k₂ s - k₁ s)| ≤
      (2 / (α : ℝ)) * C₂ * T ^ ((α : ℝ) / 2) * (t₂ - t₁) := by
    rw [← Real.norm_eq_abs]
    have hi : ‖∫ s in (0 : ℝ)..t₁, (k₂ s - k₁ s)‖ ≤ ∫ s in (0 : ℝ)..t₁,
        (2 / (α : ℝ)) * C₂ * ((t₂ - s) ^ ((α : ℝ) / 2) - (t₁ - s) ^ ((α : ℝ) / 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le ht₁ (by
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_mem_Ioo_of_Ioc 0 t₁] with s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans (ht12.trans ht₂)⟩
        simpa [Real.norm_eq_abs, C₂, mul_assoc] using abs_heatCauchy_time_sub_le_holder
          (hf.bound · s hsT) hα (hf.holder s hsT) x (sub_pos.mpr hs.2) (sub_le_sub_right ht12 s))
        hint_g1
    rw [intervalIntegral.integral_const_mul] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left (integral_rpow_half_diff_le hα_pos ht₁ ht12 ht₂)
      (by positivity)).trans_eq (by ring))
  have htail : |∫ s in t₁..t₂, k₂ s| ≤ M * (t₂ - t₁) := (Real.norm_eq_abs _).symm.trans_le
    ((intervalIntegral.norm_integral_le_of_norm_le ht12 (by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc t₁ t₂] with s hs
      have hsT : s ∈ Icc 0 T := ⟨ht₁.trans hs.1.le, hs.2.le.trans ht₂⟩
      exact heatCauchy_norm_le (isHolderForcingOn_continuous_slice hα hf hsT)
        (fun y => hf.bound y s hsT) x (sub_pos.mpr hs.2))
      intervalIntegrable_const).trans_eq (by simp [smul_eq_mul, mul_comm]))
  exact ((hsplit ▸ abs_add_le _ _).trans (add_le_add hmain htail)).trans_eq
    (by simp only [C₂]; ring)

/-- **Duhamel item (c), parabolic Lipschitz regularity:**
`w` is parabolically Lipschitz (`HolderOnWith _ 1`) on `ℝⁿ × [0, T]`. -/
theorem holderOnWith_heatDuhamel_parabolic_one {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) :
    let Cx := 2 * heatKernelDerivMoment n 1 0 * √T * M
    let Ct := M + (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
      T ^ ((α : ℝ) / 2)
    let C : ℝ≥0 := NNReal.mk (max Cx (Ct * √T)) (by
      have hM0 := isHolderForcingOn_nonneg_M hf hT
      have := heatKernelDerivMoment_nonneg n 1 0
      exact le_max_of_le_left (by positivity))
    HolderOnWith C 1 (fun p : ParabolicPoint n => heatDuhamel f p.space p.time)
      (parabolicSlab n T) := by
  intro Cx Ct C
  have hM0 := isHolderForcingOn_nonneg_M hf hT; have hC1 := heatKernelDerivMoment_nonneg n 1 0
  have hC2 := heatKernelDerivMoment_nonneg n 2 (α : ℝ); have hα_pos : (0 : ℝ) < α := hα
  let Cx0 : ℝ≥0 := NNReal.mk Cx (by positivity)
  let Ct0 : ℝ≥0 := NNReal.mk (Ct * √T) (by positivity)
  have hcase : ∀ qx : EuclideanSpace ℝ (Fin n), ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      |heatDuhamel f qx b - heatDuhamel f qx a| ≤ Ct * √T * √(b - a) :=
    fun qx {a b} ha hab hb => by
      have hba : b - a ≤ √T * √(b - a) :=
        (Real.mul_self_sqrt (sub_nonneg.mpr hab)).symm.trans_le
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
      exact (norm_heatDuhamel_time_sub_le hα hf qx ha hab hb).trans
        ((mul_le_mul_of_nonneg_left hba (by positivity)).trans_eq (by ring))
  refine holderOnWith_parabolic_of_split_one (Cx := Cx0) (Ct := Ct0)
    (le_max_left _ _) (le_max_right _ _)
    (fun p hp q _ => by
      dsimp only; rw [Real.dist_eq, dist_eq_norm]
      exact norm_heatDuhamel_space_sub_le hα hf p.space q.space hp.1 hp.2)
    (fun p hp q hq => by
      dsimp only; simp only [Real.dist_eq]
      rcases le_total p.time q.time with hpq | hqp
      · rw [abs_sub_comm, abs_sub_comm p.time q.time, abs_of_nonneg (sub_nonneg.mpr hpq)]
        exact hcase q.space hp.1 hpq hq.2
      · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]; exact hcase q.space hq.1 hqp hp.2)

/-- **Duhamel item (c), parabolic `α`-Hölder regularity:** for `0 < α < 1`,
`w` is parabolically `α`-Hölder (`HolderOnWith _ α`) on `ℝⁿ × [0, T]` with an explicit constant
in `n, α, T, M, H`. -/
theorem holderOnWith_heatDuhamel_parabolic {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) :
    let Cx := 2 * heatKernelDerivMoment n 1 0 * √T * M
    let Ct := M + (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
      T ^ ((α : ℝ) / 2)
    let C : ℝ≥0 := NNReal.mk (max Cx (Ct * √T) + 2 * T * M) (by
      have hM0 := isHolderForcingOn_nonneg_M hf hT
      have := heatKernelDerivMoment_nonneg n 1 0
      have : 0 ≤ max Cx (Ct * √T) := le_max_of_le_left (by positivity)
      positivity)
    HolderOnWith C α (fun p : ParabolicPoint n => heatDuhamel f p.space p.time)
      (parabolicSlab n T) := by
  intro Cx Ct C
  have hM0 := isHolderForcingOn_nonneg_M hf hT
  let CB : ℝ≥0 := NNReal.mk (2 * T * M) (by positivity)
  have h := holderOnWith_of_one_bounded (holderOnWith_heatDuhamel_parabolic_one hα0 hT hf)
    (CB := CB) (fun p hp q hq => by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add
        ((abs_heatDuhamel_le hα0 hf p.space hp.1 hp.2).trans (mul_le_mul_of_nonneg_right hp.2 hM0))
        ((abs_heatDuhamel_le hα0 hf q.space hq.1 hq.2).trans (mul_le_mul_of_nonneg_right hq.2 hM0))
        ).trans_eq (by simp only [CB, NNReal.coe_mk]; ring))) hα1
  convert h using 1; exact NNReal.eq (by simp only [C, CB, Cx, Ct, NNReal.coe_add, NNReal.coe_mk])

/-- **Duhamel item (d), spatial Lipschitz regularity of `Dw`:**
for `t ∈ [0, T]`, `D_x w(·, t)` is Lipschitz (`HolderWith _ 1`) on `ℝⁿ`. -/
theorem holderWith_fderiv_heatDuhamel_space_lip {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let C : ℝ≥0 := NNReal.mk ((2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) *
      T ^ ((α : ℝ) / 2) * (H : ℝ)) (by
        have hT0 : 0 ≤ T := ht0.trans htT
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        have : (0 : ℝ) < α := hα
        positivity)
    HolderWith C 1 (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun z => heatDuhamel f z t) x) := by
  intro C; refine holderWith_of_dist_le fun x₁ x₂ => ?_
  simpa [C, dist_eq_norm, NNReal.coe_one, Real.rpow_one] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hasFDerivAt_fderiv_heatDuhamel_holder hα hf z ht0 htT).differentiableAt)
      (fun z _ => norm_fderiv_fderiv_heatDuhamel_le_T hα hf z ht0 htT) (mem_univ x₂) (mem_univ x₁)

/-- **Duhamel item (d), spatial `α`-Hölder regularity of `Dw`:**
for `t ∈ [0, T]`, `D_x w(·, t)` satisfies `HolderWith _ α` on `ℝⁿ`. -/
theorem holderWith_fderiv_heatDuhamel_space {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let CL := (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T ^ ((α : ℝ) / 2) * (H : ℝ)
    let CB := 4 * heatKernelDerivMoment n 1 0 * √T * M
    let C : ℝ≥0 := NNReal.mk (CL + CB) (by
      have hM0 := isHolderForcingOn_nonneg_M hf hT
      have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
      have := heatKernelDerivMoment_nonneg n 1 0
      have : (0 : ℝ) < α := hα0
      positivity)
    HolderWith C α (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun z => heatDuhamel f z t) x) := by
  intro CL CB C
  have := isHolderForcingOn_nonneg_M hf hT; have := heatKernelDerivMoment_nonneg n 1 0
  let CB' : ℝ≥0 := NNReal.mk CB (by positivity); rw [← holderOnWith_univ]
  have h := holderOnWith_of_one_bounded
    ((holderWith_fderiv_heatDuhamel_space_lip hα0 hf ht0 htT).holderOnWith univ) (CB := CB')
    (fun x₁ _ x₂ _ => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_fderiv_heatDuhamel_le_T hα0 hf x₁ ht0 htT)
        (norm_fderiv_heatDuhamel_le_T hα0 hf x₂ ht0 htT)).trans_eq
        (by simp only [CB', CB, NNReal.coe_mk]; ring))) hα1
  convert h using 1; exact NNReal.eq (by simp only [C, CB', CL, CB, NNReal.coe_add, NNReal.coe_mk])

private lemma norm_fderiv_heatDuhamel_time_sub_of_rpow {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {p A B : ℝ} (hp_lt : -1 < p) (hp_neg : p < 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖fderiv ℝ (fun z => heatCauchy (fun y => f y s) z τ) x‖ ≤ A * τ ^ p)
    (h3 : ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖iteratedFDeriv ℝ 3 (fun z => heatCauchy (fun y => f y s) z τ) x‖ ≤ B * τ ^ (p - 1))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ‖fderiv ℝ (fun z => heatDuhamel f z t₂) x - fderiv ℝ (fun z => heatDuhamel f z t₁) x‖ ≤
      ((3 * A - (n : ℝ) * B / p) / (p + 1)) * (t₂ - t₁) ^ (p + 1) := by
  have hp1_pos : 0 < p + 1 := by linarith
  rcases eq_or_lt_of_le ht12 with rfl | ht12_lt
  · simp [Real.zero_rpow hp1_pos.ne']
  let δ : ℝ := t₂ - t₁; have hδ : 0 < δ := sub_pos.mpr ht12_lt
  rw [(hasFDerivAt_heatDuhamel_holder hα hf x ht₁ (ht12.trans ht₂)).fderiv,
    (hasFDerivAt_heatDuhamel_holder hα hf x (ht₁.trans ht12) ht₂).fderiv]
  let g₂ := fun s => fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t₂ - s)) x
  let g₁ := fun s => fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (t₁ - s)) x
  have hg₂ := intervalIntegrable_fderiv_heatCauchy_slice hα hf x (ht₁.trans ht12) ht₂
  have hg₁ := intervalIntegrable_fderiv_heatCauchy_slice hα hf x ht₁ (ht12.trans ht₂)
  let m : ℝ := max 0 (t₁ - δ)
  have hm0 : 0 ≤ m := le_max_left _ _; have hm_t₁ : m ≤ t₁ := max_le ht₁ (by linarith)
  have hdecomp : (∫ s in (0 : ℝ)..t₂, g₂ s) - (∫ s in (0 : ℝ)..t₁, g₁ s) =
      (∫ s in t₁..t₂, g₂ s) + (∫ s in m..t₁, (g₂ s - g₁ s)) +
        (∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)) := by
    have h2s : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ t₂ → IntervalIntegrable g₂ volume u v :=
      fun hu hv hvt => hg₂.mono_set
        (Set.uIcc_of_le (ht₁.trans ht12) ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    have h1s : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ t₁ → IntervalIntegrable g₁ volume u v :=
      fun hu hv hvt => hg₁.mono_set (Set.uIcc_of_le ht₁ ▸ Set.uIcc_of_le hv ▸ Icc_subset_Icc hu hvt)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h2s le_rfl ht₁ ht12)
        (h2s ht₁ ht12 le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
        (h2s le_rfl hm0 (hm_t₁.trans ht12)) (h2s hm0 hm_t₁ ht12),
      ← intervalIntegral.integral_add_adjacent_intervals (h1s le_rfl hm0 hm_t₁)
        (h1s hm0 hm_t₁ le_rfl), intervalIntegral.integral_sub (h2s le_rfl hm0 (hm_t₁.trans ht12))
        (h1s le_rfl hm0 hm_t₁), intervalIntegral.integral_sub (h2s hm0 hm_t₁ ht12)
        (h1s hm0 hm_t₁ le_rfl)]; abel
  have hpiece1 : ‖∫ s in t₁..t₂, g₂ s‖ ≤ (A / (p + 1)) * δ ^ (p + 1) :=
    (intervalIntegral.norm_integral_le_of_norm_le ht12 (by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc t₁ t₂] with s hs
      exact h1 s ⟨ht₁.trans hs.1.le, hs.2.le.trans ht₂⟩ (t₂ - s) (sub_pos.mpr hs.2))
      (intervalIntegrable_const_mul_sub_rpow hp_lt)).trans_eq
        (by rw [intervalIntegral_const_mul_sub_rpow_eq hp_lt, sub_self,
          Real.zero_rpow hp1_pos.ne', sub_zero])
  have hpiece2 : ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ ≤ (2 * A / (p + 1)) * δ ^ (p + 1) := by
    have hnorm : ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ ≤ ∫ s in m..t₁, 2 * A * (t₁ - s) ^ p :=
      intervalIntegral.norm_integral_le_of_norm_le hm_t₁ (by
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_mem_Ioo_of_Ioc m t₁] with s hs
        have hsT : s ∈ Icc 0 T := ⟨hm0.trans hs.1.le, hs.2.le.trans (ht12.trans ht₂)⟩
        have hτ₁ : 0 < t₁ - s := sub_pos.mpr hs.2
        have hrp := Real.rpow_le_rpow_of_nonpos hτ₁ (sub_le_sub_right ht12 s) hp_neg.le
        exact (norm_sub_le _ _).trans ((add_le_add (h1 s hsT (t₂ - s)
          (lt_of_lt_of_le hτ₁ (sub_le_sub_right ht12 s))) (h1 s hsT (t₁ - s) hτ₁)).trans
          (by linarith [mul_le_mul_of_nonneg_left hrp hA])))
        (intervalIntegrable_const_mul_sub_rpow hp_lt)
    have hpow : (t₁ - m) ^ (p + 1) ≤ δ ^ (p + 1) := Real.rpow_le_rpow (sub_nonneg.mpr hm_t₁)
      (by dsimp only [m]; linarith [le_max_right (0 : ℝ) (t₁ - δ)]) hp1_pos.le
    rw [intervalIntegral_const_mul_sub_rpow_eq hp_lt, sub_self, Real.zero_rpow hp1_pos.ne',
      sub_zero] at hnorm
    exact hnorm.trans (by gcongr)
  have hpiece3 : ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ ≤
      (-((n : ℝ) * B) / (p * (p + 1))) * δ ^ (p + 1) := by
    by_cases hm_eq : m = 0
    · simp only [hm_eq, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (div_nonneg_of_nonpos (neg_nonpos.mpr (by positivity))
        (mul_neg_of_neg_of_pos hp_neg hp1_pos).le) (Real.rpow_nonneg hδ.le _)
    have hm_val : m = t₁ - δ := max_eq_right (not_le.mp (fun h => hm_eq (max_eq_left h))).le
    have hne0 : (0 : ℝ) ∉ [[t₁ - m, t₁]] := by
      rw [Set.uIcc_of_le (by linarith : t₁ - m ≤ t₁)]
      intro h0; have : t₁ - m = δ := by rw [hm_val]; ring
      linarith [h0.1]
    have hb_int : IntervalIntegrable (fun s => (n : ℝ) * B * δ * (t₁ - s) ^ (p - 1)) volume 0 m :=
      by simpa only [sub_self, sub_sub_cancel] using
        (((intervalIntegral.intervalIntegrable_rpow (r := p - 1) (a := t₁ - m) (b := t₁)
          (Or.inr hne0)).const_mul ((n : ℝ) * B * δ)).comp_sub_left t₁).symm
    have hnorm : ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ ≤
        ∫ s in (0 : ℝ)..m, (n : ℝ) * B * δ * (t₁ - s) ^ (p - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hm0 ?_ hb_int
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_mem_Ioo_of_Ioc 0 m] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, (hs.2.le.trans hm_t₁).trans (ht12.trans ht₂)⟩
      have hτ₁ : 0 < t₁ - s := by linarith [hs.2, hm_t₁]
      have hτ12 : t₁ - s ≤ t₂ - s := sub_le_sub_right ht12 s
      have hprops := deriv_fderiv_heatCauchy_time_props
        (isHolderForcingOn_continuous_slice hα hf hsT) (fun y => hf.bound y s hsT) x
      have hIcc_sub : [[t₁ - s, t₂ - s]] ⊆ Ioi 0 :=
        Set.uIcc_of_le hτ12 ▸ fun τ hτ => lt_of_lt_of_le hτ₁ hτ.1
      rw [← intervalIntegral.integral_deriv_eq_sub
        (fun τ hτ => (hprops.2 τ (hIcc_sub hτ)).1) (hprops.1.mono hIcc_sub).intervalIntegrable]
      have hbd_const : ‖∫ τ in (t₁ - s)..(t₂ - s),
          deriv (fun r => fderiv ℝ (fun z => heatCauchy (fun y => f y s) z r) x) τ‖ ≤
          ∫ _ in (t₁ - s)..(t₂ - s), (n : ℝ) * B * (t₁ - s) ^ (p - 1) :=
        intervalIntegral.norm_integral_le_of_norm_le hτ12 (Eventually.of_forall fun τ hτ => by
          have hτ_pos := hτ₁.trans hτ.1
          have hrp : τ ^ (p - 1) ≤ (t₁ - s) ^ (p - 1) :=
            Real.rpow_le_rpow_of_nonpos hτ₁ hτ.1.le (by linarith : p - 1 ≤ 0)
          exact ((hprops.2 τ hτ_pos).2.trans (mul_le_mul_of_nonneg_left
            ((h3 s hsT τ hτ_pos).trans (mul_le_mul_of_nonneg_left hrp hB))
            (Nat.cast_nonneg n))).trans_eq (by ring)) intervalIntegrable_const
      refine hbd_const.trans_eq (by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        rw [show (t₂ - s) - (t₁ - s) = δ by simp only [δ]; ring]; ring)
    have heval : ∫ s in (0 : ℝ)..m, (n : ℝ) * B * δ * (t₁ - s) ^ (p - 1) =
        (n : ℝ) * B * δ * ((t₁ ^ p - δ ^ p) / p) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (p - 1)) t₁, sub_zero,
        integral_rpow (Or.inr ⟨by linarith, hne0⟩), show p - 1 + 1 = p by ring,
        show t₁ - m = δ by rw [hm_val]; ring]
    have hdrop : (t₁ ^ p - δ ^ p) / p ≤ -δ ^ p / p :=
      div_le_div_of_nonpos_of_le hp_neg.le (by linarith [Real.rpow_nonneg ht₁ p])
    have hcomp : -((n : ℝ) * B) / p ≤ -((n : ℝ) * B) / (p * (p + 1)) := by
      have hdiv : (-p) * (p + 1) ≤ (-p) := mul_le_of_le_one_right (by linarith) (by linarith)
      rw [show -((n : ℝ) * B) / p = ((n : ℝ) * B) / (-p) by field_simp [hp_neg.ne],
        show -((n : ℝ) * B) / (p * (p + 1)) = ((n : ℝ) * B) / ((-p) * (p + 1)) by
          field_simp [hp_neg.ne, hp1_pos.ne'] ]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos (neg_pos.mpr hp_neg) hp1_pos) hdiv
    calc ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖
        ≤ (n : ℝ) * B * δ * (-δ ^ p / p) := (hnorm.trans_eq heval).trans (by gcongr)
      _ = (-((n : ℝ) * B) / p) * δ ^ (p + 1) := by rw [Real.rpow_add hδ, Real.rpow_one]; ring
      _ ≤ (-((n : ℝ) * B) / (p * (p + 1))) * δ ^ (p + 1) := by gcongr
  change ‖(∫ s in (0 : ℝ)..t₂, g₂ s) - (∫ s in (0 : ℝ)..t₁, g₁ s)‖ ≤ _
  rw [hdecomp]
  have htri : ‖(∫ s in t₁..t₂, g₂ s) + (∫ s in m..t₁, (g₂ s - g₁ s)) +
      (∫ s in (0 : ℝ)..m, (g₂ s - g₁ s))‖ ≤
      ‖∫ s in t₁..t₂, g₂ s‖ + ‖∫ s in m..t₁, (g₂ s - g₁ s)‖ +
        ‖∫ s in (0 : ℝ)..m, (g₂ s - g₁ s)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact (htri.trans (add_le_add (add_le_add hpiece1 hpiece2) hpiece3)).trans_eq
    (by simp only [δ]; field_simp [hp_neg.ne, hp1_pos.ne']; ring)

private lemma holderOnWith_fderiv_heatDuhamel_time_of_rpow {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n))
    {p A B : ℝ} {r C : ℝ≥0} (hr : (r : ℝ) = p + 1) (hp_lt : -1 < p) (hp_neg : p < 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : ((3 * A - (n : ℝ) * B / p) / (p + 1)) ≤ (C : ℝ))
    (h1 : ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖fderiv ℝ (fun z => heatCauchy (fun y => f y s) z τ) x‖ ≤ A * τ ^ p)
    (h3 : ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖iteratedFDeriv ℝ 3 (fun z => heatCauchy (fun y => f y s) z τ) x‖ ≤ B * τ ^ (p - 1)) :
    HolderOnWith C r (fun t : ℝ => fderiv ℝ (fun z => heatDuhamel f z t) x) (Icc 0 T) := by
  refine holderOnWith_of_dist_le fun t₁ ht₁ t₂ ht₂ => ?_
  rw [hr, dist_eq_norm, Real.dist_eq]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact (norm_fderiv_heatDuhamel_time_sub_of_rpow hα hf x hp_lt hp_neg hA hB h1 h3
      ht₁.1 h12 ht₂.2).trans (mul_le_mul_of_nonneg_right hC
        (Real.rpow_nonneg (sub_nonneg.mpr h12) _))
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact (norm_fderiv_heatDuhamel_time_sub_of_rpow hα hf x hp_lt hp_neg hA hB h1 h3
      ht₂.1 h21 ht₁.2).trans (mul_le_mul_of_nonneg_right hC
        (Real.rpow_nonneg (sub_nonneg.mpr h21) _))

/-- **Duhamel item (d), `(1/2)`-time Hölder regularity of `Dw`:**
`t ↦ D_x w(x, t)` is `(1/2)`-Hölder on `[0, T]` with constant independent of `x` and `H`. -/
theorem holderOnWith_fderiv_heatDuhamel_time_half {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) :
    let A := heatKernelDerivMoment n 1 0 * M
    let B := heatKernelDerivMoment n 3 0 * M
    let C : ℝ≥0 := NNReal.mk ((3 * A - (n : ℝ) * B / (-(1 / 2 : ℝ))) / (1 / 2 : ℝ)) (by
      have hM0 := isHolderForcingOn_nonneg_M hf hT
      have := heatKernelDerivMoment_nonneg n 1 0
      have := heatKernelDerivMoment_nonneg n 3 0
      rw [show (3 * A - (n : ℝ) * B / (-(1 / 2 : ℝ))) / (1 / 2 : ℝ) =
        (3 * A + 2 * (n : ℝ) * B) * 2 by ring]
      positivity)
    HolderOnWith C (1 / 2 : ℝ≥0)
      (fun t : ℝ => fderiv ℝ (fun z => heatDuhamel f z t) x) (Icc 0 T) := by
  intro A B C; have hM0 := isHolderForcingOn_nonneg_M hf hT
  exact holderOnWith_fderiv_heatDuhamel_time_of_rpow hα hf x (p := -(1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (mul_nonneg (heatKernelDerivMoment_nonneg n 1 0) hM0)
    (mul_nonneg (heatKernelDerivMoment_nonneg n 3 0) hM0)
    (le_of_eq (by simp only [C, NNReal.coe_mk]; ring))
    (fun s hs τ hτ => by
      rw [show -(1 / 2 : ℝ) = -((1 : ℕ) : ℝ) / 2 by norm_num]
      simpa only [norm_iteratedFDeriv_one] using norm_iteratedFDeriv_heatCauchy_le (k := 1)
        (isHolderForcingOn_continuous_slice hα hf hs).aestronglyMeasurable
        (fun y => hf.bound y s hs) x hτ)
    (fun s hs τ hτ => by
      rw [show -(1 / 2 : ℝ) - 1 = -((3 : ℕ) : ℝ) / 2 by norm_num]
      exact norm_iteratedFDeriv_heatCauchy_le (k := 3)
        (isHolderForcingOn_continuous_slice hα hf hs).aestronglyMeasurable
        (fun y => hf.bound y s hs) x hτ)

/-- **Duhamel item (d), `((1 + α) / 2)`-time Hölder regularity of `Dw`:**
for `0 < α < 1`, `t ↦ D_x w(x, t)` is `((1 + α) / 2)`-Hölder on `[0, T]` with constant linear
in `H`. -/
theorem holderOnWith_fderiv_heatDuhamel_time {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) (x : EuclideanSpace ℝ (Fin n)) :
    let A := heatKernelDerivMoment n 1 (α : ℝ) * (H : ℝ)
    let B := heatKernelDerivMoment n 3 (α : ℝ) * (H : ℝ)
    let p : ℝ := ((α : ℝ) - 1) / 2
    let C : ℝ≥0 := NNReal.mk ((3 * A - (n : ℝ) * B / p) / (p + 1)) (by
      have := heatKernelDerivMoment_nonneg n 1 (α : ℝ)
      have := heatKernelDerivMoment_nonneg n 3 (α : ℝ)
      have : (0 : ℝ) < α := hα0
      have : (α : ℝ) < 1 := hα1
      have hp_neg : p < 0 := by simp [p]; linarith
      have hp1_pos : 0 < p + 1 := by simp [p]; linarith
      have hneg : 0 ≤ -((n : ℝ) * B) / p :=
        div_nonneg_of_nonpos (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ) * B)) hp_neg.le
      exact div_nonneg (by rw [sub_eq_add_neg, ← neg_div]; linarith [show 0 ≤ A by positivity])
        hp1_pos.le)
    HolderOnWith C ((1 + α) / 2)
      (fun t : ℝ => fderiv ℝ (fun z => heatDuhamel f z t) x) (Icc 0 T) := by
  intro A B p C; have _ := hT
  exact holderOnWith_fderiv_heatDuhamel_time_of_rpow hα0 hf x (p := p)
    (by simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat, p]; ring)
    (by simp [p]; linarith) (by simp [p]; linarith)
    (mul_nonneg (heatKernelDerivMoment_nonneg n 1 (α : ℝ)) H.coe_nonneg)
    (mul_nonneg (heatKernelDerivMoment_nonneg n 3 (α : ℝ)) H.coe_nonneg) le_rfl
    (fun s hs τ hτ => norm_fderiv_heatCauchy_le_holder
      (isHolderForcingOn_continuous_slice hα0 hf hs).aestronglyMeasurable
      (fun y => hf.bound y s hs) (hf.holder s hs) x hτ)
    (fun s hs τ hτ => by
      simpa [B, p, show ((α : ℝ) - 3) / 2 = ((α : ℝ) - 1) / 2 - 1 by ring] using
        norm_iteratedFDeriv_three_heatCauchy_le_holder
          (isHolderForcingOn_continuous_slice hα0 hf hs).aestronglyMeasurable
          (fun y => hf.bound y s hs) (hf.holder s hs) x hτ)

/-- **Duhamel item (d), parabolic Lipschitz regularity of `Dw`:**
`(x, t) ↦ D_x w(x, t)` satisfies `HolderOnWith _ 1` on `ℝⁿ × [0, T]`. -/
theorem holderOnWith_fderiv_heatDuhamel_parabolic_one {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) :
    let Cx := (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T ^ ((α : ℝ) / 2) * (H : ℝ)
    let Ct := (3 * (heatKernelDerivMoment n 1 0 * M) -
      (n : ℝ) * (heatKernelDerivMoment n 3 0 * M) / (-(1 / 2 : ℝ))) / (1 / 2 : ℝ)
    let C : ℝ≥0 := NNReal.mk (max Cx Ct) (by
      have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
      have : (0 : ℝ) < α := hα
      exact le_max_of_le_left (by positivity))
    HolderOnWith C 1 (fun p : ParabolicPoint n =>
      fderiv ℝ (fun z => heatDuhamel f z p.time) p.space) (parabolicSlab n T) := by
  intro Cx Ct C
  have hM0 := isHolderForcingOn_nonneg_M hf hT; have hC1 := heatKernelDerivMoment_nonneg n 1 0
  have hC2 := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have hC3 := heatKernelDerivMoment_nonneg n 3 0; have : (0 : ℝ) < α := hα
  have hCt_nn : 0 ≤ Ct := by
    rw [show Ct = (3 * (heatKernelDerivMoment n 1 0 * M) +
      2 * (n : ℝ) * (heatKernelDerivMoment n 3 0 * M)) * 2 by dsimp [Ct]; ring]
    positivity
  exact holderOnWith_parabolic_of_split_one (Cx := NNReal.mk Cx (by positivity))
    (Ct := NNReal.mk Ct hCt_nn) (le_max_left _ _) (le_max_right _ _)
    (fun p hp q _ => by
      dsimp only; simpa [NNReal.coe_one, Real.rpow_one, Cx] using
        (holderWith_fderiv_heatDuhamel_space_lip hα hf hp.1 hp.2).dist_le p.space q.space)
    (fun p hp q hq => by
      dsimp only; rw [Real.sqrt_eq_rpow]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_mk, Ct] using
        (holderOnWith_fderiv_heatDuhamel_time_half hα hT hf q.space).dist_le hp hq)

/-- **Duhamel item (d), parabolic `α`-Hölder regularity of `Dw`:**
`(x, t) ↦ D_x w(x, t)` satisfies `HolderOnWith _ α` on `ℝⁿ × [0, T]`. -/
theorem holderOnWith_fderiv_heatDuhamel_parabolic {n : ℕ} {T : ℝ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H) :
    let Cx := (2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * T ^ ((α : ℝ) / 2) * (H : ℝ)
    let Ct := (3 * (heatKernelDerivMoment n 1 0 * M) -
      (n : ℝ) * (heatKernelDerivMoment n 3 0 * M) / (-(1 / 2 : ℝ))) / (1 / 2 : ℝ)
    let CB := 4 * heatKernelDerivMoment n 1 0 * √T * M
    let C : ℝ≥0 := NNReal.mk (max Cx Ct + CB) (by
      have hM0 := isHolderForcingOn_nonneg_M hf hT
      have := heatKernelDerivMoment_nonneg n 1 0
      have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
      have : (0 : ℝ) < α := hα0
      have : 0 ≤ max Cx Ct := le_max_of_le_left (by positivity)
      positivity)
    HolderOnWith C α (fun p : ParabolicPoint n =>
      fderiv ℝ (fun z => heatDuhamel f z p.time) p.space) (parabolicSlab n T) := by
  intro Cx Ct CB C
  have := isHolderForcingOn_nonneg_M hf hT; have := heatKernelDerivMoment_nonneg n 1 0
  let CB' : ℝ≥0 := NNReal.mk CB (by positivity)
  have h := holderOnWith_of_one_bounded (holderOnWith_fderiv_heatDuhamel_parabolic_one hα0 hT hf)
    (CB := CB') (fun p hp q hq => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_fderiv_heatDuhamel_le_T hα0 hf p.space hp.1
        hp.2) (norm_fderiv_heatDuhamel_le_T hα0 hf q.space hq.1 hq.2)).trans_eq
        (by simp only [CB', CB, NNReal.coe_mk]; ring))) hα1
  convert h using 1
  exact NNReal.eq (by simp only [C, CB', Cx, Ct, CB, NNReal.coe_add, NNReal.coe_mk])

/-! ### Duhamel potential item (e): PDE solution when `f` is continuous in time -/

private lemma intervalIntegral_eq_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) : ∫ t in a..b, f t = ∫ t in Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc]

private theorem fubini_triangle_rpow {k : ℝ → ℝ → ℝ} {t C β : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hβ : -1 < β) (hmeas : Measurable (Function.uncurry k))
    (hbd : ∀ s σ : ℝ, 0 < s → s < σ → σ < t → |k s σ| ≤ C * (σ - s) ^ β) :
    ∫ s in (0 : ℝ)..t, ∫ σ in s..t, k s σ =
      ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < t}
  let F : ℝ × ℝ → ℝ := S.indicator (Function.uncurry k)
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))
  have hF_sm : StronglyMeasurable F := hmeas.stronglyMeasurable.indicator hS_meas
  have hdom_row : ∀ s ∈ Ioo 0 t, IntegrableOn (fun σ => C * (σ - s) ^ β) (Ioo s t) volume :=
    fun s hs => by
      have hi : IntervalIntegrable (fun σ => C * (σ - s) ^ β) volume s t := by
        simpa [zero_add, sub_add_cancel] using
          ((intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := t - s)).const_mul
            C).comp_sub_right s
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hi).mono_set
        Ioo_subset_Ioc_self
  have hrow_eq : ∀ s ∈ Ioo 0 t, (fun σ => F (s, σ)) = (Ioo s t).indicator (k s) := fun s hs => by
    ext σ; dsimp only [F]; by_cases h : σ ∈ Ioo s t
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (show (s, σ) ∈ S from ⟨hs.1, h.1, h.2⟩)]; rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem fun (hm : (s, σ) ∈ S) => h ⟨hm.2.1, hm.2.2⟩]
  have hrow_zero : ∀ s ∉ Ioo 0 t, ∀ σ, F (s, σ) = 0 := fun s hs σ =>
    Set.indicator_of_notMem (fun (h : (s, σ) ∈ S) => hs ⟨h.1, h.2.1.trans h.2.2⟩) _
  have hF_row : ∀ s ∈ Ioo 0 t, Integrable (fun σ => F (s, σ)) volume := fun s hs => by
    rw [hrow_eq s hs, integrable_indicator_iff measurableSet_Ioo]
    exact (hdom_row s hs).mono'
      ((hmeas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
        |>.aestronglyMeasurable.restrict)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun σ hσ => by
        simpa [Real.norm_eq_abs] using hbd s σ hs.1 hσ.1 hσ.2))
  have hF_int : Integrable F (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hF_sm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => if hs : s ∈ Ioo 0 t then hF_row s hs else by
      simp [hrow_zero s hs], ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (C := C * t ^ (β + 1) / (β + 1)) (s := Ioo 0 t)
          (hs := measure_Ioo_lt_top.ne))).mono'
        (hF_sm.norm.integral_prod_right' (ν := volume)).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)⟩
    by_cases hs : s ∈ Ioo 0 t
    · have heq : (fun σ => ‖F (s, σ)‖) = (Ioo s t).indicator (fun σ => |k s σ|) := by
        ext σ; rw [congr_fun (hrow_eq s hs) σ]
        by_cases h : σ ∈ Ioo s t <;> simp [h, Real.norm_eq_abs]
      have hIoc_bd : ∫ σ in s..t, C * (σ - s) ^ β = C * (t - s) ^ (β + 1) / (β + 1) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ β) s, sub_self,
          integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith), sub_zero]; ring
      have hmono := setIntegral_mono_on ((integrable_indicator_iff measurableSet_Ioo).mp
        (by simpa [← heq] using (hF_row s hs).norm)) (hdom_row s hs) measurableSet_Ioo
        fun σ hσ => hbd s σ hs.1 hσ.1 hσ.2
      have : (t - s) ^ (β + 1) ≤ t ^ (β + 1) :=
        Real.rpow_le_rpow (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq,
        Set.indicator_of_mem hs, integral_indicator measurableSet_Ioo]
      exact hmono.trans (by rw [← intervalIntegral_eq_Ioo hs.2.le, hIoc_bd]; gcongr; linarith)
    · simp [hrow_zero s hs, hs]
  have hLHS : ∫ s, ∫ σ, F (s, σ) = ∫ s in (0 : ℝ)..t, ∫ σ in s..t, k s σ := by
    rw [intervalIntegral_eq_Ioo ht.le, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => if hs : s ∈ Ioo 0 t then by
      rw [Set.indicator_of_mem hs]; dsimp only
      rw [hrow_eq s hs, integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo hs.2.le]
      else by simp [hrow_zero s hs, hs])
  have hRHS : ∫ σ, ∫ s, F (s, σ) = ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ := by
    rw [intervalIntegral_eq_Ioo ht.le, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun σ => if hσ : σ ∈ Ioo 0 t then ?_ else by
      have h0 : ∀ s, F (s, σ) = 0 := fun s =>
        Set.indicator_of_notMem (fun (h : (s, σ) ∈ S) => hσ ⟨h.1.trans h.2.1, h.2.2⟩) _
      simp [h0, hσ])
    have heq : (fun s => F (s, σ)) = (Ioo 0 σ).indicator (fun s => k s σ) := by
      ext s; dsimp only [F]; by_cases h : s ∈ Ioo 0 σ
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (show (s, σ) ∈ S from ⟨h.1, h.2, hσ.2⟩)]; rfl
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem fun (hm : (s, σ) ∈ S) => h ⟨hm.1, hm.2.1⟩]
    rw [Set.indicator_of_mem hσ]; dsimp only
    rw [heq, integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo hσ.1.le]
  rw [← hLHS, ← hRHS, MeasureTheory.integral_integral_swap (f := fun s σ => F (s, σ)) hF_int]

private lemma continuousOn_duhamel_laplacian {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0} (hf : IsHolderForcingOn T α f M H)
    (hft : ∀ y, ContinuousOn (fun s => f y s) (Icc 0 T)) (x : EuclideanSpace ℝ (Fin n))
    {k : ℝ → ℝ → ℝ}
    (hk_def : ∀ s σ, k s σ = ∫ y : EuclideanSpace ℝ (Fin n),
      (‖x - y‖ ^ 2 / (4 * (σ - s) ^ 2) - (n : ℝ) / (2 * (σ - s))) *
        heatKernel n (x - y) (σ - s) * f y s)
    (hk_meas : Measurable (Function.uncurry k))
    (hk_bd : ∀ s σ : ℝ, 0 < s → s < σ → σ ≤ T →
      |k s σ| ≤ (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
        (σ - s) ^ ((α : ℝ) / 2 - 1))
    {lap : ℝ → ℝ} (hinner : ∀ σ ∈ Ioo 0 T, ∫ s in (0 : ℝ)..σ, k s σ = lap σ) :
    ContinuousOn lap (Ioo 0 T) := by
  have : (0 : ℝ) < α := hα; intro t₀ ht₀; refine ContinuousAt.continuousWithinAt ?_
  let a : ℝ := t₀ / 2; let b : ℝ := (t₀ + T) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [ht₀.1]
  have hab : a < b := by dsimp [a, b]; linarith [ht₀.1, ht₀.2]
  have hbT : b < T := by dsimp [b]; linarith [ht₀.2]
  have hIcc_nhds : Icc a b ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp [a]; linarith [ht₀.1]) (by dsimp [b]; linarith [ht₀.2])
  let F : ℝ → ℝ → ℝ := fun σ u => σ * k (σ * u) σ
  let bound : ℝ → ℝ := fun u => (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
    b ^ ((α : ℝ) / 2) * (1 - u) ^ ((α : ℝ) / 2 - 1)
  have hbd_int : Integrable bound (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_const_mul_sub_rpow_ab (a := 0) (b := 1) (t := 1)
        (C := (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * b ^ ((α : ℝ) / 2))
        (by linarith))
  have hF_bd : ∀ σ ∈ Icc a b, ∀ᵐ u ∂(volume.restrict (Ioc 0 1)), ‖F σ u‖ ≤ bound u := fun σ hσ => by
    filter_upwards [ae_mem_Ioo_of_Ioc 0 1] with u hu
    have hσ0 : 0 < σ := ha0.trans_le hσ.1
    have hbd := hk_bd (σ * u) σ (mul_pos hσ0 hu.1) (mul_lt_of_lt_one_right hσ0 hu.2)
      (hσ.2.trans hbT.le)
    have hσp : σ * σ ^ ((α : ℝ) / 2 - 1) = σ ^ ((α : ℝ) / 2) := by
      rw [show σ * σ ^ ((α : ℝ) / 2 - 1) = σ ^ (1 : ℝ) * σ ^ ((α : ℝ) / 2 - 1) by
        rw [Real.rpow_one], ← Real.rpow_add hσ0 1 ((α : ℝ) / 2 - 1)]; congr 1; ring
    have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
    rw [show σ - σ * u = σ * (1 - u) by ring] at hbd
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hσ0]
    refine (mul_le_mul_of_nonneg_left hbd hσ0.le).trans ?_
    rw [Real.mul_rpow hσ0.le (by linarith [hu.2]), show σ * ((n : ℝ) * heatKernelDerivMoment n 2
      (α : ℝ) * (H : ℝ) * (σ ^ ((α : ℝ) / 2 - 1) * (1 - u) ^ ((α : ℝ) / 2 - 1))) =
      (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
        (σ * σ ^ ((α : ℝ) / 2 - 1)) * (1 - u) ^ ((α : ℝ) / 2 - 1) by ring, hσp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ0.le hσ.2
      (by positivity)) (by positivity)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  have hF_cont : ∀ᵐ u ∂(volume.restrict (Ioc 0 1)), ContinuousOn (fun σ => F σ u) (Icc a b) := by
    filter_upwards [ae_mem_Ioo_of_Ioc 0 1] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2; let θ₁ := a * (1 - u); let θ₂ := b * (1 - u)
    have hθ₁ : 0 < θ₁ := mul_pos ha0 h1u; have hθ₂ : 0 < θ₂ := mul_pos (ha0.trans hab) h1u
    let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun σ y =>
      (‖x - y‖ ^ 2 / (4 * (σ * (1 - u)) ^ 2) - (n : ℝ) / (2 * (σ * (1 - u)))) *
        heatKernel n (x - y) (σ * (1 - u)) * f y (σ * u)
    have hσu : ∀ {σ}, σ ∈ Icc a b → σ * u ∈ Icc 0 T := fun {σ} hσ =>
      ⟨(mul_pos (ha0.trans_le hσ.1) hu.1).le,
        (mul_lt_of_lt_one_right (ha0.trans_le hσ.1) hu.2).le.trans (hσ.2.trans hbT.le)⟩
    have hM0 := isHolderForcingOn_nonneg_M hf (ha0.le.trans (hab.le.trans hbT.le))
    let Cba : ℝ := (b / a) ^ ((n : ℝ) / 2)
    let bd : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      M * (Cba * ((‖x - y‖ ^ 2 / (4 * θ₁ ^ 2) + (n : ℝ) / (2 * θ₁)) * heatKernel n (x - y) θ₂))
    have hbd_y : Integrable bd volume := by
      have hnorm2 : Integrable (fun y => ‖x - y‖ ^ 2 * heatKernel n (x - y) θ₂) volume :=
        ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := 0) (α := 2)
          (by norm_num) hθ₂).comp_sub_left x).congr (Eventually.of_forall fun y => by
            simp [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (heatKernel_nonneg _ hθ₂),
              mul_comm])
      exact ((((hnorm2.const_mul (1 / (4 * θ₁ ^ 2))).add ((integrable_heatKernel_sub
        hθ₂ x).const_mul ((n : ℝ) / (2 * θ₁)))).const_mul Cba).const_mul M).congr
        (Eventually.of_forall fun y => by simp only [bd, Pi.add_apply, div_eq_mul_inv]; ring)
    have hG_int : ContinuousOn (fun σ => ∫ y, G σ y) (Icc a b) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := bd) (fun σ hσ =>
        (((((continuous_const.sub continuous_id).norm.pow 2 |>.div_const _).sub
          continuous_const).mul
          (continuous_heatKernel.comp (continuous_const.sub continuous_id))).mul
          (isHolderForcingOn_continuous_slice hα hf (hσu hσ))).aestronglyMeasurable)
        (fun σ hσ => Eventually.of_forall fun y => ?_) hbd_y (Eventually.of_forall fun y => ?_)
      · have hle1 : θ₁ ≤ σ * (1 - u) := mul_le_mul_of_nonneg_right hσ.1 h1u.le
        have hpos_σ : 0 < σ * (1 - u) := hθ₁.trans_le hle1
        have hk_le := heatKernel_le_of_Icc hθ₁ hle1 (mul_le_mul_of_nonneg_right hσ.2 h1u.le) (x - y)
        rw [show θ₂ / θ₁ = b / a by simp only [θ₁, θ₂]; field_simp [h1u.ne', ha0.ne'] ] at hk_le
        have hcoeff : |‖x - y‖ ^ 2 / (4 * (σ * (1 - u)) ^ 2) - (n : ℝ) / (2 * (σ * (1 - u)))| ≤
            ‖x - y‖ ^ 2 / (4 * θ₁ ^ 2) + (n : ℝ) / (2 * θ₁) := (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
          (by rw [abs_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by gcongr)))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ hpos_σ)]
        have hbd_nn : 0 ≤ (‖x - y‖ ^ 2 / (4 * θ₁ ^ 2) + (n : ℝ) / (2 * θ₁)) *
            ((b / a) ^ ((n : ℝ) / 2) * heatKernel n (x - y) (b * (1 - u))) :=
          mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg (div_nonneg (ha0.trans hab).le ha0.le) _)
              (heatKernel_nonneg _ hθ₂))
        exact (mul_le_mul (mul_le_mul hcoeff hk_le (heatKernel_nonneg _ hpos_σ) (by positivity))
          (hf.bound y (σ * u) (hσu hσ)) (abs_nonneg _) hbd_nn).trans_eq
          (by simp only [bd]; ring)
      · have hpos : ∀ σ ∈ Icc a b, 0 < σ * (1 - u) := fun σ hσ => mul_pos (ha0.trans_le hσ.1) h1u
        have hm1 : ContinuousOn (fun σ => σ * (1 - u)) (Icc a b) := by fun_prop
        have hm2 : ContinuousOn (fun σ => σ * u) (Icc a b) := by fun_prop
        exact ((((continuousOn_const.div (hm1.pow 2 |>.const_mul 4) fun σ hσ =>
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (hpos σ hσ).ne')).sub
          (continuousOn_const.div (hm1.const_mul 2) fun σ hσ =>
            mul_ne_zero (by norm_num) (hpos σ hσ).ne')).mul
          (heatKernel_contDiffOn.continuousOn.comp (continuousOn_const.prodMk hm1)
            fun σ hσ => hpos σ hσ)).mul ((hft y).comp hm2 fun _ hσ => hσu hσ))
    refine (continuous_id.continuousOn.mul hG_int).congr fun σ _ => ?_
    dsimp only [F, G, Pi.mul_apply, id_eq]; rw [hk_def, show σ - σ * u = σ * (1 - u) by ring]
  have hcont_Icc : ContinuousOn (fun σ => ∫ u in (0 : ℝ)..1, F σ u) (Icc a b) := by
    rw [show (fun σ => ∫ u in (0 : ℝ)..1, F σ u) = fun σ => ∫ u, F σ u ∂(volume.restrict
      (Ioc 0 1)) from funext fun σ => intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.continuousOn_of_dominated (fun σ _ => ((hk_meas.comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).const_mul
        σ).stronglyMeasurable.aestronglyMeasurable.restrict) hF_bd hbd_int hF_cont
  refine (hcont_Icc.continuousAt hIcc_nhds).congr ?_
  filter_upwards [hIcc_nhds] with σ hσ
  rw [← hinner σ ⟨lt_of_lt_of_le ha0 hσ.1, lt_of_le_of_lt hσ.2 hbT⟩,
    intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (f := fun s => k s σ) σ, mul_zero, mul_one]

/-- **Duhamel item (e), time regularity and PDE:** where `t ↦ f(y, t)` is continuous on `[0, T]`
for each `y`, `t ↦ heatDuhamel f x t` is `C¹` on `(0, T)` (`ContDiffOn ℝ 1`) and satisfies
`∂_t w - Δ w = f` at every `(x, t) ∈ ℝⁿ × (0, T)`. -/
theorem heatDuhamel_pde_holder {n : ℕ} {T : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} {H : ℝ≥0}
    (hf : IsHolderForcingOn T α f M H)
    (hft : ∀ y : EuclideanSpace ℝ (Fin n), ContinuousOn (fun s => f y s) (Icc 0 T))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 1 (fun t => heatDuhamel f x t) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T,
      deriv (fun s => heatDuhamel f x s) t -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f x t := by
  have : (0 : ℝ) < α := hα
  let lap : ℝ → ℝ := fun σ => ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z =>
    heatDuhamel f z σ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  let k : ℝ → ℝ → ℝ := fun s σ => ∫ y : EuclideanSpace ℝ (Fin n),
    (‖x - y‖ ^ 2 / (4 * (σ - s) ^ 2) - (n : ℝ) / (2 * (σ - s))) *
      heatKernel n (x - y) (σ - s) * f y s
  have hk_meas : Measurable (Function.uncurry k) :=
    have hk1 : Measurable (fun q : EuclideanSpace ℝ (Fin n) × (ℝ × ℝ) =>
        heatKernel n (x - q.1) (q.2.2 - q.2.1)) := by unfold heatKernel; fun_prop
    (((by fun_prop : Measurable (fun q : EuclideanSpace ℝ (Fin n) × (ℝ × ℝ) =>
      ‖x - q.1‖ ^ 2 / (4 * (q.2.2 - q.2.1) ^ 2) - (n : ℝ) / (2 * (q.2.2 - q.2.1)))).mul
      hk1).mul (hf.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
      |>.stronglyMeasurable.integral_prod_left'.measurable
  have hk_eq : ∀ s σ : ℝ, s ∈ Icc 0 T → s < σ →
      k s σ = ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (σ - s)))
        x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun s σ hs hlt =>
    (laplacian_heatCauchy_eq_integral (isHolderForcingOn_continuous_slice hα hf hs)
      (fun y => hf.bound y s hs) x (sub_pos.mpr hlt)).symm
  have hk_bd : ∀ s σ : ℝ, 0 < s → s < σ → σ ≤ T → |k s σ| ≤ (n : ℝ) *
      heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * (σ - s) ^ ((α : ℝ) / 2 - 1) :=
    fun s σ hs0 hlt hσT => by
      have hsT : s ∈ Icc 0 T := ⟨hs0.le, hlt.le.trans hσT⟩
      have hcs := isHolderForcingOn_continuous_slice hα hf hsT; have hτ := sub_pos.mpr hlt
      rw [hk_eq s σ hsT hlt, ← Real.norm_eq_abs, ← sub_eq_zero.mp (heatCauchy_heat_eq hcs
        (memLp_top_of_bounded hcs (fun y => hf.bound y s hsT)) x hτ)]
      exact (norm_deriv_heatCauchy_le_mul_fderiv_fderiv hcs (fun y => hf.bound y s hsT) x hτ).trans
        ((mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_heatCauchy_le_holder
          hcs.aestronglyMeasurable (fun y => hf.bound y s hsT) (hf.holder s hsT) x hτ)
          (Nat.cast_nonneg n)).trans_eq (by ring))
  have hinner : ∀ σ ∈ Ioo 0 T, ∫ s in (0 : ℝ)..σ, k s σ = lap σ := fun σ hσ => by
    have hint_2 := intervalIntegrable_fderiv_fderiv_heatCauchy_slice hα hf x hσ.1.le hσ.2.le
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    let B : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun s => fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z (σ - s))) x
    have hu : ∀ i, IntervalIntegrable (fun s => B s (e i)) volume 0 σ := fun i =>
      let L := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (e i)
      ⟨L.integrable_comp hint_2.1, L.integrable_comp hint_2.2⟩
    have hterm : ∀ i, (∫ s in (0 : ℝ)..σ, B s) (e i) (e i) = ∫ s in (0 : ℝ)..σ, B s (e i) (e i) :=
      fun i => by rw [ContinuousLinearMap.intervalIntegral_apply hint_2,
        ContinuousLinearMap.intervalIntegral_apply (hu i)]
    have hint_i : ∀ i ∈ Finset.univ, IntervalIntegrable (fun s => B s (e i) (e i)) volume 0 σ :=
      fun i _ => ⟨(ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp (hu i).1,
        (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp (hu i).2⟩
    dsimp only [lap]
    rw [show fderiv ℝ (fderiv ℝ (fun z => heatDuhamel f z σ)) x =
      fderiv ℝ (fun z => fderiv ℝ (fun w => heatDuhamel f w σ) z) x from rfl,
      (hasFDerivAt_fderiv_heatDuhamel_holder hα hf x hσ.1.le hσ.2.le).fderiv]
    change _ = ∑ i : Fin n, (∫ s in (0 : ℝ)..σ, B s) (e i) (e i)
    simp_rw [hterm]; rw [← intervalIntegral.integral_finsetSum hint_i,
      intervalIntegral_eq_Ioo hσ.1.le, intervalIntegral_eq_Ioo hσ.1.le]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      hk_eq s σ ⟨hs.1.le, hs.2.le.trans hσ.2.le⟩ hs.2
  have hlap_int : ∀ t ∈ Ioo 0 T, IntervalIntegrable lap volume 0 t := fun t ht => by
    have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
    let C_lap : ℝ := (n : ℝ) * ((2 / (α : ℝ)) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ))
    let Tset : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
    have hTset : MeasurableSet Tset := (measurableSet_lt (measurable_const (a := (0 : ℝ)))
      measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
    have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by linarith : (-1 : ℝ) < (α : ℝ) / 2)).const_mul C_lap
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le] at hdom ⊢
    refine hdom.mono' (((hk_meas.stronglyMeasurable.indicator hTset).integral_prod_left'
      (μ := volume)).aestronglyMeasurable.restrict.congr ?_) ?_
    · filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with σ hσ
      have heq : (fun s => Tset.indicator (Function.uncurry k) (s, σ)) =
          (Ioo 0 σ).indicator (fun s => k s σ) := by
        ext s; dsimp only [Tset]; by_cases h : s ∈ Ioo 0 σ
        · rw [Set.indicator_of_mem h,
            Set.indicator_of_mem (show (s, σ) ∈ Tset from ⟨h.1, h.2⟩)]; rfl
        · rw [Set.indicator_of_notMem h,
            Set.indicator_of_notMem fun (hm : (s, σ) ∈ Tset) => h ⟨hm.1, hm.2⟩]
      rw [heq, integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo hσ.1.le]
      exact hinner σ ⟨hσ.1, hσ.2.trans ht.2⟩
    · filter_upwards [ae_mem_Ioo_of_Ioc 0 t] with σ hσ
      exact (norm_sum_single_le _).trans ((mul_le_mul_of_nonneg_left
        (norm_fderiv_fderiv_heatDuhamel_le hα hf x hσ.1.le (hσ.2.le.trans ht.2.le))
        (Nat.cast_nonneg n)).trans_eq (by simp only [C_lap]; ring))
  have hw_eq : ∀ t ∈ Ioo 0 T, heatDuhamel f x t = ∫ σ in (0 : ℝ)..t, (f x σ + lap σ) :=
    fun t ht => by
      have hf_int : IntervalIntegrable (fun s => f x s) volume 0 t :=
        ((hft x).mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hlhs : heatDuhamel f x t - ∫ s in (0 : ℝ)..t, f x s =
          ∫ s in (0 : ℝ)..t, ∫ σ in s..t, k s σ := by
        rw [show heatDuhamel f x t = ∫ s in (0 : ℝ)..t, heatCauchy (fun y => f y s) x (t - s)
          from rfl, ← intervalIntegral.integral_sub (intervalIntegrable_heatCauchy_slice hα hf x
          ht.1.le ht.2.le) hf_int, intervalIntegral_eq_Ioo ht.1.le, intervalIntegral_eq_Ioo ht.1.le]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
        have hch := (intervalIntegral.integral_comp_sub_right (fun r => ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun z => heatCauchy (fun y => f y s) z r)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) s (a := s) (b := t)).symm
        rw [sub_self] at hch
        rw [heatCauchy_sub_eq_integral_holder (hf.bound · s hsT) hα (hf.holder s hsT)
          x (sub_pos.mpr hs.2), hch, intervalIntegral_eq_Ioo hs.2.le,
          intervalIntegral_eq_Ioo hs.2.le]
        exact (setIntegral_congr_fun measurableSet_Ioo fun σ hσ => hk_eq s σ hsT hσ.1).symm
      have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
      have hfub := fubini_triangle_rpow ht.1 (by positivity) (by linarith) hk_meas
        (fun s σ hs0 hlt hσt => hk_bd s σ hs0 hlt (hσt.le.trans ht.2.le))
      have hinner_t : ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ = ∫ σ in (0 : ℝ)..t, lap σ := by
        rw [intervalIntegral_eq_Ioo ht.1.le, intervalIntegral_eq_Ioo ht.1.le]
        exact setIntegral_congr_fun measurableSet_Ioo fun σ hσ => hinner σ ⟨hσ.1, hσ.2.trans ht.2⟩
      rw [sub_eq_iff_eq_add.mp (hlhs.trans (hfub.trans hinner_t)), add_comm,
        ← intervalIntegral.integral_add hf_int (hlap_int t ht)]
  let g : ℝ → ℝ := fun σ => f x σ + lap σ
  have hg_cont : ContinuousOn g (Ioo 0 T) := ((hft x).mono (Ioo_subset_Icc_self : Ioo 0 T ⊆
    Icc 0 T)).add (continuousOn_duhamel_laplacian hα hf hft x (fun _ _ => rfl) hk_meas hk_bd hinner)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => heatDuhamel f x r) (g t) t := fun t ht =>
    (intervalIntegral.integral_hasDerivAt_right (((hft x).mono
      (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le |>.add (hlap_int t ht))
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr; exact hw_eq r hr)
  refine ⟨(contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨fun t ht =>
    (hderiv t ht).differentiableAt.differentiableWithinAt, hg_cont.congr fun t ht => by
      rw [derivWithin_of_isOpen isOpen_Ioo ht, (hderiv t ht).deriv]⟩,
    fun t ht => by rw [(hderiv t ht).deriv]; simp [g, lap]⟩

/-! ### Cauchy potential: `D² (Φ(t) ⋆ g)` bounds and parabolic `α`-Hölder regularity -/

private lemma heatSemigroupExt_one_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun z => heatSemigroupExt 1 g (z, 0)) = g := by ext z; simp [heatSemigroupExt]

private lemma heatSemigroupExt_one_pos {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (fun z => heatSemigroupExt 1 g (z, t)) = fun z => heatCauchy g z t :=
  by ext z; simp [heatSemigroupExt_of_pos, ht]

/-- For `g ∈ C²(ℝⁿ)` with bounded `g, Dg, D²g` and `t > 0`,
`D²_x (heatCauchy g · t) x = ∫ w, Φ(w, t) • D² g (x - w)`. -/
theorem fderiv_fderiv_heatCauchy_eq_conv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z t)) x =
      ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w t • fderiv ℝ (fderiv ℝ g) (x - w) := by
  have h1 : fderiv ℝ (fun z => heatCauchy g z t) =
      fun z => ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w t • fderiv ℝ g (z - w) :=
    funext fun z => by
      rw [show (fun y => heatCauchy g y t) = fun y => ∫ w, heatKernel n w t • g (y - w) from
        funext fun y => heatCauchy_eq_integral_sub g y t]
      exact (hasFDerivAt_heatConv (hg.of_le (by norm_num)) hM₀ hM₁ z ht).1.fderiv
  rw [h1]
  exact (hasFDerivAt_heatConv (hg.fderiv_right (m := 1) (by norm_num)) hM₁ hM₂ x ht).1.fderiv

/-- Uniform Hessian bound for the Cauchy potential `heatSemigroupExt 1 g` on `ℝⁿ × [0, ∞)`:
`‖D²_x (heatSemigroupExt 1 g (·, t)) x‖ ≤ M₂`. -/
theorem norm_fderiv_fderiv_heatSemigroupExt_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x‖ ≤ M₂ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [heatSemigroupExt_one_zero]; exact hM₂ x
  rw [heatSemigroupExt_one_pos g ht_pos, fderiv_fderiv_heatCauchy_eq_conv hg hM₀ hM₁ hM₂ x ht_pos]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) ((integrable_heatKernel ht_pos).const_mul M₂)
    (Eventually.of_forall fun w => by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg w ht_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₂ _) (heatKernel_nonneg w ht_pos))).trans_eq
    (by rw [integral_const_mul, integral_heatKernel ht_pos, mul_one]))

/-- Spatial `α`-Hölder regularity of `D²_x (heatSemigroupExt 1 g (·, t))` for all `t ≥ 0`. -/
theorem holderWith_fderiv_fderiv_heatSemigroupExt_space {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g))) {t : ℝ} (ht : 0 ≤ t) :
    HolderWith H₂ α (fun x : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [heatSemigroupExt_one_zero] using hH₂
  have hg'1 := hg.fderiv_right (m := 1) (by norm_num)
  refine holderWith_of_dist_le fun x₁ x₂ => ?_
  rw [dist_eq_norm, heatSemigroupExt_one_pos g ht_pos,
    fderiv_fderiv_heatCauchy_eq_conv hg hM₀ hM₁ hM₂ x₁ ht_pos,
    fderiv_fderiv_heatCauchy_eq_conv hg hM₀ hM₁ hM₂ x₂ ht_pos,
    ← integral_sub (hasFDerivAt_heatConv hg'1 hM₁ hM₂ x₁ ht_pos).2.1
      (hasFDerivAt_heatConv hg'1 hM₁ hM₂ x₂ ht_pos).2.1]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_heatKernel ht_pos).const_mul ((H₂ : ℝ) * dist x₁ x₂ ^ (α : ℝ)))
    (Eventually.of_forall fun w => by
      dsimp only
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (heatKernel_nonneg w ht_pos), mul_comm]
      have hd := hH₂.dist_le (x₁ - w) (x₂ - w)
      rw [show dist (x₁ - w) (x₂ - w) = dist x₁ x₂ by
        simp only [dist_eq_norm, sub_sub_sub_cancel_right], dist_eq_norm] at hd
      exact mul_le_mul_of_nonneg_right hd (heatKernel_nonneg w ht_pos))).trans_eq
    (by rw [integral_const_mul, integral_heatKernel ht_pos, mul_one]))

/-- Temporal `(α / 2)`-Hölder regularity of `t ↦ D²_x (heatSemigroupExt 1 g (·, t)) x`
on `[0, ∞)` for `g ∈ C^{2, α}(ℝⁿ)` (`0 < α ≤ 2`). -/
theorem holderOnWith_fderiv_fderiv_heatSemigroupExt_time {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2) (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g)))
    (x : EuclideanSpace ℝ (Fin n)) :
    let Ct : ℝ≥0 := NNReal.mk
      ((2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H₂ : ℝ)) (by
        have : (0 : ℝ) < α := hα0
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        positivity)
    HolderOnWith Ct (α / 2)
      (fun t : ℝ => fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t))) x) (Ici 0) := by
  intro Ct; have : (0 : ℝ) < α := hα0
  have hα2_le : (α : ℝ) / 2 ≤ 1 := by linarith [show (α : ℝ) ≤ 2 from hα2]
  have hg'1 := hg.fderiv_right (m := 1) (by norm_num)
  have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  have hord : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      ‖fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t₂))) x -
        fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, t₁))) x‖ ≤
      (Ct : ℝ) * (t₂ - t₁) ^ ((α : ℝ) / 2) := fun {t₁ t₂} ht₁ ht12 => by
    rcases eq_or_lt_of_le ht12 with rfl | ht12_lt
    · simp [Real.zero_rpow (by positivity : (α : ℝ) / 2 ≠ 0)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, sub_apply, Real.norm_eq_abs]
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ (fderiv ℝ g) y v w
    have hφM : ∀ y, ‖φ y‖ ≤ M₂ * ‖v‖ * ‖w‖ := fun y =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM₂ y)
          (norm_nonneg v))) (norm_nonneg w))
    have hφH : HolderWith (H₂ * ‖v‖₊ * ‖w‖₊) α φ := holderWith_of_dist_le fun y₁ y₂ => by
      rw [Real.dist_eq, show φ y₁ - φ y₂ = ((fderiv ℝ (fderiv ℝ g) y₁ -
        fderiv ℝ (fderiv ℝ g) y₂) v) w by simp only [φ, sub_apply], ← Real.norm_eq_abs]
      have hd := hH₂.dist_le y₁ y₂; rw [dist_eq_norm] at hd
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w))).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd (norm_nonneg v)) (norm_nonneg w)).trans_eq
          (by simp only [NNReal.coe_mul, coe_nnnorm]; ring))
    have hcomp_eq : ∀ {τ : ℝ}, 0 < τ → fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, τ)))
        x v w = heatCauchy φ x τ := fun {τ} hτ => by
      have hint := (hasFDerivAt_heatConv hg'1 hM₁ hM₂ x hτ).2.1
      have hint_v : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          (heatKernel n y τ • fderiv ℝ (fderiv ℝ g) (x - y)) v) volume :=
        (ContinuousLinearMap.apply ℝ _ v).integrable_comp hint
      rw [heatSemigroupExt_one_pos g hτ, fderiv_fderiv_heatCauchy_eq_conv hg hM₀ hM₁ hM₂ x hτ,
        ContinuousLinearMap.integral_apply hint v, ContinuousLinearMap.integral_apply hint_v w,
        heatCauchy_eq_integral_sub]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [φ, smul_eq_mul])
    rcases ht₁.eq_or_lt with rfl | ht₁_pos
    · rw [hcomp_eq ht12_lt, heatSemigroupExt_one_zero, sub_zero]
      exact (abs_heatCauchy_sub_le_holder hφM hα0 hφH x ht12_lt).trans_eq
        (by simp only [Ct, NNReal.coe_mk, NNReal.coe_mul, coe_nnnorm]; ring)
    · rw [hcomp_eq (ht₁_pos.trans ht12_lt), hcomp_eq ht₁_pos]
      exact (abs_heatCauchy_time_sub_le_holder hφM hα0 hφH x ht₁_pos ht12).trans
        ((mul_le_mul_of_nonneg_left (rpow_sub_rpow_le ht₁_pos.le ht12 (by positivity) hα2_le)
          (by positivity)).trans_eq
          (by simp only [Ct, NNReal.coe_mk, NNReal.coe_mul, coe_nnnorm]; ring))
  refine holderOnWith_of_dist_le fun t₁ ht₁ t₂ ht₂ => ?_
  rw [dist_eq_norm, Real.dist_eq, show (((α / 2 : ℝ≥0) : ℝ)) = (α : ℝ) / 2 by norm_num]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hord ht₁ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact hord ht₂ h21

/-- **Cauchy potential:** for `g ∈ C^{2, α}(ℝⁿ)` (`0 < α ≤ 2`),
`(x, t) ↦ D²_x (heatSemigroupExt 1 g (·, t)) x` is parabolically `α`-Hölder on `ℝⁿ × [0, ∞)`. -/
theorem holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolic {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2) (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g))) :
    let C : ℝ≥0 := NNReal.mk ((H₂ : ℝ) +
      (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H₂ : ℝ)) (by
        have : (0 : ℝ) < α := hα0
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        positivity)
    HolderOnWith C α (fun p : ParabolicPoint n =>
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, p.time))) p.space)
      {p : ParabolicPoint n | 0 ≤ p.time} := by
  intro C; have : (0 : ℝ) < α := hα0; have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
  refine holderOnWith_of_dist_le fun p hp q hq => ?_
  have hsp_dist : dist p.space q.space ≤ dist p q := by
    rw [parabolicPoint_dist_eq]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hsp := ((holderWith_fderiv_fderiv_heatSemigroupExt_space hg hM₀ hM₁ hM₂ hH₂ hp).dist_le
    p.space q.space).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hsp_dist α.coe_nonneg) H₂.coe_nonneg)
  have h1 := (holderOnWith_fderiv_fderiv_heatSemigroupExt_time hg hM₀ hM₁ hM₂ hα0 hα2 hH₂
    q.space).dist_le hp hq
  have hrw : dist p.time q.time ^ (((α / 2 : ℝ≥0) : ℝ)) =
      (Real.sqrt (dist p.time q.time)) ^ (α : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul dist_nonneg, NNReal.coe_div, NNReal.coe_ofNat]
    congr 1; ring
  rw [hrw] at h1
  have htm_dist : Real.sqrt (dist p.time q.time) ≤ dist p q := by
    rw [parabolicPoint_dist_eq]; exact le_add_of_nonneg_left dist_nonneg
  have htm := h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) htm_dist α.coe_nonneg) (NNReal.coe_nonneg _))
  exact (dist_triangle _ _ _).trans ((add_le_add hsp htm).trans_eq
    (by simp only [C, NNReal.coe_mk]; ring))

/-- **Cauchy potential on `[0, T]`:** restriction of
`holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolic` to `parabolicSlab n T`. -/
theorem holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolicSlab {n : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {H₂ α : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2) (hH₂ : HolderWith H₂ α (fderiv ℝ (fderiv ℝ g))) :
    let C : ℝ≥0 := NNReal.mk ((H₂ : ℝ) +
      (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H₂ : ℝ)) (by
        have : (0 : ℝ) < α := hα0
        have := heatKernelDerivMoment_nonneg n 2 (α : ℝ)
        positivity)
    HolderOnWith C α (fun p : ParabolicPoint n =>
      fderiv ℝ (fderiv ℝ (fun z => heatSemigroupExt 1 g (z, p.time))) p.space)
      (parabolicSlab n T) :=
  (holderOnWith_fderiv_fderiv_heatSemigroupExt_parabolic hg hM₀ hM₁ hM₂ hα0 hα2 hH₂).mono
    fun _ hp => hp.1

end PDEBase.Parabolic
