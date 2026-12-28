/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.ConvexPosApprox
import PDEBase.Parabolic.LocalSubsolutionEstimates.ParamIntegral

/-!
# Mollified piecewise `C¹` subsolutions

If `f` is a piecewise-`C²,¹` subsolution of `∂ₜ f - d Δ f ≤ C_sub` with a possible jump of the time
derivative, then time-mollifying `convexPosApprox ε ∘ f` gives a function that is `C²` in space,
`C¹` in time and still satisfies `∂ₜ v - d Δ v ≤ C_sub` on the shrunken time interval.

## Main declarations

* `PiecewiseParabolicSubsol`: the hypothesis on `f`.
* `mollified_convex_subsol_props`: continuity, regularity and subsolution property of the
  mollification.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Parabolic subsolution `∂_τ f - d Δ f ≤ C_sub` on `closedBall x₀ R × [τ_lo, τ₀]` that is
jointly continuous, spatially `C²` with continuous spatial gradient and Hessian, and piecewise `C¹`
in `τ` with a single possible corner at `τ = 0`. -/
structure PiecewiseParabolicSubsol (n : ℕ) (d C_sub : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (R τ_lo τ₀ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) where
  /-- Left-side time derivative function for `τ ∈ [τ_lo, min 0 τ₀]`. -/
  ftL : EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  /-- Right-side time derivative function for `τ ∈ [max 0 τ_lo, τ₀]`. -/
  ftR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  hcont : ContinuousOn (Function.uncurry f) (closedBall x₀ R ×ˢ Icc τ_lo τ₀)
  hcd2 : ∀ τ ∈ Icc τ_lo τ₀, ContDiff ℝ 2 (fun x ↦ f x τ)
  hcont_fderiv : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1)
    (closedBall x₀ R ×ˢ Icc τ_lo τ₀)
  hcont_hess : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f y p.2)) p.1)
    (closedBall x₀ R ×ˢ Icc τ_lo τ₀)
  hcont_ftL : ContinuousOn (Function.uncurry ftL) (closedBall x₀ R ×ˢ Icc τ_lo (min 0 τ₀))
  hcont_ftR : ContinuousOn (Function.uncurry ftR) (closedBall x₀ R ×ˢ Icc (max 0 τ_lo) τ₀)
  hderivL : ∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀), HasDerivAt (f x) (ftL x τ) τ
  hderivR : ∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀, HasDerivAt (f x) (ftR x τ) τ
  hsubL : ∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo τ_lo (min 0 τ₀),
    0 < f x τ → ftL x τ - d * Laplacian.laplacian (fun y ↦ f y τ) x ≤ C_sub
  hsubR : ∀ x ∈ closedBall x₀ R, ∀ τ ∈ Ioo (max 0 τ_lo) τ₀,
    0 < f x τ → ftR x τ - d * Laplacian.laplacian (fun y ↦ f y τ) x ≤ C_sub

/-- Restricts a `PiecewiseParabolicSubsol` to a smaller spatial radius and shorter time interval. -/
def piecewiseParabolicSubsolMono {n : ℕ} {d C_sub : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {R R' τ_lo τ_lo' τ₀ : ℝ} (hR' : R' ≤ R) (hτ_lo : τ_lo ≤ τ_lo')
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
        :
    PiecewiseParabolicSubsol n d C_sub x₀ R' τ_lo' τ₀ f := by
  have hcb : closedBall x₀ R' ⊆ closedBall x₀ R := closedBall_subset_closedBall hR'
  have hicc : Icc τ_lo' τ₀ ⊆ Icc τ_lo τ₀ := Icc_subset_Icc_left hτ_lo
  have hL : Icc τ_lo' (min 0 τ₀) ⊆ Icc τ_lo (min 0 τ₀) := Icc_subset_Icc_left hτ_lo
  have hR_set : Icc (max 0 τ_lo') τ₀ ⊆ Icc (max 0 τ_lo) τ₀ :=
    Icc_subset_Icc_left (max_le (le_max_left _ _) (hτ_lo.trans (le_max_right _ _)))
  exact {
    ftL := hf.ftL
    ftR := hf.ftR
    hcont := hf.hcont.mono (prod_mono hcb hicc)
    hcd2 := fun τ hτ ↦ hf.hcd2 τ (hicc hτ)
    hcont_fderiv := hf.hcont_fderiv.mono (prod_mono hcb hicc)
    hcont_hess := hf.hcont_hess.mono (prod_mono hcb hicc)
    hcont_ftL := hf.hcont_ftL.mono (prod_mono hcb hL)
    hcont_ftR := hf.hcont_ftR.mono (prod_mono hcb hR_set)
    hderivL := fun x hx τ hτ ↦ hf.hderivL x (hcb hx) τ ⟨lt_of_le_of_lt hτ_lo hτ.1, hτ.2⟩
    hderivR := fun x hx τ hτ ↦ hf.hderivR x (hcb hx) τ
      ⟨lt_of_le_of_lt (max_le (le_max_left _ _) (hτ_lo.trans (le_max_right _ _))) hτ.1, hτ.2⟩
    hsubL := fun x hx τ hτ hfpos ↦
      hf.hsubL x (hcb hx) τ ⟨lt_of_le_of_lt hτ_lo hτ.1, hτ.2⟩ hfpos
    hsubR := fun x hx τ hτ hfpos ↦
      hf.hsubR x (hcb hx) τ
        ⟨lt_of_le_of_lt (max_le (le_max_left _ _) (hτ_lo.trans (le_max_right _ _))) hτ.1, hτ.2⟩
        hfpos }

lemma rampC2_nonneg (u : ℝ) : 0 ≤ rampC2 u := by
  by_cases h0 : u ≤ 0
  · simp [rampC2, h0]
  · have hpos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [rampC2, h0, h1, ↓reduceIte]
      have hfac : u ^ 3 - u ^ 4 / 2 = u ^ 3 * (1 - u / 2) := by ring
      rw [hfac]
      exact mul_nonneg (pow_nonneg hpos.le 3) (by linarith)
    · have hgt : 1 < u := not_le.mp h1
      simp only [rampC2, h0, h1, ↓reduceIte]
      linarith

lemma convexPosApprox_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ convexPosApprox ε s :=
  mul_nonneg hε.le (rampC2_nonneg _)

lemma mollC1_le_thirty (u : ℝ) : mollC1 u ≤ 30 := by
  by_cases h0 : u ≤ 0
  · simp [mollC1, h0]
  · have hpos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [mollC1, h0, h1, ↓reduceIte]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hv2 : (1 - u) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · simp [mollC1, h0, h1]

lemma mollC1'_abs_le (u : ℝ) : |mollC1' u| ≤ 60 := by
  by_cases h0 : u ≤ 0
  · simp [mollC1', h0]
  · have hpos : 0 < u := not_le.mp h0
    by_cases h1 : u ≤ 1
    · simp only [mollC1', h0, h1, ↓reduceIte]
      have ha : |u| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
      have hb : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |60 * u * (1 - u) * (1 - 2 * u)|
          = 60 * |u| * |1 - u| * |1 - 2 * u| := by
            simp only [abs_mul]; norm_num
        _ ≤ 60 * 1 * 1 * 1 := by
            gcongr
        _ = 60 := by ring
    · simp [mollC1', h0, h1]

lemma integral_mollC1_ibp_piece {t δ ε a b : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    {φ φ' : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ'_cont : ContinuousOn φ' (Icc a b))
    (hφ_deriv : ∀ r ∈ Ioo a b, HasDerivAt φ (φ' r) r) :
    let u := fun r ↦ δ⁻¹ * mollC1 ((t - r) / δ)
    let c := fun r ↦ convexPosApprox ε (φ r)
    ∫ r in a..b, (δ⁻¹ * (δ⁻¹ * mollC1' ((t - r) / δ))) * c r =
      -(u b * c b - u a * c a) +
        ∫ r in a..b, u r * (rampC2' (φ r / ε) * φ' r) := by
  intro u c
  let u' : ℝ → ℝ := fun r ↦ -(δ⁻¹ * (δ⁻¹ * mollC1' ((t - r) / δ)))
  let c' : ℝ → ℝ := fun r ↦ rampC2' (φ r / ε) * φ' r
  have hu_cont : ContinuousOn u [[a, b]] :=
    (continuous_const.mul (continuous_mollC1.comp
      ((continuous_const.sub continuous_id).div_const δ))).continuousOn
  have hc_cont : ContinuousOn c [[a, b]] :=
    ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hφ_cont).congr_mono
      (fun _ _ ↦ rfl) (by rw [uIcc_of_le hab])
  have hu_deriv : ∀ r ∈ Ioo (min a b) (max a b), HasDerivAt u (u' r) r := fun r _ ↦ by
    have harg : HasDerivAt (fun s ↦ (t - s) / δ) (-δ⁻¹) r := by
      have hd := ((hasDerivAt_const r t).sub (hasDerivAt_id' r)).div_const δ
      convert hd using 1
      ring
    refine (((hasDerivAt_mollC1 ((t - r) / δ)).comp r harg).const_mul δ⁻¹).congr_deriv ?_
    dsimp only [u']; ring
  have hc_deriv : ∀ r ∈ Ioo (min a b) (max a b), HasDerivAt c (c' r) r := fun r hr ↦ by
    rw [min_eq_left hab, max_eq_right hab] at hr
    exact ((hasDerivAt_convexPosApprox hε).comp r (hφ_deriv r hr)).congr_deriv rfl
  have hu'_cont : Continuous u' :=
    (continuous_const.mul (continuous_const.mul (continuous_mollC1'.comp
      ((continuous_const.sub continuous_id).div_const δ)))).neg
  have hu'_int : IntervalIntegrable u' volume a b := hu'_cont.intervalIntegrable a b
  have hc'_int : IntervalIntegrable c' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hrc2' : Continuous rampC2' :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rampC2' s).continuousAt
    exact (hrc2'.comp_continuousOn (hφ_cont.div_const ε)).mul hφ'_cont
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hu_cont hc_cont hu_deriv hc_deriv hu'_int hc'_int
  have hint1 : IntervalIntegrable (fun r ↦ u' r * c r) volume a b :=
    hu'_int.mul_continuousOn hc_cont
  have hint2 : IntervalIntegrable (fun r ↦ u r * c' r) volume a b :=
    hc'_int.continuousOn_mul hu_cont
  rw [intervalIntegral.integral_add hint1 hint2] at hibp
  have hneg : ∫ r in a..b, (δ⁻¹ * (δ⁻¹ * mollC1' ((t - r) / δ))) * c r =
      -(∫ r in a..b, u' r * c r) := by
    have hfun : (fun r ↦ (δ⁻¹ * (δ⁻¹ * mollC1' ((t - r) / δ))) * c r) =
        fun r ↦ -(u' r * c r) := funext fun r ↦ by dsimp only [u']; ring
    rw [hfun, intervalIntegral.integral_neg]
  rw [hneg]
  linarith

lemma continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X]
    (S : Finset ι) {F : ι → X → ℝ} {T : Set X}
    (hF : ∀ i ∈ S, ContinuousOn (F i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, F i x) T := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have hsub : ContinuousOn (fun x ↦ ∑ j ∈ s, F j x) T :=
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add hsub

lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure ℝ}
    (S : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih hf_s)

lemma integral_finset_sum_aux {ι : Type*} {μ : Measure ℝ}
    (S : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (integrable_finset_sum_aux s hf_s),
      ih hf_s]

/-- Time weight of the mollified subsolution. -/
def mollSubsolW (t₀ δ r : ℝ) : ℝ :=
  δ⁻¹ * mollC1 ((t₀ - r) / δ)

lemma continuous_mollSubsolW (t₀ δ : ℝ) : Continuous (mollSubsolW t₀ δ) :=
  continuous_const.mul (continuous_mollC1.comp ((continuous_const.sub continuous_id).div_const δ))

/-- The mollified integrand. -/
def mollSubsolF {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ δ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  mollSubsolW t₀ δ r * convexPosApprox ε (f z r)

/-- Its spatial gradient integrand. -/
def mollSubsolG {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ δ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (mollSubsolW t₀ δ r * rampC2' (f z r / ε)) • fderiv ℝ (fun p ↦ f p r) z

/-- Its Hessian integrand. -/
def mollSubsolH {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ δ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
        →L[ℝ] ℝ :=
  mollSubsolW t₀ δ r •
    (((ε⁻¹ * rampC2'' (f z r / ε)) • fderiv ℝ (fun p ↦ f p r) z).smulRight
        (fderiv ℝ (fun p ↦ f p r) z) +
      rampC2' (f z r / ε) • fderiv ℝ (fderiv ℝ fun p ↦ f p r) z)

lemma mollified_convex_bdd {n : ℕ} {d C_sub R τ_lo τ₀ ε : ℝ}
    (hR : 0 < R) (hτ_lt : τ_lo < τ₀) (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin n)}
        {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f) :
    ∃ B_f : ℝ, 0 ≤ B_f ∧ ∀ y ∈ closedBall x₀ R, ∀ r ∈ Icc τ_lo τ₀,
      0 ≤ convexPosApprox ε (f y r) ∧ convexPosApprox ε (f y r) ≤ B_f := by
  have hk_cpct : IsCompact (closedBall x₀ R ×ˢ Icc τ_lo τ₀) :=
    (isCompact_closedBall x₀ R).prod isCompact_Icc
  obtain ⟨B_f, hB_f⟩ := hk_cpct.bddAbove_image hf.hcont.norm
  have hBf_nn : 0 ≤ B_f :=
    (norm_nonneg _).trans
      (hB_f ⟨(x₀, τ_lo), mk_mem_prod (mem_closedBall_self hR.le) ⟨le_rfl, hτ_lt.le⟩, rfl⟩)
  refine ⟨B_f, hBf_nn, fun y hy r hr ↦ ⟨convexPosApprox_nonneg hε _, ?_⟩⟩
  have hle := (convexPosApprox_bounds hε (s := f y r)).2
  have hfn : f y r ≤ B_f := (le_abs_self _).trans (hB_f ⟨(y, r), mk_mem_prod hy hr, rfl⟩)
  exact hle.trans (max_le hfn hBf_nn)

lemma mollified_convex_cont_nonneg {n : ℕ} {d C_sub R τ_lo τ₀ ε δ : ℝ}
    (hR : 0 < R) (hτ_lt : τ_lo < τ₀) (hε : 0 < ε) (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t δ ε y r
    ContinuousOn (Function.uncurry v) (closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀) ∧
      (∀ y ∈ closedBall x₀ R, ∀ t ∈ Icc (τ_lo + δ) τ₀, 0 ≤ v y t) := by
  intro v
  obtain ⟨B_f, _, hcv_bd⟩ := mollified_convex_bdd hR hτ_lt hε hf
  refine ⟨?_, fun y hy t _ ↦ intervalIntegral.integral_nonneg hτ_lt.le fun r hr ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)) (hcv_bd y hy r hr).1⟩
  intro ⟨y₀, t₀⟩ hyt₀
  let F : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ := fun p r ↦ mollSubsolF f p.2 δ ε p.1 r
  have hF_meas : ∀ᶠ p in 𝓝[closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀] (y₀, t₀),
      AEStronglyMeasurable (F p) (volume.restrict (Ι τ_lo τ₀)) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hfp : ContinuousOn (fun r ↦ f p.1 r) (Icc τ_lo τ₀) :=
      hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
        fun r hr ↦ ⟨hp.1, hr⟩
    have hFp_cont : ContinuousOn (F p) (Icc τ_lo τ₀) :=
      (continuous_mollSubsolW p.2 δ).continuousOn.mul
        ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfp)
    rw [uIoc_of_le hτ_lt.le]
    exact (hFp_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_bd : ∀ᶠ p in 𝓝[closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀] (y₀, t₀),
      ∀ᵐ r ∂volume, r ∈ Ι τ_lo τ₀ → ‖F p r‖ ≤ δ⁻¹ * 30 * B_f := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    filter_upwards with r hr
    rw [uIoc_of_le hτ_lt.le] at hr
    have hnn : 0 ≤ F p r :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _))
        (hcv_bd p.1 hp.1 r (Ioc_subset_Icc_self hr)).1
    rw [Real.norm_of_nonneg hnn]
    have h1 : mollSubsolW p.2 δ r ≤ δ⁻¹ * 30 :=
      mul_le_mul_of_nonneg_left (mollC1_le_thirty _) (inv_nonneg.mpr hδ.le)
    exact mul_le_mul h1 (hcv_bd p.1 hp.1 r (Ioc_subset_Icc_self hr)).2
      (hcv_bd p.1 hp.1 r (Ioc_subset_Icc_self hr)).1 (by positivity)
  have hF_c : ∀ᵐ r ∂volume, r ∈ Ι τ_lo τ₀ →
      ContinuousWithinAt (fun p ↦ F p r) (closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀) (y₀, t₀) := by
    filter_upwards with r hr
    rw [uIoc_of_le hτ_lt.le] at hr
    have hc1 : ContinuousWithinAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ mollSubsolW p.2 δ r)
        (closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀) (y₀, t₀) :=
      (continuous_const.mul (continuous_mollC1.comp
        ((continuous_snd.sub continuous_const).div_const δ))).continuousWithinAt
    have hc2_f : ContinuousWithinAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 r)
        (closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀) (y₀, t₀) :=
      (hf.hcont.comp
        ((continuousOn_fst (s := closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀)).prodMk continuousOn_const)
        fun p hp ↦ ⟨hp.1, Ioc_subset_Icc_self hr⟩) (y₀, t₀) hyt₀
    exact hc1.mul
      (((contDiff_convexPosApprox ε).continuous.continuousAt).comp_continuousWithinAt hc2_f)
  exact intervalIntegral.continuousWithinAt_of_dominated_interval
    hF_meas hF_bd intervalIntegrable_const hF_c

lemma mollified_convex_spatial_steps {n : ℕ} {d C_sub R τ_lo τ₀ ε δ t₀ : ℝ}
    (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f) :
    ContinuousOn (Function.uncurry (mollSubsolH f t₀ δ ε)) (ball x₀ R ×ˢ Icc τ_lo τ₀) ∧
      (∀ z ∈ ball x₀ R, HasFDerivAt
        (fun p ↦ ∫ r in Ioc τ_lo τ₀, mollSubsolF f t₀ δ ε p r)
        (∫ r in Ioc τ_lo τ₀, mollSubsolG f t₀ δ ε z r) z) ∧
      (∀ z ∈ ball x₀ R, HasFDerivAt
        (fun p ↦ ∫ r in Ioc τ_lo τ₀, mollSubsolG f t₀ δ ε p r)
        (∫ r in Ioc τ_lo τ₀, mollSubsolH f t₀ δ ε z r) z) := by
  have hU_sub : ball x₀ R ⊆ closedBall x₀ R := ball_subset_closedBall
  have hk_meas : MeasurableSet (Ioc τ_lo τ₀) := measurableSet_Ioc
  have hk_sub : Ioc τ_lo τ₀ ⊆ Icc τ_lo τ₀ := Ioc_subset_Icc_self
  have hk_vol : volume (Ioc τ_lo τ₀) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hw_cont : Continuous (mollSubsolW t₀ δ) := continuous_mollSubsolW t₀ δ
  have hrc2' : Continuous rampC2' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rampC2' s).continuousAt
  have hF_fd : ∀ z ∈ ball x₀ R, ∀ r ∈ Icc τ_lo τ₀,
      HasFDerivAt (fun p ↦ mollSubsolF f t₀ δ ε p r) (mollSubsolG f t₀ δ ε z r) z :=
    fun z _ r hr ↦ by
      have hcdz : ContDiffAt ℝ 2 (fun p ↦ f p r) z := (hf.hcd2 r hr).contDiffAt
      have hdz : DifferentiableAt ℝ (fun p ↦ f p r) z := hcdz.differentiableAt (by norm_num)
      have hcpx := (hasDerivAt_convexPosApprox hε).comp_hasFDerivAt z hdz.hasFDerivAt
      simpa [mollSubsolF, mollSubsolG, smul_smul] using hcpx.const_mul (mollSubsolW t₀ δ r)
  have hG_cont : ContinuousOn (Function.uncurry (mollSubsolG f t₀ δ ε))
      (ball x₀ R ×ˢ Icc τ_lo τ₀) := by
    have hc_scal : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ mollSubsolW t₀ δ q.2 * rampC2' (f q.1 q.2 / ε))
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      (hw_cont.comp continuous_snd).continuousOn.mul
        (hrc2'.comp_continuousOn ((hf.hcont.mono (prod_mono hU_sub Subset.rfl)).div_const ε))
    exact hc_scal.smul (hf.hcont_fderiv.mono (prod_mono hU_sub Subset.rfl))
  have hG_fd : ∀ z ∈ ball x₀ R, ∀ r ∈ Icc τ_lo τ₀,
      HasFDerivAt (fun p ↦ mollSubsolG f t₀ δ ε p r) (mollSubsolH f t₀ δ ε z r) z :=
    fun z hz r hr ↦ by
      have hcdz : ContDiffAt ℝ 2 (fun p ↦ f p r) z := (hf.hcd2 r hr).contDiffAt
      have hfd_eq : (fun p ↦ mollSubsolG f t₀ δ ε p r) =ᶠ[𝓝 z]
          fun p ↦ mollSubsolW t₀ δ r • fderiv ℝ (fun q ↦ convexPosApprox ε (f q r)) p := by
        filter_upwards [isOpen_ball.mem_nhds hz] with p _
        have hcd_p : DifferentiableAt ℝ (fun q ↦ f q r) p :=
          ((hf.hcd2 r hr).contDiffAt).differentiableAt (by norm_num)
        have hcpx_p := (hasDerivAt_convexPosApprox hε).comp_hasFDerivAt p hcd_p.hasFDerivAt
        dsimp only [mollSubsolG]
        rw [show (fun q ↦ convexPosApprox ε (f q r)) = convexPosApprox ε ∘ fun q ↦ f q r from rfl,
          hcpx_p.fderiv, smul_smul]
      have hcd_cpx : ContDiffAt ℝ 2 (fun q ↦ convexPosApprox ε (f q r)) z :=
        (contDiff_convexPosApprox ε).contDiffAt.comp z hcdz
      have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ convexPosApprox ε (f q r))) z :=
        (hcd_cpx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hsec := (hdiff2.hasFDerivAt.const_smul (mollSubsolW t₀ δ r)).congr_of_eventuallyEq hfd_eq
      dsimp only [mollSubsolH]
      rwa [second_fderiv_convexPosApprox_comp hε hcdz] at hsec
  have hH_cont : ContinuousOn (Function.uncurry (mollSubsolH f t₀ δ ε))
      (ball x₀ R ×ˢ Icc τ_lo τ₀) := by
    have hf_sub := hf.hcont.mono (prod_mono hU_sub Subset.rfl)
    have hfd_sub := hf.hcont_fderiv.mono (prod_mono hU_sub Subset.rfl)
    have hhess_sub := hf.hcont_hess.mono (prod_mono hU_sub Subset.rfl)
    have hc_w : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ mollSubsolW t₀ δ q.2)
        (ball x₀ R ×ˢ Icc τ_lo τ₀) := (hw_cont.comp continuous_snd).continuousOn
    have hc_c2 : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ε⁻¹ * rampC2'' (f q.1 q.2 / ε))
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      continuousOn_const.mul (continuous_rampC2''.comp_continuousOn (hf_sub.div_const ε))
    have hc_c1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ rampC2' (f q.1 q.2 / ε))
        (ball x₀ R ×ˢ Icc τ_lo τ₀) := hrc2'.comp_continuousOn (hf_sub.div_const ε)
    have hc_sr : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ((ε⁻¹ * rampC2'' (f q.1 q.2 / ε)) • fderiv ℝ (fun p ↦ f p q.2) q.1).smulRight
            (fderiv ℝ (fun p ↦ f p q.2) q.1)) (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.comp_continuousOn
        ((hc_c2.smul hfd_sub).prodMk hfd_sub)
    exact hc_w.smul (hc_sr.add (hc_c1.smul hhess_sub))
  refine ⟨hH_cont, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hf1 : ContinuousOn (Function.uncurry (mollSubsolF f t₀ δ ε))
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      (hw_cont.comp continuous_snd).continuousOn.mul
        ((contDiff_convexPosApprox ε).continuous.comp_continuousOn
          (hf.hcont.mono (prod_mono hU_sub Subset.rfl)))
    have hf3 : ContinuousOn
        (Function.uncurry fun q r ↦ fderiv ℝ (fun p ↦ mollSubsolF f t₀ δ ε p r) q)
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      hG_cont.congr fun ⟨p, r⟩ hpr ↦ (hF_fd p hpr.1 r hpr.2).fderiv
    have hkey := hasFDerivAt_integral_of_continuousOn_fderiv
      (F := mollSubsolF f t₀ δ ε) (isOpen_ball.mem_nhds hz) isCompact_Icc hk_meas hk_vol
      hk_sub hf1 (fun r hr p hp ↦ (hF_fd p hp r hr).differentiableAt.differentiableWithinAt) hf3
    exact hkey.congr_fderiv
      (setIntegral_congr_fun hk_meas fun r hr ↦ (hF_fd z hz r (hk_sub hr)).fderiv)
  · have hf3 : ContinuousOn
        (Function.uncurry fun q r ↦ fderiv ℝ (fun p ↦ mollSubsolG f t₀ δ ε p r) q)
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      hH_cont.congr fun ⟨p, r⟩ hpr ↦ (hG_fd p hpr.1 r hpr.2).fderiv
    have hkey := hasFDerivAt_integral_of_continuousOn_fderiv
      (F := mollSubsolG f t₀ δ ε) (isOpen_ball.mem_nhds hz) isCompact_Icc hk_meas hk_vol
      hk_sub hG_cont (fun r hr p hp ↦ (hG_fd p hp r hr).differentiableAt.differentiableWithinAt)
      hf3
    exact hkey.congr_fderiv
      (setIntegral_congr_fun hk_meas fun r hr ↦ (hG_fd z hz r (hk_sub hr)).fderiv)

lemma continuousOn_integral_Ioc_of_continuousOn {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : EuclideanSpace ℝ (Fin n)} {R τ_lo τ₀ : ℝ} (hτ_lt : τ_lo < τ₀)
    {H : EuclideanSpace ℝ (Fin n) → ℝ → E}
    (hH_cont : ContinuousOn (Function.uncurry H) (ball x₀ R ×ˢ Icc τ_lo τ₀)) :
    ContinuousOn (fun z ↦ ∫ r in Ioc τ_lo τ₀, H z r) (ball x₀ R) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  have hcp : IsCompact (closedBall z (ρ / 2) ×ˢ Icc τ_lo τ₀) :=
    (isCompact_closedBall z (ρ / 2)).prod isCompact_Icc
  have hsub_ball : closedBall z (ρ / 2) ⊆ ball x₀ R :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub
  have hsub_cp : closedBall z (ρ / 2) ×ˢ Icc τ_lo τ₀ ⊆ ball x₀ R ×ˢ Icc τ_lo τ₀ :=
    prod_mono hsub_ball Subset.rfl
  obtain ⟨B_H, hB_H⟩ := hcp.bddAbove_image (hH_cont.mono hsub_cp).norm
  have hev_cb : closedBall z (ρ / 2) ∈ 𝓝 z := closedBall_mem_nhds z (half_pos hρ)
  have hint_eq : (fun p ↦ ∫ r in Ioc τ_lo τ₀, H p r) = fun p ↦ ∫ r in τ_lo..τ₀, H p r :=
    funext fun p ↦ (intervalIntegral.integral_of_le hτ_lt.le).symm
  rw [hint_eq]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B_H) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev_cb] with p hp
    have hg : ContinuousOn (fun r : ℝ ↦ (p, r)) (Icc τ_lo τ₀) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmap : MapsTo (fun r : ℝ ↦ (p, r)) (Icc τ_lo τ₀) (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      fun r hr ↦ mk_mem_prod (hsub_ball hp) hr
    have hp_c : ContinuousOn (fun r ↦ H p r) (Icc τ_lo τ₀) := hH_cont.comp hg hmap
    rw [uIoc_of_le hτ_lt.le]
    exact (hp_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hev_cb] with p hp
    filter_upwards with r hr
    rw [uIoc_of_le hτ_lt.le] at hr
    exact hB_H ⟨(p, r), mk_mem_prod hp (Ioc_subset_Icc_self hr), rfl⟩
  · filter_upwards with r hr
    rw [uIoc_of_le hτ_lt.le] at hr
    have hg : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) ↦ (p, r)) (ball x₀ R) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hmap : MapsTo (fun p : EuclideanSpace ℝ (Fin n) ↦ (p, r)) (ball x₀ R)
        (ball x₀ R ×ˢ Icc τ_lo τ₀) :=
      fun p hp ↦ mk_mem_prod hp (Ioc_subset_Icc_self hr)
    have hc_at : ContinuousOn (fun p ↦ H p r) (ball x₀ R) := hH_cont.comp hg hmap
    exact hc_at.continuousAt (isOpen_ball.mem_nhds hz)

lemma mollified_convex_spatial_c2 {n : ℕ} {d C_sub R τ_lo τ₀ ε δ t₀ : ℝ}
    (hτ_lt : τ_lo < τ₀) (hε : 0 < ε) {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ ball x₀ R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
        :
    ContDiffAt ℝ 2 (fun z ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t₀ δ ε z r) y₀ ∧
      Laplacian.laplacian (fun z ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t₀ δ ε z r) y₀ =
        ∫ r in τ_lo..τ₀,
          mollSubsolW t₀ δ r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀ := by
  obtain ⟨hH_cont, hstep1_fd, hstep2_fd⟩ :=
    mollified_convex_spatial_steps (t₀ := t₀) (δ := δ) hε hf
  let F := mollSubsolF f t₀ δ ε
  let G := mollSubsolG f t₀ δ ε
  let H := mollSubsolH f t₀ δ ε
  have hv_eq : ∀ z, (∫ r in τ_lo..τ₀, F z r) = ∫ r in Ioc τ_lo τ₀, F z r :=
    fun z ↦ intervalIntegral.integral_of_le hτ_lt.le
  have hH_int_cont : ContinuousOn (fun z ↦ ∫ r in Ioc τ_lo τ₀, H z r) (ball x₀ R) :=
    continuousOn_integral_Ioc_of_continuousOn hτ_lt hH_cont
  have hv_c2 : ContDiffOn ℝ 2 (fun p ↦ ∫ r in Ioc τ_lo τ₀, F p r) (ball x₀ R) := by
    have hcd_H : ContDiffOn ℝ (0 : ℕ∞) (fun p ↦ ∫ r in Ioc τ_lo τ₀, H p r) (ball x₀ R) :=
      contDiffOn_zero.mpr hH_int_cont
    have hcd_G : ContDiffOn ℝ (1 : ℕ∞) (fun p ↦ ∫ r in Ioc τ_lo τ₀, G p r) (ball x₀ R) := by
      rw [show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
      intro p hp
      refine ⟨ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp),
        fun h ↦ by simp at h, fun q ↦ ∫ r in Ioc τ_lo τ₀, H q r,
        fun q hq ↦ (hstep2_fd q hq).hasFDerivWithinAt, hcd_H⟩
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    refine ⟨ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp),
      fun h ↦ by simp at h, fun q ↦ ∫ r in Ioc τ_lo τ₀, G q r,
      fun q hq ↦ (hstep1_fd q hq).hasFDerivWithinAt, hcd_G⟩
  have hv_cdAt : ContDiffAt ℝ 2 (fun z ↦ ∫ r in τ_lo..τ₀, F z r) y₀ := by
    simpa only [← hv_eq] using hv_c2.contDiffAt (isOpen_ball.mem_nhds hy₀)
  refine ⟨hv_cdAt, ?_⟩
  have hdiff2_v : DifferentiableAt ℝ (fderiv ℝ fun p ↦ ∫ r in Ioc τ_lo τ₀, F p r) y₀ :=
    ((hv_c2.contDiffAt (isOpen_ball.mem_nhds hy₀)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfv_eq : fderiv ℝ (fun p ↦ ∫ r in Ioc τ_lo τ₀, F p r) =ᶠ[𝓝 y₀]
      fun p ↦ ∫ r in Ioc τ_lo τ₀, G p r := by
    filter_upwards [isOpen_ball.mem_nhds hy₀] with p hp
    exact (hstep1_fd p hp).fderiv
  have hfv2_eq : fderiv ℝ (fderiv ℝ fun p ↦ ∫ r in Ioc τ_lo τ₀, F p r) y₀ =
      ∫ r in Ioc τ_lo τ₀, H y₀ r :=
    ((hstep2_fd y₀ hy₀).congr_of_eventuallyEq hfv_eq).fderiv
  have hH_int : Integrable (fun r ↦ H y₀ r) (volume.restrict (Ioc τ_lo τ₀)) :=
    (hH_cont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
      fun r hr ↦ ⟨hy₀, hr⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change Laplacian.laplacian (fun z ↦ ∫ r in τ_lo..τ₀, F z r) y₀ = _
  simp_rw [hv_eq]
  rw [laplacian_eq_sum_fderiv_fderiv hdiff2_v, hfv2_eq]
  have hcoord : ∀ i : Fin n,
      (∫ r in Ioc τ_lo τ₀, H y₀ r) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∫ r in Ioc τ_lo τ₀, H y₀ r (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    fun i ↦ by
      have h1 : (∫ r in Ioc τ_lo τ₀, H y₀ r) (EuclideanSpace.single i 1) =
          ∫ r in Ioc τ_lo τ₀, H y₀ r (EuclideanSpace.single i 1) :=
        ContinuousLinearMap.integral_apply hH_int (EuclideanSpace.single i 1)
      have hH_int1 : Integrable (fun r ↦ H y₀ r (EuclideanSpace.single i 1))
          (volume.restrict (Ioc τ_lo τ₀)) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ))).integrable_comp hH_int
      rw [h1]
      exact ContinuousLinearMap.integral_apply hH_int1 (EuclideanSpace.single i 1)
  simp_rw [hcoord]
  have hsum_int : ∀ i ∈ Finset.univ, Integrable (fun r ↦
      H y₀ r (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))
      (volume.restrict (Ioc τ_lo τ₀)) := fun i _ ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))).integrable_comp hH_int)
  rw [← integral_finset_sum_aux Finset.univ hsum_int, ← intervalIntegral.integral_of_le hτ_lt.le]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hτ_lt.le] at hr
  have hcd_r : ContDiffAt ℝ 2 (fun p ↦ f p r) y₀ := (hf.hcd2 r hr).contDiffAt
  have hcd_cp : ContDiffAt ℝ 2 (fun p ↦ convexPosApprox ε (f p r)) y₀ :=
    (contDiff_convexPosApprox ε).contDiffAt.comp y₀ hcd_r
  have hd2_cp : DifferentiableAt ℝ (fderiv ℝ (fun p ↦ convexPosApprox ε (f p r))) y₀ :=
    (hcd_cp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv hd2_cp, second_fderiv_convexPosApprox_comp hε hcd_r,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [H, mollSubsolH]
  ring

lemma mollified_convex_hasDerivAt_t {n : ℕ} {d C_sub R τ_lo τ₀ ε δ t₀ : ℝ}
    (hR : 0 < R) (hτ_lt : τ_lo < τ₀) (hε : 0 < ε) (hδ : 0 < δ)
    (ht₀ : t₀ ∈ Ioo (τ_lo + δ) τ₀) {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ closedBall x₀ R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
        :
    HasDerivAt (fun t ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t δ ε y₀ r)
      (∫ r in τ_lo..τ₀, (δ⁻¹ * (δ⁻¹ * mollC1' ((t₀ - r) / δ))) * convexPosApprox ε (f y₀ r))
      t₀ := by
  obtain ⟨B_f, _, hcv_bd⟩ := mollified_convex_bdd hR hτ_lt hε hf
  let Ft : ℝ → ℝ → ℝ := fun t r ↦ mollSubsolF f t δ ε y₀ r
  let Ft' : ℝ → ℝ → ℝ := fun t r ↦
    (δ⁻¹ * (δ⁻¹ * mollC1' ((t - r) / δ))) * convexPosApprox ε (f y₀ r)
  have hk_meas : MeasurableSet (Ioc τ_lo τ₀) := measurableSet_Ioc
  have hk_vol : volume (Ioc τ_lo τ₀) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hs : Ioo (τ_lo + δ) τ₀ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hfc0 : ContinuousOn (fun r ↦ f y₀ r) (Icc τ_lo τ₀) :=
    hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
      fun r hr ↦ ⟨hy₀, hr⟩
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (Ft t) (volume.restrict (Ioc τ_lo τ₀)) := by
    refine Eventually.of_forall fun t ↦ ?_
    have hftc : ContinuousOn (Ft t) (Icc τ_lo τ₀) :=
      (continuous_mollSubsolW t δ).continuousOn.mul
        ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc0)
    exact (hftc.mono Ioc_subset_Icc_self).aestronglyMeasurable hk_meas
  have hint0 : Integrable (Ft t₀) (volume.restrict (Ioc τ_lo τ₀)) := by
    have hftc : ContinuousOn (Ft t₀) (Icc τ_lo τ₀) :=
      (continuous_mollSubsolW t₀ δ).continuousOn.mul
        ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc0)
    exact hftc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmeas' : AEStronglyMeasurable (Ft' t₀) (volume.restrict (Ioc τ_lo τ₀)) := by
    have hftc' : ContinuousOn (Ft' t₀) (Icc τ_lo τ₀) :=
      (continuous_const.mul (continuous_const.mul (continuous_mollC1'.comp
        ((continuous_const.sub continuous_id).div_const δ)))).continuousOn.mul
        ((contDiff_convexPosApprox ε).continuous.comp_continuousOn hfc0)
    exact (hftc'.mono Ioc_subset_Icc_self).aestronglyMeasurable hk_meas
  have hbd' : ∀ᵐ r ∂(volume.restrict (Ioc τ_lo τ₀)),
      ∀ t ∈ Ioo (τ_lo + δ) τ₀, ‖Ft' t r‖ ≤ δ⁻¹ * (δ⁻¹ * 60) * B_f := by
    filter_upwards [ae_restrict_mem hk_meas] with r hr t _
    have hcv := hcv_bd y₀ hy₀ r (Ioc_subset_Icc_self hr)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hδ.le), abs_of_nonneg hcv.1]
    have h60 : |mollC1' ((t - r) / δ)| ≤ 60 := mollC1'_abs_le _
    have hm1 : δ⁻¹ * (δ⁻¹ * |mollC1' ((t - r) / δ)|) ≤ δ⁻¹ * (δ⁻¹ * 60) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h60 (inv_nonneg.mpr hδ.le))
        (inv_nonneg.mpr hδ.le)
    exact mul_le_mul hm1 hcv.2 hcv.1 (by positivity)
  have hbound_int : Integrable (fun _ ↦ δ⁻¹ * (δ⁻¹ * 60) * B_f)
      (volume.restrict (Ioc τ_lo τ₀)) := integrableOn_const hk_vol
  have hdiff_r : ∀ᵐ r ∂(volume.restrict (Ioc τ_lo τ₀)),
      ∀ t ∈ Ioo (τ_lo + δ) τ₀, HasDerivAt (Ft · r) (Ft' t r) t := by
    refine Eventually.of_forall fun r t _ ↦ ?_
    have harg : HasDerivAt (fun s ↦ (s - r) / δ) δ⁻¹ t := by
      convert ((hasDerivAt_id' t).sub_const r).div_const δ using 1
      simp [one_div]
    refine (((((hasDerivAt_mollC1 ((t - r) / δ)).comp t harg).const_mul δ⁻¹).mul_const
      (convexPosApprox ε (f y₀ r)))).congr_deriv ?_
    dsimp only [Ft']; ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint0 hmeas'
    hbd' hbound_int hdiff_r).2
  have hcongr : (fun t ↦ ∫ r in Ioc τ_lo τ₀, Ft t r) =
      fun t ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t δ ε y₀ r :=
    funext fun t ↦ (intervalIntegral.integral_of_le hτ_lt.le).symm
  rw [hcongr] at key
  rwa [intervalIntegral.integral_of_le hτ_lt.le]

lemma mollified_convex_piece_bound {n : ℕ} {d C_sub R τ_lo τ₀ ε δ t₀ : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C_sub) (hε : 0 < ε) (hδ : 0 < δ) {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f)
    (hfc_full : ContinuousOn (f y₀) (Icc τ_lo τ₀))
    (hlap_cont_full : ContinuousOn
      (fun r ↦ mollSubsolW t₀ δ r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)
      (Icc τ_lo τ₀))
    {a b : ℝ} (hab_lt : a < b) (ha_lo : τ_lo ≤ a) (hb_hi : b ≤ τ₀)
    (φ' : ℝ → ℝ) (hφ'_cont : ContinuousOn φ' (Icc a b))
    (hφ_der : ∀ r ∈ Ioo a b, HasDerivAt (f y₀) (φ' r) r)
    (hsub_pt : ∀ r ∈ Ioo a b,
      0 < f y₀ r → φ' r - d * Laplacian.laplacian (fun z ↦ f z r) y₀ ≤ C_sub) :
    (∫ r in a..b, (δ⁻¹ * (δ⁻¹ * mollC1' ((t₀ - r) / δ))) * convexPosApprox ε (f y₀ r)) -
        d * ∫ r in a..b,
          mollSubsolW t₀ δ r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀ ≤
      -(mollSubsolW t₀ δ b * convexPosApprox ε (f y₀ b) -
          mollSubsolW t₀ δ a * convexPosApprox ε (f y₀ a)) +
        C_sub * ∫ r in a..b, mollSubsolW t₀ δ r := by
  let w := mollSubsolW t₀ δ
  have hw_cont : Continuous w := continuous_mollSubsolW t₀ δ
  have hrc2' : Continuous rampC2' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rampC2' s).continuousAt
  have hfc_ab : ContinuousOn (f y₀) (Icc a b) := hfc_full.mono (Icc_subset_Icc ha_lo hb_hi)
  have hibp := integral_mollC1_ibp_piece (t := t₀) (δ := δ) (ε := ε) hε hab_lt.le
    hfc_ab hφ'_cont hφ_der
  change _ = -(w b * convexPosApprox ε (f y₀ b) - w a * convexPosApprox ε (f y₀ a)) +
    ∫ r in a..b, w r * (rampC2' (f y₀ r / ε) * φ' r) at hibp
  rw [hibp]
  have hl1 : IntervalIntegrable (fun r ↦ w r * (rampC2' (f y₀ r / ε) * φ' r)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab_lt.le]
    exact (hw_cont.continuousOn).mul
      ((hrc2'.comp_continuousOn (hfc_ab.div_const ε)).mul hφ'_cont)
  have hl2 : IntervalIntegrable
      (fun r ↦ d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab_lt.le]
    exact (hlap_cont_full.mono (Icc_subset_Icc ha_lo hb_hi)).const_mul d
  have hl_rhs : IntervalIntegrable (fun r ↦ C_sub * w r) volume a b :=
    (hw_cont.const_mul C_sub).intervalIntegrable a b
  have hdiff_int :
      (∫ r in a..b, w r * (rampC2' (f y₀ r / ε) * φ' r)) -
          d * ∫ r in a..b, w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀ =
        ∫ r in a..b, (w r * (rampC2' (f y₀ r / ε) * φ' r) -
          d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)) := by
    rw [← intervalIntegral.integral_const_mul d, ← intervalIntegral.integral_sub hl1 hl2]
  rw [add_sub_assoc]
  calc -(w b * convexPosApprox ε (f y₀ b) - w a * convexPosApprox ε (f y₀ a)) +
        ((∫ r in a..b, w r * (rampC2' (f y₀ r / ε) * φ' r)) -
          d * ∫ r in a..b, w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)
      = -(w b * convexPosApprox ε (f y₀ b) - w a * convexPosApprox ε (f y₀ a)) +
          ∫ r in a..b, (w r * (rampC2' (f y₀ r / ε) * φ' r) -
            d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)) := by
        rw [hdiff_int]
    _ ≤ -(w b * convexPosApprox ε (f y₀ b) - w a * convexPosApprox ε (f y₀ a)) +
          ∫ r in a..b, C_sub * w r := by
        gcongr 1
        rw [intervalIntegral.integral_of_le hab_lt.le, intervalIntegral.integral_of_le hab_lt.le,
          ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        have hint_L : IntegrableOn (fun r ↦ w r * (rampC2' (f y₀ r / ε) * φ' r) -
            d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀))
            (Ioo a b) volume :=
          (hl1.sub hl2).1.mono_set Ioo_subset_Ioc_self
        have hint_R : IntegrableOn (fun r ↦ C_sub * w r) (Ioo a b) volume :=
          hl_rhs.1.mono_set Ioo_subset_Ioc_self
        refine setIntegral_mono_on hint_L hint_R measurableSet_Ioo fun r hr ↦ ?_
        have hr_icc : r ∈ Icc τ_lo τ₀ := Icc_subset_Icc ha_lo hb_hi (Ioo_subset_Icc_self hr)
        have hw_nn : 0 ≤ w r := mul_nonneg (inv_nonneg.mpr hδ.le) (mollC1_nonneg _)
        have hrc := rampC2'_bounds (f y₀ r / ε)
        have hlap_le :=
          spatialLaplacian_convexPosApprox_le hε (x := y₀) ((hf.hcd2 r hr_icc).contDiffAt)
        have hstep : w r * (rampC2' (f y₀ r / ε) * φ' r) -
              d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀) ≤
            (w r * rampC2' (f y₀ r / ε)) *
              (φ' r - d * Laplacian.laplacian (fun z ↦ f z r) y₀) := by
          have hmul : d * (w r * (rampC2' (f y₀ r / ε) *
                Laplacian.laplacian (fun z ↦ f z r) y₀)) ≤
              d * (w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlap_le hw_nn) hd.le
          linarith
        refine hstep.trans ?_
        by_cases hfp : 0 < f y₀ r
        · have hsub := hsub_pt r hr hfp
          have h1 : (w r * rampC2' (f y₀ r / ε)) *
                (φ' r - d * Laplacian.laplacian (fun z ↦ f z r) y₀) ≤
              (w r * rampC2' (f y₀ r / ε)) * C_sub :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg hw_nn hrc.1)
          have h2 : (w r * rampC2' (f y₀ r / ε)) * C_sub ≤ (w r * 1) * C_sub :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrc.2 hw_nn) hC
          linarith
        · have hfn : f y₀ r ≤ 0 := not_lt.mp hfp
          have hrz : rampC2' (f y₀ r / ε) = 0 :=
            rampC2'_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hfn hε.le)
          rw [hrz, mul_zero, zero_mul]
          exact mul_nonneg hC hw_nn
    _ = -(w b * convexPosApprox ε (f y₀ b) - w a * convexPosApprox ε (f y₀ a)) +
          C_sub * ∫ r in a..b, w r := by
        rw [intervalIntegral.integral_const_mul]

lemma mollified_convex_subsol_props {n : ℕ} {d C_sub R τ_lo τ₀ ε δ : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C_sub) (hτ_lt : τ_lo < τ₀) (hε : 0 < ε)
    (hδ : 0 < δ) (_hδ_lt : τ_lo + δ < τ₀) {x₀ : EuclideanSpace ℝ (Fin n)}
        {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : PiecewiseParabolicSubsol n d C_sub x₀ R τ_lo τ₀ f) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
      ∫ r in τ_lo..τ₀, δ⁻¹ * mollC1 ((t - r) / δ) * convexPosApprox ε (f y r)
    ContinuousOn (Function.uncurry v) (closedBall x₀ R ×ˢ Icc (τ_lo + δ) τ₀) ∧
      (∀ y ∈ closedBall x₀ R, ∀ t ∈ Icc (τ_lo + δ) τ₀, 0 ≤ v y t) ∧
      (∀ y ∈ ball x₀ R, ∀ t ∈ Ioo (τ_lo + δ) τ₀,
        DifferentiableAt ℝ (v y) t ∧
          ContDiffAt ℝ 2 (fun z ↦ v z t) y ∧
          deriv (v y) t - d * Laplacian.laplacian (fun z ↦ v z t) y ≤ C_sub) := by
  intro v
  obtain ⟨hcont_v, hnn_v⟩ := mollified_convex_cont_nonneg hR hτ_lt hε hδ hf
  refine ⟨hcont_v, hnn_v, fun y₀ hy₀ t₀ ht₀ ↦ ?_⟩
  have hU_sub : ball x₀ R ⊆ closedBall x₀ R := ball_subset_closedBall
  obtain ⟨hv_cdAt, hlap_v⟩ :=
    mollified_convex_spatial_c2 (t₀ := t₀) (δ := δ) hτ_lt hε hy₀ hf
  have hdt_v :=
    mollified_convex_hasDerivAt_t hR hτ_lt hε hδ ht₀ (hU_sub hy₀) hf
  refine ⟨hdt_v.differentiableAt, hv_cdAt, ?_⟩
  change deriv (fun t ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t δ ε y₀ r) t₀ -
      d * Laplacian.laplacian (fun z ↦ ∫ r in τ_lo..τ₀, mollSubsolF f t₀ δ ε z r) y₀ ≤ C_sub
  rw [hdt_v.deriv, hlap_v]
  let w := mollSubsolW t₀ δ
  have hw_cont : Continuous w := continuous_mollSubsolW t₀ δ
  have hrc2' : Continuous rampC2' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_rampC2' s).continuousAt
  have hzero_lo : w τ_lo = 0 := by
    dsimp only [w, mollSubsolW]
    have hge1 : 1 ≤ (t₀ - τ_lo) / δ := by rw [le_div_iff₀ hδ]; linarith [ht₀.1]
    simp [mollC1_eq_zero_of_not_mem (Or.inr hge1)]
  have hzero_hi : w τ₀ = 0 := by
    dsimp only [w, mollSubsolW]
    have hle0 : (t₀ - τ₀) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht₀.2]) hδ.le
    simp [mollC1_eq_zero_of_not_mem (Or.inl hle0)]
  have hfc_full : ContinuousOn (f y₀) (Icc τ_lo τ₀) :=
    hf.hcont.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
      fun r hr ↦ ⟨hU_sub hy₀, hr⟩
  have hlap_cont_full : ContinuousOn
      (fun r ↦ w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀) (Icc τ_lo τ₀) := by
    have hH_y : ContinuousOn
        (fun r ↦ fderiv ℝ (fderiv ℝ fun p ↦ convexPosApprox ε (f p r)) y₀) (Icc τ_lo τ₀) := by
      have h2 : ContinuousOn (fun r ↦ fderiv ℝ (fun p ↦ f p r) y₀) (Icc τ_lo τ₀) :=
        hf.hcont_fderiv.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
          fun r hr ↦ ⟨hU_sub hy₀, hr⟩
      have h3 : ContinuousOn (fun r ↦ fderiv ℝ (fderiv ℝ (fun p ↦ f p r)) y₀) (Icc τ_lo τ₀) :=
        hf.hcont_hess.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
          fun r hr ↦ ⟨hU_sub hy₀, hr⟩
      have hsr : ContinuousOn
          (fun r ↦ ((ε⁻¹ * rampC2'' (f y₀ r / ε)) • fderiv ℝ (fun p ↦ f p r) y₀).smulRight
            (fderiv ℝ (fun p ↦ f p r) y₀)) (Icc τ_lo τ₀) :=
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.comp_continuousOn
          (((continuousOn_const.mul
            (continuous_rampC2''.comp_continuousOn (hfc_full.div_const ε))).smul h2).prodMk h2)
      have hcomb : ContinuousOn (fun r ↦
          ((ε⁻¹ * rampC2'' (f y₀ r / ε)) • fderiv ℝ (fun p ↦ f p r) y₀).smulRight
              (fderiv ℝ (fun p ↦ f p r) y₀) +
            rampC2' (f y₀ r / ε) • fderiv ℝ (fderiv ℝ fun p ↦ f p r) y₀) (Icc τ_lo τ₀) :=
        hsr.add ((hrc2'.comp_continuousOn (hfc_full.div_const ε)).smul h3)
      exact hcomb.congr fun r hr ↦
        second_fderiv_convexPosApprox_comp hε (x := y₀) ((hf.hcd2 r hr).contDiffAt)
    have hsum : ContinuousOn (fun r ↦ ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ fun p ↦ convexPosApprox ε (f p r)) y₀
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc τ_lo τ₀) := by
      refine continuousOn_finset_sum_aux Finset.univ fun i _ ↦ ?_
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
      exact (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            ei).continuous.comp_continuousOn hH_y)
    have hlap_eq : EqOn (fun r ↦ Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)
        (fun r ↦ ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ fun p ↦ convexPosApprox ε (f p r)) y₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (Icc τ_lo τ₀) :=
      fun r hr ↦ by
        have hcd_cp : ContDiffAt ℝ 2 (fun p ↦ convexPosApprox ε (f p r)) y₀ :=
          (contDiff_convexPosApprox ε).contDiffAt.comp y₀ ((hf.hcd2 r hr).contDiffAt)
        exact laplacian_eq_sum_fderiv_fderiv
          ((hcd_cp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    exact (hw_cont.continuousOn).mul (hsum.congr hlap_eq)
  have hw_eq_one : ∫ r in τ_lo..τ₀, w r = 1 :=
    integral_inv_delta_mollC1_eq_one hδ ht₀.1.le ht₀.2.le
  rcases le_or_gt τ₀ 0 with hτ₀_le | h0_τ₀
  · have hbd := mollified_convex_piece_bound hd hC hε hδ hf hfc_full
      hlap_cont_full hτ_lt le_rfl le_rfl (hf.ftL y₀)
      (hf.hcont_ftL.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
        fun r hr ↦ ⟨hU_sub hy₀, by simpa [min_eq_right hτ₀_le] using hr⟩)
      (fun r hr ↦ hf.hderivL y₀ (hU_sub hy₀) r (by simpa [min_eq_right hτ₀_le] using hr))
      (fun r hr hfpos ↦
        hf.hsubL y₀ (hU_sub hy₀) r (by simpa [min_eq_right hτ₀_le] using hr) hfpos)
    change _ ≤ -(w τ₀ * convexPosApprox ε (f y₀ τ₀) - w τ_lo * convexPosApprox ε (f y₀ τ_lo)) +
      C_sub * ∫ r in τ_lo..τ₀, w r at hbd
    rw [hzero_hi, hzero_lo, zero_mul, zero_mul, sub_self, neg_zero, zero_add,
      hw_eq_one, mul_one] at hbd
    exact hbd
  · rcases le_or_gt 0 τ_lo with hτ_lo_ge | hτ_lo_neg
    · have hbd := mollified_convex_piece_bound hd hC hε hδ hf hfc_full
        hlap_cont_full hτ_lt le_rfl le_rfl (hf.ftR y₀)
        (hf.hcont_ftR.comp ((continuousOn_const (s := Icc τ_lo τ₀)).prodMk continuousOn_id)
          fun r hr ↦ ⟨hU_sub hy₀, by simpa [max_eq_right hτ_lo_ge] using hr⟩)
        (fun r hr ↦ hf.hderivR y₀ (hU_sub hy₀) r (by simpa [max_eq_right hτ_lo_ge] using hr))
        (fun r hr hfpos ↦
          hf.hsubR y₀ (hU_sub hy₀) r (by simpa [max_eq_right hτ_lo_ge] using hr) hfpos)
      change _ ≤ -(w τ₀ * convexPosApprox ε (f y₀ τ₀) - w τ_lo * convexPosApprox ε (f y₀ τ_lo)) +
        C_sub * ∫ r in τ_lo..τ₀, w r at hbd
      rw [hzero_hi, hzero_lo, zero_mul, zero_mul, sub_self, neg_zero, zero_add,
        hw_eq_one, mul_one] at hbd
      exact hbd
    · have hmoll_int : ∀ a b, τ_lo ≤ a → a ≤ b → b ≤ τ₀ →
          IntervalIntegrable
            (fun r ↦ (δ⁻¹ * (δ⁻¹ * mollC1' ((t₀ - r) / δ))) * convexPosApprox ε (f y₀ r))
            volume a b := fun a b ha hab hb ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact ((continuous_const.mul (continuous_const.mul (continuous_mollC1'.comp
          ((continuous_const.sub continuous_id).div_const δ)))).continuousOn (s := Icc a b)).mul
          ((contDiff_convexPosApprox ε).continuous.comp_continuousOn
            (hfc_full.mono (Icc_subset_Icc ha hb)))
      have hlap_int : ∀ a b, τ_lo ≤ a → a ≤ b → b ≤ τ₀ →
          IntervalIntegrable
            (fun r ↦ w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀)
            volume a b := fun a b ha hab hb ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact hlap_cont_full.mono (Icc_subset_Icc ha hb)
      have hL := mollified_convex_piece_bound hd hC hε hδ hf hfc_full
        hlap_cont_full hτ_lo_neg le_rfl h0_τ₀.le (hf.ftL y₀)
        (hf.hcont_ftL.comp ((continuousOn_const (s := Icc τ_lo 0)).prodMk continuousOn_id)
          fun r hr ↦ ⟨hU_sub hy₀, by simpa [min_eq_left h0_τ₀.le] using hr⟩)
        (fun r hr ↦ hf.hderivL y₀ (hU_sub hy₀) r (by simpa [min_eq_left h0_τ₀.le] using hr))
        (fun r hr hfpos ↦
          hf.hsubL y₀ (hU_sub hy₀) r (by simpa [min_eq_left h0_τ₀.le] using hr) hfpos)
      have hR := mollified_convex_piece_bound hd hC hε hδ hf hfc_full
        hlap_cont_full h0_τ₀ hτ_lo_neg.le le_rfl (hf.ftR y₀)
        (hf.hcont_ftR.comp ((continuousOn_const (s := Icc 0 τ₀)).prodMk continuousOn_id)
          fun r hr ↦ ⟨hU_sub hy₀, by simpa [max_eq_left hτ_lo_neg.le] using hr⟩)
        (fun r hr ↦ hf.hderivR y₀ (hU_sub hy₀) r (by simpa [max_eq_left hτ_lo_neg.le] using hr))
        (fun r hr hfpos ↦
          hf.hsubR y₀ (hU_sub hy₀) r (by simpa [max_eq_left hτ_lo_neg.le] using hr) hfpos)
      have hmoll_sum := intervalIntegral.integral_add_adjacent_intervals
        (hmoll_int τ_lo 0 le_rfl hτ_lo_neg.le h0_τ₀.le)
        (hmoll_int 0 τ₀ hτ_lo_neg.le h0_τ₀.le le_rfl)
      have hlap_sum := intervalIntegral.integral_add_adjacent_intervals
        (hlap_int τ_lo 0 le_rfl hτ_lo_neg.le h0_τ₀.le)
        (hlap_int 0 τ₀ hτ_lo_neg.le h0_τ₀.le le_rfl)
      have hw_sum := intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable (μ := volume) τ_lo 0)
        (hw_cont.intervalIntegrable (μ := volume) 0 τ₀)
      rw [hw_eq_one] at hw_sum
      change _ - d * ∫ r in τ_lo..0, w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r))
          y₀ ≤
        -(w 0 * convexPosApprox ε (f y₀ 0) - w τ_lo * convexPosApprox ε (f y₀ τ_lo)) +
          C_sub * ∫ r in τ_lo..0, w r at hL
      change _ - d * ∫ r in 0..τ₀,
          w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀ ≤
        -(w τ₀ * convexPosApprox ε (f y₀ τ₀) - w 0 * convexPosApprox ε (f y₀ 0)) +
          C_sub * ∫ r in 0..τ₀, w r at hR
      change _ - d * ∫ r in τ_lo..τ₀,
          w r * Laplacian.laplacian (fun p ↦ convexPosApprox ε (f p r)) y₀ ≤
        C_sub
      rw [hzero_lo, zero_mul] at hL
      rw [hzero_hi, zero_mul] at hR
      have hCw : C_sub * (∫ r in τ_lo..0, w r) + C_sub * (∫ r in 0..τ₀, w r) = C_sub := by
        rw [← mul_add, hw_sum, mul_one]
      rw [← hmoll_sum, ← hlap_sum, mul_add d]
      linarith

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
