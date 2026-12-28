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
import PDEBase.Parabolic.HeatDuhamelForcing.Basic

/-!
# The time derivative and the Laplacian

Second part of `PDEBase.Parabolic.HeatDuhamelForcing`: the time derivative of the Duhamel
integral, Fubini on the triangle, and its Laplacian.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-! ### The time derivative -/

theorem smul_integral_scaled {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (G : ℝ → W)
    (t : ℝ) :
    t • ∫ u in (0 : ℝ)..1, G (t * (1 - u)) = ∫ s in (0 : ℝ)..t, G s := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 : ∫ r in (0 : ℝ)..t, G (t - r) = ∫ s in (0 : ℝ)..t, G s := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) G t
    simpa using this
  have h2 : ∫ u in (0 : ℝ)..1, G (t - t * u) = t⁻¹ • ∫ r in (0 : ℝ)..t, G (t - r) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun r => G (t - r)) ht
    simpa using this
  have h3 : ∀ u : ℝ, t * (1 - u) = t - t * u := fun u => by ring
  simp only [h3]
  rw [h2, smul_inv_smul₀ ht, h1]

theorem intervalIntegrable_rpow_sub (s t : ℝ) :
    IntervalIntegrable (fun σ : ℝ => (σ - s) ^ (-(1 / 2 : ℝ))) volume s t := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s) (r := -(1 / 2 : ℝ))
    (by norm_num)).comp_sub_right s
  simpa using this

theorem integral_sub_rpow_neg_half {s t : ℝ} :
    ∫ σ in s..t, (σ - s) ^ (-(1 / 2 : ℝ)) = 2 * (t - s) ^ (1 / 2 : ℝ) := by
  have h0 := intervalIntegral.integral_comp_sub_right (a := s) (b := t)
    (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) s
  simp only [sub_self] at h0
  rw [h0, integral_rpow (Or.inl (by norm_num))]
  have h : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [h, Real.zero_rpow (by norm_num)]
  ring

/-- `∑ᵢ (D S(θ) ∂ᵢ f(·, s))(x) eᵢ`, the Laplacian of `S(θ) f(·, s)` at `x`. -/
def heatLapKernel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s θ : ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun z => heatCauchy
    (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, s)) z θ) x (EuclideanSpace.single i 1)

/-- The Laplacian of the Duhamel integral: `∑ᵢ D²v (eᵢ, eᵢ)`, from the gradients of the
integrals of `D_x f · eᵢ`. -/
def heatDuhamelBoundedLap {n : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ : ℝ) : ℝ :=
  ∑ i : Fin n, heatDuhamelBoundedGrad ε (dirDeriv f (EuclideanSpace.single i 1)) x σ
    (EuclideanSpace.single i 1)

theorem continuousOn_heatLapKernel {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun q : ℝ × ℝ => heatLapKernel f x q.1 q.2) {q | 0 < q.2} := by
  unfold heatLapKernel
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hj := continuousOn_fderiv_heatCauchy_joint (hf.dir_cont (EuclideanSpace.single i 1))
    (fun p => hf.dir_bound (EuclideanSpace.single i 1) p)
  have hcomp : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (fun z => heatCauchy
      (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, q.1)) z q.2) x) {q | 0 < q.2} := by
    refine ContinuousOn.comp hj (by fun_prop : Continuous (fun q : ℝ × ℝ => (x, q.1,
        q.2))).continuousOn ?_
    intro q hq
    exact hq
  exact hcomp.clm_apply continuousOn_const

theorem continuousOn_heatLapKernel_sub {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ContinuousOn (fun σ : ℝ => heatLapKernel f x s (ε * (σ - s))) (Ioi s) := by
  have h0 : ContinuousOn ((fun q : ℝ × ℝ => heatLapKernel f x q.1 q.2) ∘
      fun σ : ℝ => (s, ε * (σ - s))) (Ioi s) :=
    ContinuousOn.comp (continuousOn_heatLapKernel hf x)
      (by fun_prop : Continuous (fun σ : ℝ => (s, ε * (σ - s)))).continuousOn
      (fun σ hσ => mul_pos hε (sub_pos.mpr hσ))
  exact h0

theorem continuousOn_heatLapKernel_pair {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun q : ℝ × ℝ => heatLapKernel f x q.1 (ε * (q.2 - q.1))) {q | q.1 < q.2} := by
  have h0 : ContinuousOn ((fun q : ℝ × ℝ => heatLapKernel f x q.1 q.2) ∘
      fun q : ℝ × ℝ => (q.1, ε * (q.2 - q.1))) {q | q.1 < q.2} :=
    ContinuousOn.comp (continuousOn_heatLapKernel hf x)
      (by fun_prop : Continuous (fun q : ℝ × ℝ => (q.1, ε * (q.2 - q.1)))).continuousOn
      (fun q hq => mul_pos hε (sub_pos.mpr hq))
  exact h0

theorem norm_heatLapKernel_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ‖heatLapKernel f x s θ‖ ≤ (n * (2 ^ ((n : ℝ) / 2) * L)) * θ ^ (-(1 / 2 : ℝ)) := by
  unfold heatLapKernel
  calc _ ≤ ∑ i : Fin n, ‖fderiv ℝ (fun z => heatCauchy
        (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, s)) z θ) x
          (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (2 ^ ((n : ℝ) / 2) * L) * θ ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := norm_fderiv_heatCauchy_le (hf.dir_cont (EuclideanSpace.single i 1))
          (fun p => hf.dir_bound (EuclideanSpace.single i 1) p) x s hθ
        have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        rw [h2, mul_one] at h1
        calc _ ≤ ‖fderiv ℝ (fun z => heatCauchy
              (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, s)) z θ) x‖ *
              ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ _ := by rw [h2, mul_one]; exact h1
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem hasDerivAt_heatCauchy_time {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun θ' => heatCauchy (fun y => f (y, s)) x θ') (heatLapKernel f x s θ) θ := by
  have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => f (y, s)) :=
    hf.cont.comp (continuous_id.prodMk continuous_const)
  have hgb := memLp_top_of_bounded hg (fun y => hf.bound (y, s))
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy (fun y => f (y, s)) p.1 p.2) (x, θ) :=
    ((heatCauchy_contDiffOn hg hgb).contDiffAt (hopen.mem_nhds hθ)).differentiableAt
      (by simp)
  have hcomp : DifferentiableAt ℝ (fun θ' => heatCauchy (fun y => f (y, s)) x θ') θ :=
    hdiff.comp θ (f := fun θ' : ℝ => (x, θ')) ((differentiableAt_const x).prodMk
        differentiableAt_id)
  have heat := heatCauchy_heat_eq hg hgb x hθ
  have hval : deriv (fun θ' => heatCauchy (fun y => f (y, s)) x θ') θ = heatLapKernel f x s θ := by
    have h1 : deriv (fun θ' => heatCauchy (fun y => f (y, s)) x θ') θ =
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatCauchy (fun y => f (y, s)) y θ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by linarith [heat]
    rw [h1]
    unfold heatLapKernel
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF' : DifferentiableAt ℝ (fderiv ℝ (fun y => heatCauchy (fun y => f (y, s)) y θ)) x :=
      (heatCauchy_fderiv_fderiv_norm_le hg (fun y => hf.bound (y, s)) x hθ).1
    rw [fderiv_apply_aux hF' (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)]
    have hfun : (fun z => fderiv ℝ (fun y => heatCauchy (fun y => f (y, s)) y θ) z
        (EuclideanSpace.single i 1)) =
        fun z => heatCauchy (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, s)) z θ :=
      funext fun z => (fderiv_heatCauchy_eq (hf.smooth s) (fun y => hf.bound _)
        (fun y => hf.dbound (y, s)) z hθ).2.1 _
    rw [hfun]
  rw [← hval]
  exact hcomp.hasDerivAt

/-- For `s < t`, `S(t - s) f(·, s) (x) - f(x, s) = ε ∫ₛᵗ Δ S(σ - s) f(·, s) (x) dσ`. -/
theorem heatCauchy_sub_eq_integral {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {s t : ℝ} (hst : s < t) :
    heatCauchy (fun y => f (y, s)) x (ε * (t - s)) - f (x, s) =
      ε * ∫ σ in s..t, heatLapKernel f x s (ε * (σ - s)) := by
  have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => f (y, s)) :=
    hf.cont.comp (continuous_id.prodMk continuous_const)
  have hgb := memLp_top_of_bounded hg (fun y => hf.bound (y, s))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun σ =>
      if s < σ then heatCauchy (fun y => f (y, s)) x (ε * (σ - s)) else f (x, s) := ⟨_, rfl⟩
  have hψ_gt : ∀ σ, s < σ → ψ σ = heatCauchy (fun y => f (y, s)) x (ε * (σ - s)) := by
    intro σ h
    rw [hψ]
    simp [h]
  have hψ_s : ψ s = f (x, s) := by
    rw [hψ]
    simp
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hJ := continuousOn_heatCauchy_joint hf.cont hf.bound
  have hcont : ContinuousOn ψ (Icc s t) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with h | hσs
    · rw [← h, continuousWithinAt_Icc_iff_Ici hst, ← continuousWithinAt_Ioi_iff_Ici]
      have ht0 : Tendsto (fun σ : ℝ => (x, ε * (σ - s))) (𝓝[Ioi s] s)
          (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x, 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun σ : ℝ => (x, ε * (σ - s))) (𝓝 s) (𝓝 (x, ε * (s - s))) :=
            (continuous_const.prodMk (continuous_const.mul
              (continuous_id.sub continuous_const))).tendsto _
          rw [sub_self, mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          exact mul_pos hε (sub_pos.mpr hσ)
      have := (heatCauchy_tendsto hg hgb x).comp ht0
      show Tendsto ψ (𝓝[Ioi s] s) (𝓝 (ψ s))
      rw [hψ_s]
      refine Tendsto.congr' ?_ this
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hψ_gt σ hσ).symm
    · have hθ : 0 < ε * (σ - s) := mul_pos hε (sub_pos.mpr hσs)
      have hc1 : ContinuousAt (fun σ' : ℝ => heatCauchy (fun y => f (y, s)) x (ε * (σ' - s))) σ :=
        ContinuousAt.comp (f := fun σ' : ℝ => (x, s, ε * (σ' - s)))
          (hJ.continuousAt (hopen.mem_nhds hθ)) (by fun_prop)
      refine (hc1.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hσs] with σ' hσ'
      exact (hψ_gt σ' hσ').symm
  have hderiv : ∀ σ ∈ Ioo s t,
      HasDerivWithinAt ψ (ε * heatLapKernel f x s (ε * (σ - s))) (Ioi σ) σ := by
    intro σ hσ
    have hθ : 0 < ε * (σ - s) := mul_pos hε (sub_pos.mpr hσ.1)
    have h1 := (hasDerivAt_heatCauchy_time hf x s hθ).comp σ
      (((hasDerivAt_id σ).sub_const s).const_mul ε)
    have h2 : HasDerivAt ψ (heatLapKernel f x s (ε * (σ - s)) * (ε * 1)) σ := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hσ.1] with σ' hσ'
      simp [hψ_gt σ' hσ']
    have h3 : HasDerivAt ψ (ε * heatLapKernel f x s (ε * (σ - s))) σ := by
      convert h2 using 1
      ring
    exact h3.hasDerivWithinAt
  have hint : IntervalIntegrable (fun σ => ε * heatLapKernel f x s (ε * (σ - s))) volume s t := by
    refine intervalIntegrable_of_continuousOn_dom hst.le ?_
      (g := fun σ => ε * ((n * (2 ^ ((n : ℝ) / 2) * L)) * ε ^ (-(1 / 2 : ℝ))) *
        (σ - s) ^ (-(1 / 2 : ℝ)))
      ((intervalIntegrable_rpow_sub s t).const_mul _) ?_
    · exact continuousOn_const.mul
        ((continuousOn_heatLapKernel_sub hε hf x s).mono Ioc_subset_Ioi_self)
    · intro σ hσ
      have hθ : 0 < ε * (σ - s) := mul_pos hε (sub_pos.mpr hσ.1)
      have hε0 : 0 ≤ ε := hε.le
      rw [norm_mul, Real.norm_of_nonneg hε0]
      have := norm_heatLapKernel_le hf x s hθ
      rw [Real.mul_rpow hε0 (sub_pos.mpr hσ.1).le] at this
      calc ε * ‖heatLapKernel f x s (ε * (σ - s))‖
          ≤ ε * ((n * (2 ^ ((n : ℝ) / 2) * L)) *
            (ε ^ (-(1 / 2 : ℝ)) * (σ - s) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left this hε0
        _ = _ := by ring
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst.le hcont hderiv hint
  rw [hψ_gt t hst, hψ_s, intervalIntegral.integral_const_mul] at key
  linarith

/-! ### Fubini on the triangle -/

theorem slice_indicator_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ℝ → W) {s t : ℝ} (hs : 0 ≤ s) :
    ∫ σ in Ioc 0 t, (Ioi s).indicator g σ = ∫ σ in Ioc s t, g σ := by
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr hs]

theorem slice_indicator_integral' {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ℝ → W) {σ t : ℝ} (hσt : σ ≤ t) :
    ∫ s in Ioc 0 t, (Iio σ).indicator g s = ∫ s in Ioc 0 σ, g s := by
  rw [setIntegral_indicator measurableSet_Iio]
  have : Ioc 0 t ∩ Iio σ = Ioo 0 σ := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, -⟩, h1⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, h1.le.trans hσt⟩, h1⟩
  rw [this, integral_Ioc_eq_integral_Ioo]

/-- Fubini for the singular integrand `k(s, σ)` on the triangle `0 < s < σ < t`. -/
theorem fubini_triangle {k : ℝ → ℝ → ℝ} {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hcont : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) {q | q.1 < q.2})
    (hbd : ∀ s σ, s < σ → ‖k s σ‖ ≤ C * (σ - s) ^ (-(1 / 2 : ℝ))) :
    ∫ s in (0 : ℝ)..t, ∫ σ in s..t, k s σ = ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → ℝ,
      K = Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun q => k q.1 q.2) := ⟨_, rfl⟩
  have hKs : ∀ s σ, K (s, σ) = (Ioi s).indicator (k s) σ := by
    intro s σ
    simp only [hK, Set.indicator_apply, mem_setOf_eq, mem_Ioi]
  have hKσ : ∀ s σ, K (s, σ) = (Iio σ).indicator (fun s' => k s' σ) s := by
    intro s σ
    simp only [hK, Set.indicator_apply, mem_setOf_eq, mem_Iio]
  have hmeasS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hmeas : AEStronglyMeasurable K
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    rw [hK]
    exact (aestronglyMeasurable_indicator_iff hmeasS).mpr (hcont.aestronglyMeasurable hmeasS)
  have hslice_int : ∀ s ∈ Ioc (0 : ℝ) t, IntegrableOn (k s) (Ioc s t) := by
    intro s hs
    have hI : IntervalIntegrable (k s) volume s t := by
      refine intervalIntegrable_of_continuousOn_dom hs.2 ?_
        (g := fun σ => C * (σ - s) ^ (-(1 / 2 : ℝ)))
        ((intervalIntegrable_rpow_sub s t).const_mul C) (fun σ hσ => hbd s σ hσ.1)
      have h0 : ContinuousOn ((fun q : ℝ × ℝ => k q.1 q.2) ∘ fun σ : ℝ => (s, σ)) (Ioc s t) :=
        ContinuousOn.comp hcont (by fun_prop : Continuous (fun σ : ℝ => (s, σ))).continuousOn
          (fun σ hσ => hσ.1)
      exact h0
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp hI
  have hint : Integrable K
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
      have h1 : (fun σ => K (s, σ)) = (Ioi s).indicator (k s) := funext (hKs s)
      rw [h1, integrable_indicator_iff measurableSet_Ioi]
      show IntegrableOn (k s) (Ioi s) (volume.restrict (Ioc 0 t))
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
        sup_eq_right.mpr hs.1.le]
      exact hslice_int s hs
    · refine Integrable.mono' (g := fun _ => 2 * C * t ^ (1 / 2 : ℝ)) (integrable_const _)
        (hmeas.norm.integral_prod_right') ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
      have h1 : ∀ σ, ‖K (s, σ)‖ = (Ioi s).indicator (fun σ => ‖k s σ‖) σ := fun σ => by
        rw [hKs, norm_indicator_eq_indicator_norm]
      have h2 : ∫ σ in Ioc (0 : ℝ) t, ‖K (s, σ)‖ = ∫ σ in Ioc s t, ‖k s σ‖ := by
        simp_rw [h1]
        exact slice_indicator_integral _ hs.1.le
      show ‖∫ σ in Ioc (0 : ℝ) t, ‖K (s, σ)‖‖ ≤ 2 * C * t ^ (1 / 2 : ℝ)
      rw [h2, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))]
      have hgi : IntegrableOn (fun σ => C * (σ - s) ^ (-(1 / 2 : ℝ))) (Ioc s t) := by
        have := ((intervalIntegrable_rpow_sub s t).const_mul C)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp this
      calc ∫ σ in Ioc s t, ‖k s σ‖ ≤ ∫ σ in Ioc s t, C * (σ - s) ^ (-(1 / 2 : ℝ)) :=
            setIntegral_mono_on (hslice_int s hs).norm hgi measurableSet_Ioc
              (fun σ hσ => hbd s σ hσ.1)
        _ = C * (2 * (t - s) ^ (1 / 2 : ℝ)) := by
            rw [← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_const_mul,
              integral_sub_rpow_neg_half]
        _ ≤ 2 * C * t ^ (1 / 2 : ℝ) := by
            have : (t - s) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1]) (by norm_num)
            nlinarith
  have hswap := integral_integral_swap (f := fun s σ => K (s, σ)) hint
  calc ∫ s in (0 : ℝ)..t, ∫ σ in s..t, k s σ
      = ∫ s in Ioc (0 : ℝ) t, ∫ σ in Ioc (0 : ℝ) t, K (s, σ) := by
        rw [intervalIntegral.integral_of_le ht.le]
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
        show ∫ σ in s..t, k s σ = ∫ σ in Ioc (0 : ℝ) t, K (s, σ)
        simp_rw [hKs]
        rw [slice_indicator_integral _ hs.1.le, intervalIntegral.integral_of_le hs.2]
    _ = ∫ σ in Ioc (0 : ℝ) t, ∫ s in Ioc (0 : ℝ) t, K (s, σ) := hswap
    _ = ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ := by
        rw [intervalIntegral.integral_of_le ht.le]
        refine setIntegral_congr_fun measurableSet_Ioc (fun σ hσ => ?_)
        show ∫ s in Ioc (0 : ℝ) t, K (s, σ) = ∫ s in (0 : ℝ)..σ, k s σ
        simp_rw [hKσ]
        rw [slice_indicator_integral' _ hσ.2, intervalIntegral.integral_of_le hσ.1.le]

/-! ### The Laplacian of the Duhamel integral -/

theorem heatDuhamelBoundedLap_eq_integral {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 ≤ σ) :
    heatDuhamelBoundedLap ε f x σ = ∫ s in (0 : ℝ)..σ, heatLapKernel f x s (ε * (σ - s)) := by
  rcases hσ.eq_or_lt with rfl | hσ0
  · simp [heatDuhamelBoundedLap, heatDuhamelBoundedGrad]
  have hint : ∀ i : Fin n, IntervalIntegrable (fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy
        (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, σ * (1 - u))) z (ε * (σ * u))) x
        (EuclideanSpace.single i 1)) volume 0 1 := by
    intro i
    have := intervalIntegrable_grad_scaled hε (hf.dir_cont (EuclideanSpace.single i 1))
      (fun p => hf.dir_bound (EuclideanSpace.single i 1) p) x hσ0
    rw [intervalIntegrable_iff] at this ⊢
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).integrable_comp this
  have h1 : heatDuhamelBoundedLap ε f x σ = σ * ∑ i : Fin n, ∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun z => heatCauchy
        (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, σ * (1 - u))) z (ε * (σ * u))) x
        (EuclideanSpace.single i 1) := by
    unfold heatDuhamelBoundedLap heatDuhamelBoundedGrad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply
      (intervalIntegrable_grad_scaled hε (hf.dir_cont (EuclideanSpace.single i 1))
        (fun p => hf.dir_bound (EuclideanSpace.single i 1) p) x hσ0), smul_eq_mul]
  rw [h1, ← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  have := smul_integral_scaled (fun s => heatLapKernel f x s (ε * (σ - s))) σ
  rw [smul_eq_mul] at this
  rw [← this]
  congr 1
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  show ∑ i : Fin n, fderiv ℝ (fun z => heatCauchy
      (fun y => dirDeriv f (EuclideanSpace.single i 1) (y, σ * (1 - u))) z (ε * (σ * u))) x
      (EuclideanSpace.single i 1) = heatLapKernel f x (σ * (1 - u)) (ε * (σ - σ * (1 - u)))
  unfold heatLapKernel
  have h2 : ε * (σ - σ * (1 - u)) = ε * (σ * u) := by ring
  rw [h2]

theorem continuousOn_heatDuhamelBoundedLap_joint {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamelBoundedLap ε f p.1 p.2)
      (Set.univ ×ˢ Ioi 0) := by
  unfold heatDuhamelBoundedLap
  refine continuousOn_finsetSum _ fun i _ => ?_
  intro p hp
  have hp0 : 0 < p.2 := hp.2
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
    (continuousAt_heatDuhamelBoundedGrad hε (hf.dir_cont (EuclideanSpace.single i 1))
      (fun p => hf.dir_bound (EuclideanSpace.single i 1) p) hp0)).continuousWithinAt

theorem continuousOn_heatDuhamelBoundedLap_x {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun σ : ℝ => heatDuhamelBoundedLap ε f x σ) (Ioi 0) := by
  have h0 : ContinuousOn ((fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      heatDuhamelBoundedLap ε f p.1 p.2) ∘ fun σ : ℝ => (x, σ)) (Ioi 0) :=
    ContinuousOn.comp (continuousOn_heatDuhamelBoundedLap_joint hε hf)
      (by fun_prop : Continuous (fun σ : ℝ => (x, σ))).continuousOn (fun σ hσ => ⟨trivial, hσ⟩)
  exact h0

theorem norm_heatDuhamelBoundedLap_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {σ t : ℝ} (hσ : 0 < σ) (hσt : σ ≤ t) :
    ‖heatDuhamelBoundedLap ε f x σ‖ ≤ n * (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L) := by
  unfold heatDuhamelBoundedLap
  have hL := hf.nonneg_L
  calc _ ≤ ∑ i : Fin n, ‖heatDuhamelBoundedGrad ε (dirDeriv f (EuclideanSpace.single i 1)) x σ
        (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := norm_heatDuhamelBoundedGrad_le hε (hf.dir_cont (EuclideanSpace.single i 1))
          (fun p => hf.dir_bound (EuclideanSpace.single i 1) p) x hσ
        have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
        rw [h2, mul_one] at h1
        have h3 : √(σ / ε) ≤ √(t / ε) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσt hε.le)
        calc _ ≤ ‖heatDuhamelBoundedGrad ε (dirDeriv f (EuclideanSpace.single i 1)) x σ‖ *
              ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ _ := by
            rw [h2, mul_one]
            refine h1.trans ?_
            gcongr
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem intervalIntegrable_heatDuhamelBoundedLap {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun σ => heatDuhamelBoundedLap ε f x σ) volume 0 t := by
  refine intervalIntegrable_of_continuousOn_dom ht.le ?_
    (g := fun _ => n * (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L)) intervalIntegrable_const ?_
  · exact (continuousOn_heatDuhamelBoundedLap_x hε hf x).mono Ioc_subset_Ioi_self
  · intro σ hσ
    exact norm_heatDuhamelBoundedLap_le hε hf x hσ.1 hσ.2

theorem intervalIntegrable_duhamel_integrand {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s => heatCauchy (fun y => h (y, s)) x (ε * (t - s))) volume 0 t := by
  have hF : IntervalIntegrable (fun r => heatCauchy (fun y => h (y, t - r)) x (ε * r))
      volume 0 t := by
    refine intervalIntegrable_of_continuousOn_dom ht.le ?_ (g := fun _ => M)
      intervalIntegrable_const ?_
    · refine (continuousOn_heatCauchy_joint hh hM).comp
        (by fun_prop : Continuous (fun r : ℝ => (x, t - r, ε * r))).continuousOn ?_
      intro r hr
      show 0 < ε * r
      exact mul_pos hε hr.1
    · intro r hr
      have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, t - r)) :=
        hh.comp (continuous_id.prodMk continuous_const)
      exact heatCauchy_norm_le hg (fun y => hM _) x (mul_pos hε hr.1)
  have := (hF.comp_sub_left t).symm
  simpa using this

/-- Duhamel's integral is the time integral of `f + ε Δ v`. -/
theorem heatDuhamelBounded_eq_integral {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatDuhamelBounded ε f x t =
      ∫ σ in (0 : ℝ)..t, (f (x, σ) + ε * heatDuhamelBoundedLap ε f x σ) := by
  have hL := hf.nonneg_L
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ → ℝ, ∀ s σ, k s σ = heatLapKernel f x s (ε * (σ - s)) :=
    ⟨fun s σ => heatLapKernel f x s (ε * (σ - s)), fun _ _ => rfl⟩
  have hkc : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) {q | q.1 < q.2} :=
    (continuousOn_heatLapKernel_pair hε hf x).congr (fun q _ => hk q.1 q.2)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (n * (2 ^ ((n : ℝ) / 2) * L)) * ε ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hkb : ∀ s σ, s < σ → ‖k s σ‖ ≤ C * (σ - s) ^ (-(1 / 2 : ℝ)) := by
    intro s σ hsσ
    have hθ : 0 < ε * (σ - s) := mul_pos hε (sub_pos.mpr hsσ)
    rw [hk]
    refine (norm_heatLapKernel_le hf x s hθ).trans (le_of_eq ?_)
    rw [Real.mul_rpow hε.le (sub_pos.mpr hsσ).le, hC]
    ring
  have hint_G := intervalIntegrable_duhamel_integrand hε hf.cont hf.bound x ht
  have hint_f : IntervalIntegrable (fun s => f (x, s)) volume 0 t :=
    (hf.cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t
  have hdiff : ∫ s in (0 : ℝ)..t, (heatCauchy (fun y => f (y, s)) x (ε * (t - s)) - f (x, s)) =
      ε * ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ := by
    have h1 : ∫ s in (0 : ℝ)..t, (heatCauchy (fun y => f (y, s)) x (ε * (t - s)) - f (x, s)) =
        ∫ s in (0 : ℝ)..t, ε * ∫ σ in s..t, k s σ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton t).ae_notMem volume] with s hst hs
      rw [Set.uIoc_of_le ht.le] at hs
      have hlt : s < t := lt_of_le_of_ne hs.2 (fun h => hst (by simp [h]))
      have := heatCauchy_sub_eq_integral hε hf x hlt
      simp only [hk]
      exact this
    rw [h1, intervalIntegral.integral_const_mul, fubini_triangle ht hC0 hkc hkb]
  have hlap : ∫ σ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..σ, k s σ =
      ∫ σ in (0 : ℝ)..t, heatDuhamelBoundedLap ε f x σ := by
    refine intervalIntegral.integral_congr (fun σ hσ => ?_)
    rw [Set.uIcc_of_le ht.le] at hσ
    simp only [hk]
    exact (heatDuhamelBoundedLap_eq_integral hε hf x hσ.1).symm
  have hlapint := intervalIntegrable_heatDuhamelBoundedLap hε hf x ht
  rw [intervalIntegral.integral_add hint_f (hlapint.const_mul ε),
    intervalIntegral.integral_const_mul, ← hlap]
  have hsub := intervalIntegral.integral_sub hint_G hint_f
  unfold heatDuhamelBounded
  linarith [hsub, hdiff]

/-- Item 3: `v(x, ·)` is differentiable for `t > 0`, with `v_t = f + ε Δv`. -/
theorem hasDerivAt_heatDuhamelBounded_time {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => heatDuhamelBounded ε f x τ)
      (f (x, t) + ε * heatDuhamelBoundedLap ε f x t) t := by
  have hlapc := continuousOn_heatDuhamelBoundedLap_x hε hf x
  have hw : ContinuousOn (fun σ => f (x, σ) + ε * heatDuhamelBoundedLap ε f x σ) (Ioi 0) :=
    (hf.cont.comp (continuous_const.prodMk continuous_id)).continuousOn.add
      (continuousOn_const.mul hlapc)
  have hint : IntervalIntegrable (fun σ => f (x, σ) + ε * heatDuhamelBoundedLap ε f x σ)
      volume 0 t :=
    ((hf.cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t).add
      ((intervalIntegrable_heatDuhamelBoundedLap hε hf x ht).const_mul ε)
  have h1 := intervalIntegral.integral_hasDerivAt_right hint
    (hw.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hw.continuousAt (Ioi_mem_nhds ht))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact heatDuhamelBounded_eq_integral hε hf x hτ

/-- The Laplacian `∑ᵢ D²v (eᵢ, eᵢ)` is `heatDuhamelBoundedLap`. -/
theorem sum_fderiv_fderiv_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = heatDuhamelBoundedLap ε f x t := by
  unfold heatDuhamelBoundedLap
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fderiv_fderiv_heatDuhamelBounded_apply hε hf x ht _ _

/-- Item 3: `v_t - ε Δv = f` for `t > 0`. -/
theorem heatDuhamelBounded_pde {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatDuhamelBounded ε f x s) t -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f (x, t) := by
  rw [(hasDerivAt_heatDuhamelBounded_time hε hf x ht).deriv,
    sum_fderiv_fderiv_heatDuhamelBounded hε hf x ht]
  ring

end PDEBase.Parabolic
end
