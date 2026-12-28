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

/-!
# The Duhamel integral and its spatial derivatives

First part of `PDEBase.Parabolic.HeatDuhamelForcing`: the Duhamel integral `heatDuhamelBounded`,
heat kernel comparison and continuity lemmas, the spatial derivative and the forcing.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-- Duhamel's integral `v(x, t) = ∫₀ᵗ (S(t - s) f(·, s))(x) ds` for the semigroup
`S(τ) g = heatCauchy g · (ε τ)` of `ε Δ`. -/
def heatDuhamelBounded {n : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatCauchy (fun y => f (y, s)) x (ε * (t - s))

/-! ### Comparison of heat kernels at nearby times -/

/-- `Φ(w, θ) ≤ (θ₂ / θ₁)^{n/2} Φ(w, θ₂)` for `0 < θ₁ ≤ θ ≤ θ₂`. -/
theorem heatKernel_le_of_Icc {n : ℕ} {θ₁ θ θ₂ : ℝ} (h₁ : 0 < θ₁) (h1 : θ₁ ≤ θ) (h2 : θ ≤ θ₂)
    (w : EuclideanSpace ℝ (Fin n)) :
    heatKernel n w θ ≤ (θ₂ / θ₁) ^ ((n : ℝ) / 2) * heatKernel n w θ₂ := by
  have hθ : 0 < θ := h₁.trans_le h1
  have hθ₂ : 0 < θ₂ := hθ.trans_le h2
  have hn : -(n : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num)
  unfold heatKernel
  have e1 : (4 * π * θ) ^ (-(n : ℝ) / 2) ≤ (4 * π * θ₁) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hn
  have e2 : (4 * π * θ₁) ^ (-(n : ℝ) / 2) =
      (θ₂ / θ₁) ^ ((n : ℝ) / 2) * (4 * π * θ₂) ^ (-(n : ℝ) / 2) := by
    have h4 : 4 * π * θ₁ = (θ₁ / θ₂) * (4 * π * θ₂) := by field_simp
    rw [h4, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (div_nonneg h₁.le hθ₂.le),
      ← Real.inv_rpow (div_nonneg h₁.le hθ₂.le), inv_div]
  have e3 : rexp (-‖w‖ ^ 2 / (4 * θ)) ≤ rexp (-‖w‖ ^ 2 / (4 * θ₂)) := by
    refine Real.exp_le_exp.mpr ?_
    have : ‖w‖ ^ 2 / (4 * θ₂) ≤ ‖w‖ ^ 2 / (4 * θ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [neg_div, neg_div]
    exact neg_le_neg this
  calc (4 * π * θ) ^ (-(n : ℝ) / 2) * rexp (-‖w‖ ^ 2 / (4 * θ))
      ≤ (4 * π * θ₁) ^ (-(n : ℝ) / 2) * rexp (-‖w‖ ^ 2 / (4 * θ₂)) :=
        mul_le_mul e1 e3 (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    _ = (θ₂ / θ₁) ^ ((n : ℝ) / 2) *
        ((4 * π * θ₂) ^ (-(n : ℝ) / 2) * rexp (-‖w‖ ^ 2 / (4 * θ₂))) := by rw [e2]; ring

/-! ### Joint continuity of convolutions with a kernel -/

/-- Joint continuity in `(x, s, θ)`, for `θ > 0`, of `∫ h(y, s) • K(x - y, θ) dy` when
`‖K(·, θ)‖` is dominated by a multiple of `Φ(·, σ)` locally uniformly in `θ`. -/
theorem continuousAt_conv_kernel {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    {K : EuclideanSpace ℝ (Fin n) → ℝ → W}
    (hKc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K p.1 p.2) {p | 0 < p.2})
    (hKb : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ ≤ θ₂ → ∃ C σ : ℝ, 0 < σ ∧
      ∀ (w : EuclideanSpace ℝ (Fin n)) (θ : ℝ), θ₁ ≤ θ → θ ≤ θ₂ → ‖K w θ‖ ≤ C * heatKernel n w σ)
    {q₀ : EuclideanSpace ℝ (Fin n) × ℝ × ℝ} (hq₀ : 0 < q₀.2.2) :
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ =>
      ∫ y : EuclideanSpace ℝ (Fin n), h (y, q.2.1) • K (q.1 - y) q.2.2) q₀ := by
  obtain ⟨C, σ, hσ, hCσ⟩ := hKb (q₀.2.2 / 2) (2 * q₀.2.2) (by positivity) (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hC0 : 0 ≤ C := by
    have h1 := hCσ 0 (q₀.2.2 / 2) le_rfl (by linarith)
    have h2 := heatKernel_pos (0 : EuclideanSpace ℝ (Fin n)) hσ
    by_contra hneg
    have hneg' : C < 0 := not_le.mp hneg
    nlinarith [norm_nonneg (K 0 (q₀.2.2 / 2))]
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hKy : ∀ (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ), 0 < θ →
      Continuous (fun y : EuclideanSpace ℝ (Fin n) => K (x - y) θ) := by
    intro x θ hθ
    have := hKc.comp_continuous (f := fun y : EuclideanSpace ℝ (Fin n) => (x - y, θ))
      (by fun_prop) (fun y => hθ)
    exact this
  have hpos : ∀ᶠ q in 𝓝 q₀, 0 < q.2.2 :=
    continuousAt_const.eventually_lt (continuous_snd.comp continuous_snd).continuousAt hq₀
  have hnb1 : ∀ᶠ q in 𝓝 q₀, ‖q.1 - q₀.1‖ < 1 := by
    have : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => ‖q.1 - q₀.1‖) q₀ := by
      fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  have hnb2 : ∀ᶠ q in 𝓝 q₀, q₀.2.2 / 2 < q.2.2 := by
    have : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => q.2.2) q₀ := by fun_prop
    exact continuousAt_const.eventually_lt this (by linarith)
  have hnb3 : ∀ᶠ q in 𝓝 q₀, q.2.2 < 2 * q₀.2.2 := by
    have : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => q.2.2) q₀ := by fun_prop
    exact this.eventually_lt continuousAt_const (by linarith)
  set A : ℝ := M * C * (2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * σ))) with hA
  refine continuousAt_of_dominated (bound := fun y => A * heatKernel n (q₀.1 - y) (2 * σ))
    ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with q hq
    exact (((hh.comp (continuous_id.prodMk continuous_const)).smul
      (hKy q.1 q.2.2 hq))).aestronglyMeasurable
  · filter_upwards [hpos, hnb1, hnb2, hnb3] with q hq h1 h2 h3
    refine Eventually.of_forall fun y => ?_
    have hK := hCσ (q.1 - y) q.2.2 h2.le h3.le
    have htri : ‖q₀.1 - y‖ ≤ ‖q.1 - y‖ + 1 := by
      have e : q₀.1 - y = (q.1 - y) - (q.1 - q₀.1) := by abel
      calc ‖q₀.1 - y‖ = ‖(q.1 - y) - (q.1 - q₀.1)‖ := by rw [e]
        _ ≤ ‖q.1 - y‖ + ‖q.1 - q₀.1‖ := norm_sub_le _ _
        _ ≤ ‖q.1 - y‖ + 1 := by linarith
    have hΦ := heatKernel_le_shift hσ htri
    rw [norm_smul]
    calc ‖h (y, q.2.1)‖ * ‖K (q.1 - y) q.2.2‖
        ≤ M * (C * heatKernel n (q.1 - y) σ) :=
          mul_le_mul (hM _) hK (norm_nonneg _) hM0
      _ ≤ M * (C * (2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * σ)) * heatKernel n (q₀.1 - y) (2 * σ))) := by
          gcongr
      _ = A * heatKernel n (q₀.1 - y) (2 * σ) := by rw [hA]; ring
  · exact (integrable_heatKernel_sub (by positivity : 0 < 2 * σ) q₀.1).const_mul A
  · refine Eventually.of_forall fun y => ?_
    have hg : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => K p.1 p.2)
        (q₀.1 - y, q₀.2.2) := hKc.continuousAt (hopen.mem_nhds hq₀)
    have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => h (y, q.2.1)) q₀ :=
      (hh.comp (continuous_const.prodMk (continuous_fst.comp continuous_snd))).continuousAt
    have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => K (q.1 - y) q.2.2) q₀ :=
      ContinuousAt.comp (f := fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ => (q.1 - y, q.2.2)) hg
        (by fun_prop)
    exact h1.smul h2

/-- Continuity of `(x, s, θ) ↦ S_θ h(·, s) (x)` for `θ > 0`. -/
theorem continuousOn_heatCauchy_joint {n : ℕ} {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ =>
      heatCauchy (fun y => h (y, q.2.1)) q.1 q.2.2) {q | 0 < q.2.2} := by
  intro q hq
  have hKc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2)
      {p | 0 < p.2} := heatKernel_contDiffOn.continuousOn
  have hKb : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ ≤ θ₂ → ∃ C σ : ℝ, 0 < σ ∧
      ∀ (w : EuclideanSpace ℝ (Fin n)) (θ : ℝ), θ₁ ≤ θ → θ ≤ θ₂ →
        ‖heatKernel n w θ‖ ≤ C * heatKernel n w σ := by
    intro θ₁ θ₂ h₁ h₁₂
    refine ⟨(θ₂ / θ₁) ^ ((n : ℝ) / 2), θ₂, h₁.trans_le h₁₂, fun w θ h1 h2 => ?_⟩
    rw [Real.norm_of_nonneg (heatKernel_nonneg w (h₁.trans_le h1))]
    exact heatKernel_le_of_Icc h₁ h1 h2 w
  have := continuousAt_conv_kernel (W := ℝ) hh hM (K := fun w θ => heatKernel n w θ) hKc hKb
    (q₀ := q) hq
  have hfun : (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ =>
      heatCauchy (fun y => h (y, q.2.1)) q.1 q.2.2) =
      fun q => ∫ y : EuclideanSpace ℝ (Fin n), h (y, q.2.1) • heatKernel n (q.1 - y) q.2.2 := by
    funext q
    unfold heatCauchy
    congr 1
    funext y
    rw [smul_eq_mul, mul_comm]
  rw [hfun]
  exact this.continuousWithinAt

/-- The spatial derivative of `S_θ h(·, s)` is jointly continuous in `(x, s, θ)` for `θ > 0`. -/
theorem continuousOn_fderiv_heatCauchy_joint {n : ℕ} {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, q.2.1)) z q.2.2) q.1) {q | 0 < q.2.2} := by
  intro q hq
  have hΦc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2)
      {p | 0 < p.2} := heatKernel_contDiffOn.continuousOn
  have hKc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => heatKernel n y p.2) p.1) {p | 0 < p.2} := by
    have hexp : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        (-(heatKernel n p.1 p.2 / (2 * p.2))) • innerSL ℝ p.1) {p | 0 < p.2} := by
      have hs : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          -(heatKernel n p.1 p.2 / (2 * p.2))) {p | 0 < p.2} := by
        refine (hΦc.div (continuousOn_const.mul continuous_snd.continuousOn) ?_).neg
        intro p hp
        have : 0 < p.2 := hp
        show (2 : ℝ) * p.2 ≠ 0
        positivity
      exact hs.smul ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp
        (continuous_fst : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1)).continuousOn
    refine hexp.congr ?_
    intro p hp
    exact (hasFDerivAt_heatKernel p.1 hp).fderiv
  have hKb : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ ≤ θ₂ → ∃ C σ : ℝ, 0 < σ ∧
      ∀ (w : EuclideanSpace ℝ (Fin n)) (θ : ℝ), θ₁ ≤ θ → θ ≤ θ₂ →
        ‖fderiv ℝ (fun y => heatKernel n y θ) w‖ ≤ C * heatKernel n w σ := by
    intro θ₁ θ₂ h₁ h₁₂
    refine ⟨2 ^ ((n : ℝ) / 2) / √θ₁ * (θ₂ / θ₁) ^ ((n : ℝ) / 2), 2 * θ₂,
      by linarith, fun w θ h1 h2 => ?_⟩
    have hθ : 0 < θ := h₁.trans_le h1
    have hb := norm_fderiv_heatKernel_le w hθ
    have hc := heatKernel_le_of_Icc (n := n) (by linarith : 0 < 2 * θ₁) (by linarith : 2 * θ₁ ≤ 2 *
        θ)
      (by linarith : 2 * θ ≤ 2 * θ₂) w
    have hdiv : 2 * θ₂ / (2 * θ₁) = θ₂ / θ₁ := mul_div_mul_left _ _ two_ne_zero
    rw [hdiv] at hc
    have hs1 : √θ₁ ≤ √θ := Real.sqrt_le_sqrt h1
    have hsp : 0 < √θ₁ := Real.sqrt_pos.mpr h₁
    calc ‖fderiv ℝ (fun y => heatKernel n y θ) w‖
        ≤ 2 ^ ((n : ℝ) / 2) / √θ * heatKernel n w (2 * θ) := hb
      _ ≤ 2 ^ ((n : ℝ) / 2) / √θ₁ * ((θ₂ / θ₁) ^ ((n : ℝ) / 2) * heatKernel n w (2 * θ₂)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hsp hs1) hc
            (heatKernel_nonneg w (by linarith)) (by positivity)
      _ = _ := by ring
  have hat := continuousAt_conv_kernel (W := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) hh hM
    (K := fun w θ => fderiv ℝ (fun y => heatKernel n y θ) w) hKc hKb (q₀ := q) hq
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  refine hat.continuousWithinAt.congr (fun q' hq' => ?_) ?_
  · have hq'' : 0 < q'.2.2 := hq'
    have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, q'.2.1)) :=
      hh.comp (continuous_id.prodMk continuous_const)
    exact ((hasFDerivAt_heatCauchy_of_memLp (p := ⊤) le_top
      (memLp_top_of_bounded hg (fun y => hM _)) q'.1 hq'').2).fderiv
  · have hq'' : 0 < q.2.2 := hq
    have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, q.2.1)) :=
      hh.comp (continuous_id.prodMk continuous_const)
    exact ((hasFDerivAt_heatCauchy_of_memLp (p := ⊤) le_top
      (memLp_top_of_bounded hg (fun y => hM _)) q.1 hq'').2).fderiv

/-! ### Continuity of scaled time integrals -/

/-- Continuity of `p = (x, t) ↦ ∫₀¹ Q(x, t (1 - u), ε t u) du` at `t > 0` when `Q` is continuous
for `θ > 0` and `‖Q(x, s, θ)‖ ≤ c θ^{-a}` with `0 ≤ a < 1`. -/
theorem continuousAt_scaled_integral {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ → W}
    (hQc : ContinuousOn Q {q | 0 < q.2.2}) {c a ε : ℝ} (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hε : 0 < ε) (hQb : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ, 0 < q.2.2 →
      ‖Q q‖ ≤ c * q.2.2 ^ (-a))
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      ∫ u in (0 : ℝ)..1, Q (p.1, p.2 * (1 - u), ε * (p.2 * u))) p₀ := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hpos : ∀ᶠ p in 𝓝 p₀, p₀.2 / 2 < p.2 :=
    continuousAt_const.eventually_lt continuous_snd.continuousAt (by linarith)
  have huIoc : ∀ u ∈ Ι (0 : ℝ) 1, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact hu
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun u => c * ((ε * (p₀.2 / 2)) ^ (-a) * u ^ (-a))) ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with p hp
    have hp0 : 0 < p.2 := by linarith
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine hQc.comp (by fun_prop : Continuous (fun u : ℝ =>
      (p.1, p.2 * (1 - u), ε * (p.2 * u)))).continuousOn ?_
    intro u hu
    obtain ⟨hu0, -⟩ := huIoc u hu
    show 0 < ε * (p.2 * u)
    positivity
  · filter_upwards [hpos] with p hp
    have hp0 : 0 < p.2 := by linarith
    refine Eventually.of_forall fun u hu => ?_
    obtain ⟨hu0, -⟩ := huIoc u hu
    have hθ : 0 < ε * (p.2 * u) := by positivity
    refine (hQb _ hθ).trans ?_
    have h1 : (ε * (p.2 * u)) ^ (-a) = (ε * p.2) ^ (-a) * u ^ (-a) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) hu0.le]
    have h2 : (ε * p.2) ^ (-a) ≤ (ε * (p₀.2 / 2)) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    show c * (ε * (p.2 * u)) ^ (-a) ≤ c * ((ε * (p₀.2 / 2)) ^ (-a) * u ^ (-a))
    rw [h1]
    gcongr
  · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < -a)).const_mul _).const_mul c
  · refine Eventually.of_forall fun u hu => ?_
    obtain ⟨hu0, -⟩ := huIoc u hu
    have hg : ContinuousAt Q (p₀.1, p₀.2 * (1 - u), ε * (p₀.2 * u)) :=
      hQc.continuousAt (hopen.mem_nhds (by show 0 < ε * (p₀.2 * u); positivity))
    exact ContinuousAt.comp (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      (p.1, p.2 * (1 - u), ε * (p.2 * u))) hg (by fun_prop)

/-! ### The Duhamel integral as a scaled integral -/

theorem heatDuhamelBounded_eq {n : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatDuhamelBounded ε f x t =
      t * ∫ u in (0 : ℝ)..1, heatCauchy (fun y => f (y, t * (1 - u))) x (ε * (t * u)) := by
  unfold heatDuhamelBounded
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  set F : ℝ → ℝ := fun r => heatCauchy (fun y => f (y, t - r)) x (ε * r) with hF
  have h1 : ∫ s in (0 : ℝ)..t, heatCauchy (fun y => f (y, s)) x (ε * (t - s)) =
      ∫ r in (0 : ℝ)..t, F r := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) F t
    simp only [sub_self, sub_zero, hF, sub_sub_cancel] at this
    exact this
  have h2 : ∫ u in (0 : ℝ)..1, F (t * u) = t⁻¹ * ∫ r in (0 : ℝ)..t, F r := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F ht
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    exact this
  have h3 : (fun u : ℝ => heatCauchy (fun y => f (y, t * (1 - u))) x (ε * (t * u))) =
      fun u => F (t * u) := by
    funext u
    simp only [hF]
    rw [mul_sub, mul_one]
  rw [h3, h2, h1, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- `|v(x, t)| ≤ t sup |f|`. -/
theorem norm_heatDuhamelBounded_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ‖heatDuhamelBounded ε h x t‖ ≤ t * M := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [heatDuhamelBounded]
  rw [heatDuhamelBounded_eq, norm_mul, Real.norm_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun u => heatCauchy (fun y => h (y, t * (1 - u))) x (ε * (t * u))) (by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hθ : 0 < ε * (t * u) := by have := hu.1; positivity
      have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, t * (1 - u))) :=
        hh.comp (continuous_id.prodMk continuous_const)
      exact heatCauchy_norm_le hg (fun y => hM _) x hθ)
  simpa using this

/-- Continuity of the Duhamel integral at a point with `t > 0`. -/
theorem continuousAt_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamelBounded ε h p.1 p.2) p₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hI := continuousAt_scaled_integral (c := M) (a := 0) (ε := ε)
    (Q := fun q => heatCauchy (fun y => h (y, q.2.1)) q.1 q.2.2)
    (continuousOn_heatCauchy_joint hh hM) hM0 le_rfl zero_lt_one hε (fun q hq => by
      have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, q.2.1)) :=
        hh.comp (continuous_id.prodMk continuous_const)
      simpa using heatCauchy_norm_le hg (fun y => hM _) q.1 hq) hp₀
  have := continuous_snd.continuousAt.mul hI
  refine this.congr (Eventually.of_forall fun p => ?_)
  exact (heatDuhamelBounded_eq ε h p.1 p.2).symm

/-- Item 1: the Duhamel integral is continuous on `ℝⁿ × [0, ∞)`. -/
theorem continuousOn_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamelBounded ε h p.1 p.2)
      (Set.univ ×ˢ Ici 0) := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
  rcases (show (0 : ℝ) ≤ t₀ from ht₀).eq_or_lt with h0 | h0
  · subst h0
    have hv0 : heatDuhamelBounded ε h x₀ 0 = 0 := by simp [heatDuhamelBounded]
    show Tendsto _ _ (𝓝 (heatDuhamelBounded ε h x₀ 0))
    rw [hv0]
    refine squeeze_zero_norm' (a := fun q : EuclideanSpace ℝ (Fin n) × ℝ => q.2 * M) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact norm_heatDuhamelBounded_le hε hh hM q.1 hq.2
    · have : Tendsto (fun q : EuclideanSpace ℝ (Fin n) × ℝ => q.2 * M) (𝓝 (x₀, (0 : ℝ)))
          (𝓝 ((0 : ℝ) * M)) := (continuous_snd.mul continuous_const).tendsto _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  · exact (continuousAt_heatDuhamelBounded hε hh hM (p₀ := (x₀, t₀)) h0).continuousWithinAt

/-! ### The spatial derivative of the Duhamel integral -/

/-- The spatial gradient of `heatDuhamelBounded ε h · t`, as the integral of the gradients of the
semigroup. It is written as an integral over `u ∈ (0, 1)` with `s = t (1 - u)`. -/
def heatDuhamelBoundedGrad {n : ℕ} (ε : ℝ) (h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  t • ∫ u in (0 : ℝ)..1,
    fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x

theorem sqrt_inv_eq_rpow {θ : ℝ} (hθ : 0 < θ) : (√θ)⁻¹ = θ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hθ.le, Real.sqrt_eq_rpow]

theorem rpow_scale {ε t u : ℝ} (hεt : 0 < ε * t) (hu : 0 < u) (a : ℝ) :
    (ε * (t * u)) ^ a = (ε * t) ^ a * u ^ a := by
  rw [← mul_assoc, Real.mul_rpow hεt.le hu.le]

theorem intervalIntegrable_of_continuousOn_dom {W : Type*} [NormedAddCommGroup W] {f : ℝ → W}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Ioc a b)) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ u ∈ Ioc a b, ‖f u‖ ≤ g u) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  exact hg.mono' (hf.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hfg))

theorem norm_fderiv_heatCauchy_le {n : ℕ} {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ‖fderiv ℝ (fun z => heatCauchy (fun y => h (y, s)) z θ) x‖ ≤
      (2 ^ ((n : ℝ) / 2) * M) * θ ^ (-(1 / 2 : ℝ)) := by
  have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, s)) :=
    hh.comp (continuous_id.prodMk continuous_const)
  have := (heatCauchy_fderiv_norm_le hg (fun y => hM _) x hθ).2
  rw [← sqrt_inv_eq_rpow hθ]
  calc _ ≤ 2 ^ ((n : ℝ) / 2) / √θ * M := this
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The integrand of `heatDuhamelBoundedGrad` is interval integrable on `(0, 1)`. -/
theorem intervalIntegrable_grad_scaled {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
      volume 0 1 := by
  have hεt : 0 < ε * t := mul_pos hε ht
  refine intervalIntegrable_of_continuousOn_dom (zero_le_one) ?_
    (g := fun u => (2 ^ ((n : ℝ) / 2) * M) * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
    (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _).const_mul _) ?_
  · refine (continuousOn_fderiv_heatCauchy_joint hh hM).comp
      (by fun_prop : Continuous (fun u : ℝ => (x, t * (1 - u), ε * (t * u)))).continuousOn ?_
    intro u hu
    show 0 < ε * (t * u)
    have := hu.1
    positivity
  · intro u hu
    have hu0 := hu.1
    have hθ : 0 < ε * (t * u) := by positivity
    refine (norm_fderiv_heatCauchy_le hh hM x _ hθ).trans ?_
    rw [rpow_scale hεt hu0]

theorem integral_rpow_neg_half : ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

theorem t_mul_inv_sqrt {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    t * ((ε * t) ^ (-(1 / 2 : ℝ))) = √(t / ε) := by
  have hεt : 0 < ε * t := mul_pos hε ht
  rw [← sqrt_inv_eq_rpow hεt, show t / ε = t ^ 2 / (ε * t) by field_simp,
    Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, div_eq_mul_inv]

/-- The Duhamel integral is differentiable in `x` for `t > 0`, with the gradient
`heatDuhamelBoundedGrad`, and `‖D v‖ ≤ 2 c₁ (t / ε)^{1/2} sup |h|`, `c₁ = 2^{n/2}`. -/
theorem hasFDerivAt_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun z => heatDuhamelBounded ε h z t) (heatDuhamelBoundedGrad ε h x₀ t) x₀ := by
  have hεt : 0 < ε * t := mul_pos hε ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hIoc : ∀ u ∈ Ι (0 : ℝ) 1, 0 < u := fun u hu => by
    rw [Set.uIoc_of_le zero_le_one] at hu; exact hu.1
  have hfun : (fun z => heatDuhamelBounded ε h z t) =
      fun z => t * ∫ u in (0 : ℝ)..1, heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u)) :=
    funext fun z => heatDuhamelBounded_eq ε h z t
  rw [hfun]
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := 0) (b := 1) (s := univ)
    (F := fun z u => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u)))
    (F' := fun z u => fderiv ℝ (fun w => heatCauchy (fun y => h (y, t * (1 - u))) w
      (ε * (t * u))) z)
    (x₀ := x₀) (bound := fun u => (2 ^ ((n : ℝ) / 2) * M) *
      ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)))) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).const_mul
          t
  · refine Eventually.of_forall fun z => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine (continuousOn_heatCauchy_joint hh hM).comp
      (by fun_prop : Continuous (fun u : ℝ => (z, t * (1 - u), ε * (t * u)))).continuousOn ?_
    intro u hu
    show 0 < ε * (t * u)
    have := hIoc u hu
    positivity
  · refine intervalIntegrable_of_continuousOn_dom zero_le_one ?_ (g := fun _ => M)
      intervalIntegrable_const ?_
    · refine (continuousOn_heatCauchy_joint hh hM).comp
        (by fun_prop : Continuous (fun u : ℝ => (x₀, t * (1 - u), ε * (t * u)))).continuousOn ?_
      intro u hu
      show 0 < ε * (t * u)
      have := hu.1
      positivity
    · intro u hu
      have hθ : 0 < ε * (t * u) := by have := hu.1; positivity
      have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, t * (1 - u))) :=
        hh.comp (continuous_id.prodMk continuous_const)
      exact heatCauchy_norm_le hg (fun y => hM _) x₀ hθ
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine (continuousOn_fderiv_heatCauchy_joint hh hM).comp
      (by fun_prop : Continuous (fun u : ℝ => (x₀, t * (1 - u), ε * (t * u)))).continuousOn ?_
    intro u hu
    show 0 < ε * (t * u)
    have := hIoc u hu
    positivity
  · refine Eventually.of_forall fun u hu z _ => ?_
    have hu0 := hIoc u hu
    have hθ : 0 < ε * (t * u) := by positivity
    refine (norm_fderiv_heatCauchy_le hh hM z _ hθ).trans ?_
    rw [rpow_scale hεt hu0]
  · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _).const_mul _
  · refine Eventually.of_forall fun u hu z _ => ?_
    have hu0 := hIoc u hu
    have hθ : 0 < ε * (t * u) := by positivity
    have hg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => h (y, t * (1 - u))) :=
      hh.comp (continuous_id.prodMk continuous_const)
    exact (heatCauchy_fderiv_norm_le hg (fun y => hM _) z hθ).1.hasFDerivAt

/-- `‖D v(·, t)‖ ≤ 2 c₁ (t / ε)^{1/2} sup |h|`. -/
theorem norm_heatDuhamelBoundedGrad_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖heatDuhamelBoundedGrad ε h x t‖ ≤ 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M := by
  have hεt : 0 < ε * t := mul_pos hε ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (μ := volume)
    (f := fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
    (g := fun u => (2 ^ ((n : ℝ) / 2) * M) * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
    zero_le_one (by
      refine Eventually.of_forall fun u hu => ?_
      have hu0 := hu.1
      have hθ : 0 < ε * (t * u) := by positivity
      refine (norm_fderiv_heatCauchy_le hh hM x _ hθ).trans ?_
      rw [rpow_scale hεt hu0])
    (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _).const_mul _)
  have hint : ∫ u in (0 : ℝ)..1,
      (2 ^ ((n : ℝ) / 2) * M) * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) =
      (2 ^ ((n : ℝ) / 2) * M) * ((ε * t) ^ (-(1 / 2 : ℝ)) * 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow_neg_half]
  unfold heatDuhamelBoundedGrad
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  calc t * ‖∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x‖
      ≤ t * ((2 ^ ((n : ℝ) / 2) * M) * ((ε * t) ^ (-(1 / 2 : ℝ)) * 2)) := by
        rw [← hint]; exact mul_le_mul_of_nonneg_left hle ht.le
    _ = 2 * 2 ^ ((n : ℝ) / 2) * (t * (ε * t) ^ (-(1 / 2 : ℝ))) * M := by ring
    _ = 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M := by rw [t_mul_inv_sqrt hε ht]

/-- Continuity of the gradient in `(x, t)` for `t > 0`. -/
theorem continuousAt_heatDuhamelBoundedGrad {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ p, ‖h p‖ ≤ M)
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      heatDuhamelBoundedGrad ε h p.1 p.2) p₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hI := continuousAt_scaled_integral (c := 2 ^ ((n : ℝ) / 2) * M) (a := 1 / 2) (ε := ε)
    (Q := fun q => fderiv ℝ (fun z => heatCauchy (fun y => h (y, q.2.1)) z q.2.2) q.1)
    (continuousOn_fderiv_heatCauchy_joint hh hM) (by positivity) (by norm_num) (by norm_num) hε
    (fun q hq => norm_fderiv_heatCauchy_le hh hM q.1 q.2.1 hq) hp₀
  exact continuous_snd.continuousAt.smul hI

/-! ### The forcing -/

/-- The hypotheses on the forcing: continuous and bounded by `M`, `C¹` in `x`, with `D_x f`
continuous and bounded by `L`. -/
structure IsDuhamelForcing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M L : ℝ) : Prop where
  cont : Continuous f
  bound : ∀ p, ‖f p‖ ≤ M
  smooth : ∀ s, ContDiff ℝ 1 (fun y => f (y, s))
  dcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fderiv ℝ (fun y => f (y, p.2)) p.1)
  dbound : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, ‖fderiv ℝ (fun y => f (y, p.2)) p.1‖ ≤ L

/-- The directional derivative `D_x f · e` of a forcing, as a function of `(y, s)`. -/
def dirDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  fun p => fderiv ℝ (fun y => f (y, p.2)) p.1 e

theorem IsDuhamelForcing.dir_cont {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) (e : EuclideanSpace ℝ (Fin n)) : Continuous (dirDeriv f e) :=
  hf.dcont.clm_apply continuous_const

theorem IsDuhamelForcing.dir_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) (e : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) × ℝ)
        :
    ‖dirDeriv f e p‖ ≤ L * ‖e‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hf.dbound p) (norm_nonneg e))

theorem IsDuhamelForcing.nonneg_L {n : ℕ} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) : 0 ≤ L :=
  (norm_nonneg _).trans (hf.dbound 0)

/-- `D S(τ) g = S(τ) D g`, integrated in time: the gradient of the Duhamel integral applied to
`e` is the Duhamel integral of the forcing `D_x f · e`. -/
theorem heatDuhamelBoundedGrad_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (e : EuclideanSpace ℝ (Fin n)) :
    heatDuhamelBoundedGrad ε f x t e = heatDuhamelBounded ε (dirDeriv f e) x t := by
  unfold heatDuhamelBoundedGrad
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply
    (intervalIntegrable_grad_scaled hε hf.cont hf.bound x ht), heatDuhamelBounded_eq,
    smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  have hu0 : 0 < u := by rw [Set.uIoc_of_le zero_le_one] at hu; exact hu.1
  have hθ : 0 < ε * (t * u) := by positivity
  exact (fderiv_heatCauchy_eq (hf.smooth _) (fun y => hf.bound _)
    (fun y => hf.dbound (y, t * (1 - u))) x hθ).2.1 e

theorem hasFDerivAt_heatDuhamelBounded_forcing {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (e : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z => heatDuhamelBounded ε f z t) x e = heatDuhamelBounded ε (dirDeriv f e) x t :=
        by
  rw [(hasFDerivAt_heatDuhamelBounded hε hf.cont hf.bound x ht).fderiv,
    heatDuhamelBoundedGrad_apply hε hf x ht]

theorem fderiv_apply_aux {n : ℕ} {F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F' x) (e e' : EuclideanSpace ℝ (Fin n))
        :
    fderiv ℝ F' x e' e = fderiv ℝ (fun z => F' z e) x e' := by
  rw [(hF.hasFDerivAt.clm_apply (hasFDerivAt_const e x)).fderiv]
  simp

/-- The Duhamel integral is `C²` in `x` for `t > 0`. -/
theorem contDiff_two_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun x => heatDuhamelBounded ε f x t) := by
  have hdiff : Differentiable ℝ (fun x => heatDuhamelBounded ε f x t) := fun x =>
    (hasFDerivAt_heatDuhamelBounded hε hf.cont hf.bound x ht).differentiableAt
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  rw [contDiff_clm_apply_iff]
  intro e
  have hfun : (fun z => fderiv ℝ (fun w => heatDuhamelBounded ε f w t) z e) =
      fun z => heatDuhamelBounded ε (dirDeriv f e) z t :=
    funext fun z => hasFDerivAt_heatDuhamelBounded_forcing hε hf z ht e
  rw [hfun, contDiff_one_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_heatDuhamelBounded hε (hf.dir_cont e)
    (fun p => hf.dir_bound e p) z ht).differentiableAt, ?_⟩
  have hfun2 : fderiv ℝ (fun z => heatDuhamelBounded ε (dirDeriv f e) z t) =
      fun z => heatDuhamelBoundedGrad ε (dirDeriv f e) z t :=
    funext fun z => (hasFDerivAt_heatDuhamelBounded hε (hf.dir_cont e)
      (fun p => hf.dir_bound e p) z ht).fderiv
  rw [hfun2, continuous_iff_continuousAt]
  intro z
  exact (continuousAt_heatDuhamelBoundedGrad hε (hf.dir_cont e) (fun p => hf.dir_bound e p)
    (p₀ := (z, t)) ht).comp (f := fun z : EuclideanSpace ℝ (Fin n) => (z, t))
    (by fun_prop)

/-- The second derivatives of the Duhamel integral are the gradients of the Duhamel integrals of
`D_x f · e`. -/
theorem fderiv_fderiv_heatDuhamelBounded_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (e e' : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) x e' e =
      heatDuhamelBoundedGrad ε (dirDeriv f e) x t e' := by
  have hc2 := contDiff_two_heatDuhamelBounded hε hf ht
  have hG : ContDiff ℝ 1 (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) :=
    hc2.fderiv_right (by norm_num)
  rw [fderiv_apply_aux (hG.differentiable (by norm_num) x) e e']
  have hfun : (fun z => fderiv ℝ (fun w => heatDuhamelBounded ε f w t) z e) =
      fun z => heatDuhamelBounded ε (dirDeriv f e) z t :=
    funext fun z => hasFDerivAt_heatDuhamelBounded_forcing hε hf z ht e
  rw [hfun, (hasFDerivAt_heatDuhamelBounded hε (hf.dir_cont e)
    (fun p => hf.dir_bound e p) x ht).fderiv]

/-- Item 2, first derivative: `‖D v(·, t)‖ ≤ 2 c₁ (t / ε)^{1/2} sup |f|`. -/
theorem norm_fderiv_heatDuhamelBounded_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun z => heatDuhamelBounded ε f z t) x‖ ≤ 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M := by
  rw [(hasFDerivAt_heatDuhamelBounded hε hf.cont hf.bound x ht).fderiv]
  exact norm_heatDuhamelBoundedGrad_le hε hf.cont hf.bound x ht

/-- Item 2, second derivative: `‖D² v(·, t)‖ ≤ 2 c₁ (t / ε)^{1/2} sup |D_x f|`. -/
theorem norm_fderiv_fderiv_heatDuhamelBounded_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε f z t)) x‖ ≤
      2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L := by
  have hL := hf.nonneg_L
  have hK : 0 ≤ 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e' => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [fderiv_fderiv_heatDuhamelBounded_apply hε hf x ht e e']
  have h1 := norm_heatDuhamelBoundedGrad_le hε (hf.dir_cont e) (fun p => hf.dir_bound e p) x ht
  calc ‖heatDuhamelBoundedGrad ε (dirDeriv f e) x t e'‖
      ≤ ‖heatDuhamelBoundedGrad ε (dirDeriv f e) x t‖ * ‖e'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (L * ‖e‖)) * ‖e'‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- Item 2: continuity of the first derivatives in `(x, t)` on `ℝⁿ × (0, ∞)`. -/
theorem continuousOn_fderiv_apply_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (e : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => heatDuhamelBounded ε f y p.2) p.1 e) (Set.univ ×ˢ Ioi 0) := by
  refine ((continuousOn_heatDuhamelBounded hε (hf.dir_cont e) (fun p => hf.dir_bound e p)).mono
    (prod_mono subset_rfl Ioi_subset_Ici_self)).congr ?_
  rintro ⟨x, t⟩ ⟨-, ht⟩
  exact hasFDerivAt_heatDuhamelBounded_forcing hε hf x ht e

/-- Item 2: continuity of the second derivatives in `(x, t)` on `ℝⁿ × (0, ∞)`. -/
theorem continuousOn_fderiv_fderiv_apply_heatDuhamelBounded {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcing f M L)
    (e e' : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y p.2)) p.1 e' e)
      (Set.univ ×ˢ Ioi 0) := by
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      heatDuhamelBoundedGrad ε (dirDeriv f e) p.1 p.2 e') (Set.univ ×ˢ Ioi 0) := by
    intro p hp
    have hp0 : 0 < p.2 := hp.2
    exact ((ContinuousLinearMap.apply ℝ ℝ e').continuous.continuousAt.comp
      (continuousAt_heatDuhamelBoundedGrad hε (hf.dir_cont e) (fun p => hf.dir_bound e p)
        hp0)).continuousWithinAt
  refine hcont.congr ?_
  rintro ⟨x, t⟩ ⟨-, ht⟩
  exact fderiv_fderiv_heatDuhamelBounded_apply hε hf x ht e e'

end PDEBase.Parabolic
end
