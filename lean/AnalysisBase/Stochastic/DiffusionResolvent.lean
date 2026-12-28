/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.DiffusionResolvent
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.FellerContinuity
import AnalysisBase.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.KolmogorovBackward

/-! # The resolvent of an Itô diffusion

Øksendal, *Stochastic Differential Equations*, Lemma 8.1.3 and Theorem 8.1.5, on the resolvent
operator `R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]` of Definition 8.1.2.

**Proof.** By Fubini's theorem `R_α g(x) = ∫_0^∞ e^{-αt} E^x[g(X_t)] dt`. If `|g| ≤ M`, the
integrand is at most `M e^{-αt}` in absolute value, and the integral of this bound is `M / α`. For
each `t` the integrand is continuous in `x` by the Feller property, so `R_α g` is continuous by
dominated convergence.

For a `C²` function `f` with compact support let `u(t) = E^x[f(X_t)]`. By (8.1.1)
`u'(t) = E^x[A f(X_t)]`, so the function `-e^{-αt} u(t)` has the derivative
`e^{-αt} E^x[(α f - A f)(X_t)]`. This function is `-f(x)` at `t = 0` and tends to `0` at infinity,
so the integral of its derivative is `R_α (α f - A f)(x) = f(x)`.

For a bounded continuous function `g`, Fubini's theorem and the Markov property give
`E^x[R_α g(X_r)] = ∫_0^∞ e^{-αt} E^x[g(X_{r+t})] dt`, which is
`e^{αr} (R_α g(x) - ∫_0^r e^{-αs} E^x[g(X_s)] ds)` by the change of variables `s = r + t`. Since
`s ↦ E^x[g(X_s)]` is continuous, with the value `g(x)` at `0`, this has the right derivative
`α R_α g(x) - g(x)` at `r = 0`, which is `A R_α g(x)` by definition.

## Main results

* `AnalysisBase.Stochastic.diffusionResolvent_eq_integral_Ioi`:
  `R_α g(x) = ∫_0^∞ e^{-αt} E^x[g(X_t)] dt`.
* `AnalysisBase.Stochastic.continuous_diffusionResolvent`: `R_α g` is continuous and bounded by
  `sup |g| / α`.
* `AnalysisBase.Stochastic.diffusionResolvent_mul_sub_diffusionOperator`: `R_α (α - A) f = f`.
* `AnalysisBase.Stochastic.hasGeneratorAt_diffusionResolvent`: `R_α g ∈ D_A` and
  `(α - A) R_α g = g`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- The expectation of a function bounded by `M` is bounded by `M`. -/
private lemma abs_integral_le_of_forall_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ} {M : ℝ} (hF : ∀ ω, |F ω| ≤ M) :
    |∫ ω, F ω ∂P| ≤ M := by
  have h : ‖∫ ω, F ω ∂P‖ ≤ M * P.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hF ω)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- `|e^{-αt} u| ≤ e^{-αt} M` if `|u| ≤ M`. -/
private lemma norm_exp_mul_le {u M : ℝ} (hu : |u| ≤ M) (α t : ℝ) :
    ‖Real.exp (-α * t) * u‖ ≤ Real.exp (-α * t) * M := by
  rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

/-- `t ↦ e^{-αt} u(t)` is integrable on `(a, ∞)` if `u` is continuous and bounded and `α > 0`. -/
private lemma integrableOn_exp_mul {u : ℝ → ℝ} (hu : Continuous u) {M : ℝ}
    (huM : ∀ t, |u t| ≤ M) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-α * t) * u t) (Set.Ioi a) := by
  have hc : Continuous fun t ↦ Real.exp (-α * t) * u t := by fun_prop
  exact Integrable.mono' ((exp_neg_integrableOn_Ioi a hα).mul_const M) hc.aestronglyMeasurable
    (ae_of_all _ fun t ↦ norm_exp_mul_le (huM t) α t)

/-- `|∫_0^∞ e^{-αt} u(t) dt| ≤ M / α` if `|u| ≤ M` and `α > 0`. -/
private lemma abs_integral_exp_mul_le {u : ℝ → ℝ} {M : ℝ} (huM : ∀ t, |u t| ≤ M) {α : ℝ}
    (hα : 0 < α) : |∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * u t| ≤ M / α := by
  have h : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * M = M / α := by
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hα) 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq, one_div, inv_mul_eq_div]
  rw [← h, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hα).mul_const M)
    (ae_of_all _ fun t ↦ norm_exp_mul_le (huM t) α t)

/-- **Fubini's theorem with the weight `e^{-αt}`**: for a jointly measurable function `F` bounded by
`M` and `α > 0`, `E[∫_0^∞ e^{-αt} F(·, t) dt] = ∫_0^∞ e^{-αt} E[F(·, t)] dt`. -/
private lemma integral_integral_exp_mul_swap {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {M : ℝ}
    (hFM : ∀ ω t, |F ω t| ≤ M) {α : ℝ} (hα : 0 < α) :
    ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * F ω t) ∂P =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, F ω t ∂P := by
  have he : Measurable fun p : Ω × ℝ ↦ Real.exp (-α * p.2) := by fun_prop
  have hb : Integrable (fun p : Ω × ℝ ↦ Real.exp (-α * p.2) * M)
      (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.comp_snd ((exp_neg_integrableOn_Ioi 0 hα).mul_const M) P
  have hi : Integrable (Function.uncurry fun ω t ↦ Real.exp (-α * t) * F ω t)
      (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hb.mono' (he.mul hF).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_exp_mul_le (hFM p.1 p.2) α p.2)
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun t ↦ integral_const_mul _ _)

/-- **The resolvent as a Laplace transform**: for `α > 0` and a bounded measurable function `g`,
`R_α g(x) = ∫_0^∞ e^{-αt} E^x[g(X_t)] dt`, by Fubini's theorem. -/
theorem diffusionResolvent_eq_integral_Ioi {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {X : E → ℝ≥0 → Ω → E} {P : Measure Ω} [IsFiniteMeasure P] {x : E}
    (hX : Measurable (Function.uncurry (X x))) {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hgM : ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α) :
    diffusionResolvent X P α g x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, g (X x t.toNNReal ω) ∂P := by
  have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) ↦ g (X x t.toNNReal ω)) :=
    hg.comp (hX.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
  exact integral_integral_exp_mul_swap hm (fun _ _ ↦ hgM _) hα

/-- `s ↦ E[g(X_s)]` is continuous for a bounded continuous function `g`, since almost every path of
the diffusion is continuous. -/
private lemma continuous_integral_comp_toNNReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    Continuous fun s : ℝ ↦ ∫ ω, g (X s.toNNReal ω) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have h : Continuous fun s : ℝ≥0 ↦ ∫ ω, g (X s ω) ∂P := by
    refine continuous_of_dominated (bound := fun _ ↦ M) (fun s ↦ ?_)
      (fun s ↦ ae_of_all _ fun ω ↦ hgM _) (integrable_const M) ?_
    · exact (hg.measurable.comp (hX.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
    · filter_upwards [hX.ae_continuous] with ω hω using hg.comp hω
  exact h.comp continuous_real_toNNReal

/-- `E[g(X_0)] = g(x)` for a diffusion started at `x`. -/
private lemma integral_comp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ ω, g (X 0 ω) ∂P = g x := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have h : (fun ω ↦ g (X 0 ω)) =ᵐ[P] fun _ ↦ g x :=
    hX.ae_eq_initial.mono fun ω hω ↦ by simp only [hω]
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- The translation `∫_0^∞ f(t + h) dt = ∫_h^∞ f(u) du`. -/
private lemma integral_Ioi_comp_add (f : ℝ → ℝ) (h : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), f (t + h) = ∫ u in Set.Ioi h, f u := by
  have key : ∀ t, (Set.Ioi (0 : ℝ)).indicator (fun t ↦ f (t + h)) t =
      (Set.Ioi h).indicator f (t + h) := fun t ↦ by
    simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  simp_rw [key]
  exact integral_add_right_eq_self _ h

/-- **The resolvent of a bounded continuous function** (Øksendal, Lemma 8.1.3): for `α > 0` and a
continuous function `g` with `|g| ≤ M`, the function `R_α g` is continuous and `|R_α g| ≤ M / α`. -/
theorem continuous_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α) :
    Continuous (diffusionResolvent X P α g) ∧ ∀ x, |diffusionResolvent X P α g x| ≤ M / α := by
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hR : diffusionResolvent X P α g = fun x ↦
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, g (X x t.toNNReal ω) ∂P :=
    funext fun x ↦ diffusionResolvent_eq_integral_Ioi (hX x).measurable hg.measurable hgM hα
  have hUM : ∀ x (t : ℝ), |∫ ω, g (X x t.toNNReal ω) ∂P| ≤ M := fun x t ↦
    abs_integral_le_of_forall_abs_le fun ω ↦ hgM _
  rw [hR]
  refine ⟨?_, fun x ↦ abs_integral_exp_mul_le (hUM x) hα⟩
  -- dominated convergence, with the Feller property for each `t`
  exact continuous_of_dominated (bound := fun t ↦ Real.exp (-α * t) * M)
    (fun x ↦ (integrableOn_exp_mul (continuous_integral_comp_toNNReal (hX x) hg hgM) (hUM x) hα
      0).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun t ↦ norm_exp_mul_le (hUM x t) α t)
    ((exp_neg_integrableOn_Ioi 0 hα).mul_const M)
    (ae_of_all _ fun t ↦ continuous_const.mul
      (continuous_integral_comp_apply_of_isItoDiffusion hX hg ⟨M, hgM⟩ t.toNNReal))

/-- **The resolvent is a left inverse of `α - A`** (Øksendal, Theorem 8.1.5 a)): for a `C²` function
`f` with compact support and `α > 0`, `R_α (α - A) f = f`, where `A f = L f` is the right side of
(7.3.3). -/
theorem diffusionResolvent_mul_sub_diffusionOperator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {α : ℝ} (hα : 0 < α) :
    diffusionResolvent X P α (fun y ↦ α * f y - diffusionOperator b σ f y) = f := by
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := (hX 0).exists_lipschitz
  have hL : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨K, hK⟩ := hL.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  simp only [Real.norm_eq_abs] at hC hK
  have hh : Continuous fun y ↦ α * f y - diffusionOperator b σ f y :=
    (continuous_const.mul hf.continuous).sub hL
  have hhM : ∀ y, |α * f y - diffusionOperator b σ f y| ≤ α * C + K := fun y ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ (hK y))
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (hC y) hα.le
  funext x
  have hXm : ∀ s : ℝ≥0, Measurable (X x s) := fun s ↦
    (hX x).measurable.comp measurable_prodMk_left
  have hfi : ∀ s : ℝ≥0, Integrable (fun ω ↦ f (X x s ω)) P := fun s ↦
    Integrable.of_bound (hf.continuous.measurable.comp (hXm s)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC _)
  have hLi : ∀ s : ℝ≥0, Integrable (fun ω ↦ diffusionOperator b σ f (X x s ω)) P := fun s ↦
    Integrable.of_bound (hL.measurable.comp (hXm s)).aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ hK _)
  have hlin : ∀ s : ℝ≥0, ∫ ω, (α * f (X x s ω) - diffusionOperator b σ f (X x s ω)) ∂P =
      α * ∫ ω, f (X x s ω) ∂P - ∫ ω, diffusionOperator b σ f (X x s ω) ∂P := fun s ↦ by
    rw [integral_sub ((hfi s).const_mul α) (hLi s), integral_const_mul]
  have hu : Continuous fun t : ℝ ↦ ∫ ω, f (X x t.toNNReal ω) ∂P :=
    continuous_integral_comp_toNNReal (hX x) hf.continuous hC
  have huC : ∀ t : ℝ, |∫ ω, f (X x t.toNNReal ω) ∂P| ≤ C := fun t ↦
    abs_integral_le_of_forall_abs_le fun ω ↦ hC _
  -- `-e^{-αt} E[f(X_t)]` is a primitive of the integrand, by (8.1.1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-α * t) * ∫ ω, f (X x t.toNNReal ω) ∂P))
        (Real.exp (-α * t) *
          ∫ ω, (α * f (X x t.toNNReal ω) - diffusionOperator b σ f (X x t.toNNReal ω)) ∂P) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ ∫ ω, f (X x s.toNNReal ω) ∂P)
        (∫ ω, diffusionOperator b σ f (X x t.toNNReal ω) ∂P) t := by
      have h := hasDerivWithinAt_integral_comp_of_isItoDiffusion (hX x) hf hfc t.toNNReal
      rw [Real.coe_toNNReal t (Set.mem_Ioi.1 ht).le] at h
      exact h.hasDerivAt (Ici_mem_nhds ht)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    rw [hlin]
    convert (h2.mul h1).neg using 1
    ring
  -- it tends to `0` at infinity
  have hlim : Tendsto (fun t : ℝ ↦ -(Real.exp (-α * t) * ∫ ω, f (X x t.toNNReal ω) ∂P)) atTop
      (𝓝 0) := by
    have he : Tendsto (fun t : ℝ ↦ Real.exp (-α * t) * C) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))).mul_const C
      rw [zero_mul] at h
      exact h
    refine squeeze_zero_norm (fun t ↦ ?_) he
    rw [norm_neg]
    exact norm_exp_mul_le (huC t) α t
  have hcont : Continuous fun t : ℝ ↦ -(Real.exp (-α * t) * ∫ ω, f (X x t.toNNReal ω) ∂P) := by
    fun_prop
  rw [diffusionResolvent_eq_integral_Ioi (hX x).measurable hh.measurable hhM hα,
    integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv
      (integrableOn_exp_mul (continuous_integral_comp_toNNReal (hX x) hh hhM)
        (fun t ↦ abs_integral_le_of_forall_abs_le fun ω ↦ hhM _) hα 0) hlim,
    mul_zero, Real.exp_zero, one_mul, Real.toNNReal_zero, integral_comp_zero (hX x), zero_sub,
    neg_neg]

/-- **The resolvent along the diffusion**: for `α > 0` and a bounded continuous function `g`,
`E^x[R_α g(X_r)] = e^{αr} (R_α g(x) - ∫_0^r e^{-αs} E^x[g(X_s)] ds)`, by the Markov property. -/
private lemma integral_diffusionResolvent_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ≥0) :
    ∫ ω, diffusionResolvent X P α g (X x r ω) ∂P =
      Real.exp (α * r) * (diffusionResolvent X P α g x -
        ∫ s in (0 : ℝ)..r, Real.exp (-α * s) * ∫ ω, g (X x s.toNNReal ω) ∂P) := by
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hR : ∀ y, diffusionResolvent X P α g y =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, g (X y t.toNNReal ω) ∂P := fun y ↦
    diffusionResolvent_eq_integral_Ioi (hX y).measurable hg.measurable hgM hα
  have hU : ∀ y, Continuous fun t : ℝ ↦ ∫ ω, g (X y t.toNNReal ω) ∂P := fun y ↦
    continuous_integral_comp_toNNReal (hX y) hg hgM
  have hUM : ∀ y (t : ℝ), |∫ ω, g (X y t.toNNReal ω) ∂P| ≤ M := fun y t ↦
    abs_integral_le_of_forall_abs_le fun ω ↦ hgM _
  -- `(y, t) ↦ E^y[g(X_t)]` is jointly measurable, being continuous in each variable
  have hV : Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
      ∫ ω, g (X y t.toNNReal ω) ∂P) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun t ↦ continuous_integral_comp_apply_of_isItoDiffusion hX hg ⟨M, hgM⟩ t.toNNReal)
      fun y ↦ (hU y).measurable
  have hXr : Measurable (X x r) := (hX x).measurable.comp measurable_prodMk_left
  have hF : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) ↦
      ∫ ω', g (X (X x r ω) t.toNNReal ω') ∂P) :=
    hV.comp ((hXr.comp measurable_fst).prodMk measurable_snd)
  -- the Markov property
  have hMarkov : ∀ h : ℝ≥0, ∫ ω, (∫ ω', g (X (X x r ω) h ω') ∂P) ∂P =
      ∫ ω, g (X x (r + h) ω) ∂P := fun h ↦ by
    rw [← integral_congr_ae (condExp_comp_ae_eq_of_isItoDiffusion (hX x) hX hg.measurable
      ⟨M, hgM⟩ r h), integral_condExp (ℱ.le r)]
  calc ∫ ω, diffusionResolvent X P α g (X x r ω) ∂P
      = ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          ∫ ω', g (X (X x r ω) t.toNNReal ω') ∂P) ∂P := by simp only [hR]
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          ∫ ω, (∫ ω', g (X (X x r ω) t.toNNReal ω') ∂P) ∂P :=
        integral_integral_exp_mul_swap hF (fun ω t ↦ hUM _ t) hα
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (α * r) * (Real.exp (-α * (t + r)) *
          ∫ ω, g (X x (t + r).toNNReal ω) ∂P) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have h1 : (t + r).toNNReal = r + t.toNNReal := by
          rw [Real.toNNReal_add (Set.mem_Ioi.1 ht).le r.coe_nonneg, Real.toNNReal_coe, add_comm]
        have h2 : Real.exp (-α * t) = Real.exp (α * r) * Real.exp (-α * (t + r)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        simp only [hMarkov, h1]
        rw [h2, mul_assoc]
    _ = Real.exp (α * r) * ∫ s in Set.Ioi (r : ℝ), Real.exp (-α * s) *
          ∫ ω, g (X x s.toNNReal ω) ∂P := by
        rw [integral_const_mul, integral_Ioi_comp_add fun s ↦ Real.exp (-α * s) *
          ∫ ω, g (X x s.toNNReal ω) ∂P]
    _ = _ := by
        rw [hR x, ← intervalIntegral.integral_interval_add_Ioi
          (integrableOn_exp_mul (hU x) (hUM x) hα 0) (integrableOn_exp_mul (hU x) (hUM x) hα r),
          add_sub_cancel_left]

/-- **The resolvent is a right inverse of `α - A`** (Øksendal, Theorem 8.1.5 b)): for a bounded
continuous function `g` and `α > 0`, the function `R_α g` is in the domain of the generator `A`, and
`A R_α g = α R_α g - g`, that is `(α - A) R_α g = g`. -/
theorem hasGeneratorAt_diffusionResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : ∃ M, ∀ y, |g y| ≤ M) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGeneratorAt (X x) P (diffusionResolvent X P α g) x
      (α * diffusionResolvent X P α g x - g x) := by
  obtain ⟨M, hgM⟩ := hgb
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨hRc, hRM⟩ := continuous_diffusionResolvent hX hg hgM hα
  refine ⟨Eventually.of_forall fun r ↦ ?_, ?_⟩
  · have hXr : Measurable (X x r) := (hX x).measurable.comp measurable_prodMk_left
    exact Integrable.of_bound (hRc.measurable.comp hXr).aestronglyMeasurable (M / α)
      (ae_of_all _ fun ω ↦ hRM _)
  -- the integrand of the resolvent is continuous, with the value `g(x)` at `0`
  have hU : Continuous fun s : ℝ ↦ ∫ ω, g (X x s.toNNReal ω) ∂P :=
    continuous_integral_comp_toNNReal (hX x) hg hgM
  have hw : Continuous fun s : ℝ ↦ Real.exp (-α * s) * ∫ ω, g (X x s.toNNReal ω) ∂P := by
    fun_prop
  have hw0 : Real.exp (-α * 0) * ∫ ω, g (X x (0 : ℝ).toNNReal ω) ∂P = g x := by
    rw [mul_zero, Real.exp_zero, one_mul, Real.toNNReal_zero, integral_comp_zero (hX x)]
  have h1 : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, Real.exp (-α * s) *
      ∫ ω, g (X x s.toNNReal ω) ∂P) (g x) 0 := by
    have h := (hw.integral_hasStrictDerivAt 0 0).hasDerivAt
    rwa [hw0] at h
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).exp
  have hD : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r) * (diffusionResolvent X P α g x -
      ∫ s in (0 : ℝ)..r, Real.exp (-α * s) * ∫ ω, g (X x s.toNNReal ω) ∂P))
      (α * diffusionResolvent X P α g x - g x) 0 := by
    convert h2.mul (h1.const_sub (diffusionResolvent X P α g x)) using 1
    rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero]
    ring
  -- the quotient for the generator is its difference quotient at `0`
  rw [hasDerivAt_iff_tendsto_slope] at hD
  have hc : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ)) (𝓝[>] 0) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact NNReal.coe_ne_zero.2 (Set.mem_Ioi.1 hr).ne'
  refine (hD.comp hc).congr fun r ↦ ?_
  simp only [Function.comp_apply, slope_def_field, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, one_mul, sub_zero, integral_diffusionResolvent_comp hX hg hgM hα x r]

end AnalysisBase.Stochastic
