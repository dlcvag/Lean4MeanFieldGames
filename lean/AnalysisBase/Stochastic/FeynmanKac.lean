/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.FeynmanKacIntegral
import AnalysisBase.Stochastic.FeynmanKacMarkov
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # The Feynman–Kac formula

Øksendal, *Stochastic Differential Equations*, Theorem 8.2.1 a): for an Itô diffusion `X` with
generator `A`, a `C²` function `f` with compact support and a continuous function `q` that is
bounded below, `v(t, x) = E^x[exp(-∫_0^t q(X_s) ds) f(X_t)]` solves `∂v/∂t = A v - q v`, with
`v(0, ·) = f`.

**Proof.** Let `Z_t = exp(-∫_0^t q(X_s) ds)`. The time derivative is in `FeynmanKacIntegral`. For
the generator, the Markov property (`FeynmanKacMarkov`) gives `E^x[v(t, X_r)] = E^x[W_r]`, where
`W_r = exp(-∫_0^t q(X_{r+s}) ds) f(X_{r+t})`, and `Z_{r+t} f(X_{r+t}) = Z_r W_r`. So
`(E^x[v(t, X_r)] - v(t, x)) / r` is the sum of `(v(r + t, x) - v(t, x)) / r`, which tends to
`∂v/∂t`, and of `E^x[W_r (1 - Z_r) / r]`. Here `W_r` is bounded and tends to `Z_t f(X_t)`, and
`(1 - Z_r) / r` tends to `q(x)` on almost every path.

If `q` is not bounded above, the quotient `(1 - Z_r) / r` need not be bounded, but it tends to
`q(x)` in `L¹`. It is bounded below, so the expectation of the negative part of
`(1 - Z_r) / r - q(x)` tends to `0`. Let `χ` be a cutoff function with `0 ≤ χ ≤ 1` that is `1` near
`x`. Then the quotient is at most `(1 - Z_r χ(X_r)) / r`, whose expectation tends to `q(x)`, by the
time derivative for `f = χ` at `t = 0`. Since `|a| = a + 2 a⁻`, the expectation of
`|(1 - Z_r) / r - q(x)|` tends to `0`.

## Main results

* `AnalysisBase.Stochastic.feynman_kac_of_isItoDiffusion`: Theorem 8.2.1 a). -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- The integral over `[0, t]` for `timeVolume 0 t` is the interval integral over `[0, t]` of
`v ↦ g v.toNNReal`. It is also a private lemma of `TimeIntegralPrimitive`. -/
private lemma integral_timeVolume_eq_integral_toNNReal (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s, g s ∂(timeVolume 0 t) = ∫ v in (0 : ℝ)..t, g v.toNNReal := by
  have h := integral_timeVolume_eq_integral_Icc 0 t fun y ↦ g y.toNNReal
  simp only [Real.toNNReal_coe, NNReal.coe_zero] at h
  rw [h, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le t.2).symm

/-- The integral of a continuous function over `[0, t]` is continuous in `t`. -/
private lemma continuous_integral_timeVolume {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Continuous fun t : ℝ≥0 ↦ ∫ s, g s ∂(timeVolume 0 t) := by
  simp only [integral_timeVolume_eq_integral_toNNReal]
  exact (intervalIntegral.continuous_primitive (fun a b ↦
    (hg.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe

/-- `∫_0^{r+t} g ds = ∫_0^r g ds + ∫_0^t g(r + s) ds`. -/
private lemma integral_timeVolume_add {g : ℝ≥0 → ℝ} (hg : Continuous g) (r t : ℝ≥0) :
    ∫ s, g s ∂(timeVolume 0 (r + t)) =
      ∫ s, g s ∂(timeVolume 0 r) + ∫ s, g (r + s) ∂(timeVolume 0 t) := by
  have hg' : Continuous fun v : ℝ ↦ g v.toNNReal := hg.comp continuous_real_toNNReal
  have h1 : ∫ v in (0 : ℝ)..t, g (r + v.toNNReal) =
      ∫ v in (r : ℝ)..((r : ℝ) + t), g v.toNNReal := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ))
      (fun v : ℝ ↦ g v.toNNReal) (r : ℝ)
    rw [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hv
    simp only [Real.toNNReal_add r.coe_nonneg hv.1, Real.toNNReal_coe]
  rw [integral_timeVolume_eq_integral_toNNReal g (r + t),
    integral_timeVolume_eq_integral_toNNReal g r,
    integral_timeVolume_eq_integral_toNNReal (fun s ↦ g (r + s)) t, h1, NNReal.coe_add,
    intervalIntegral.integral_add_adjacent_intervals (hg'.intervalIntegrable _ _)
      (hg'.intervalIntegrable _ _)]

/-- `timeVolume 0 0` is the zero measure. -/
private lemma timeVolume_zero_zero : timeVolume 0 0 = 0 :=
  Measure.measure_univ_eq_zero.1 (by simp [timeVolume_univ])

/-- `exp(-∫_0^t q(w_s) ds) ≤ e^{|C| t}` if `q ≥ C`, also when the integral doesn't exist. -/
private lemma exp_neg_integral_le {E : Type*} {q : E → ℝ} {C : ℝ} (hC : ∀ y, C ≤ q y)
    (w : ℝ≥0 → E) (t : ℝ≥0) :
    Real.exp (-∫ s, q (w s) ∂(timeVolume 0 t)) ≤ Real.exp (|C| * t) := by
  refine Real.exp_le_exp.2 ?_
  have ht : (timeVolume 0 t).real Set.univ = t := by
    rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal t.coe_nonneg]
  by_cases hi : Integrable (fun s ↦ q (w s)) (timeVolume 0 t)
  · have h := integral_mono (integrable_const (-|C|)) hi fun s ↦ (neg_abs_le C).trans (hC _)
    rw [integral_const, ht, smul_eq_mul] at h
    linarith
  · rw [integral_undef hi, neg_zero]
    exact mul_nonneg (abs_nonneg C) t.2

/-- `exp(-∫_0^t q(X_s) ds)` is a random variable, for a jointly measurable process `X`. -/
private lemma measurable_exp_neg_integral {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {q : E → ℝ} (hq : Measurable q) {X : ℝ≥0 → Ω → E}
    (hX : Measurable (Function.uncurry X)) (t : ℝ≥0) :
    Measurable fun ω ↦ Real.exp (-∫ s, q (X s ω) ∂(timeVolume 0 t)) := by
  have h : StronglyMeasurable fun ω ↦ ∫ s, q (X s ω) ∂(timeVolume 0 t) :=
    (hq.comp hX).stronglyMeasurable.integral_prod_left'
  exact Real.measurable_exp.comp h.measurable.neg

/-- A derivative in `[0, ∞)` as the limit of the difference quotients over `r ↓ 0` in `ℝ≥0`. -/
private lemma tendsto_div_of_hasDerivWithinAt {F : ℝ≥0 → ℝ} {a : ℝ} {t : ℝ≥0}
    (h : HasDerivWithinAt (fun s : ℝ ↦ F s.toNNReal) a (Set.Ici 0) t) :
    Tendsto (fun r : ℝ≥0 ↦ (F (r + t) - F t) / r) (𝓝[>] 0) (𝓝 a) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h
  have hc : Tendsto (fun r : ℝ≥0 ↦ ((r + t : ℝ≥0) : ℝ)) (𝓝[>] 0)
      (𝓝[Set.Ici 0 \ {(t : ℝ)}] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ≥0 ↦ ((r + t : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 ((0 + t : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.comp (continuous_id.add continuous_const)).tendsto 0
      rw [zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ⟨(r + t).2, fun h ↦ (Set.mem_Ioi.1 hr).ne' ?_⟩
      have h1 : r + t = t := NNReal.coe_injective h
      exact add_eq_right.1 h1
  refine (h.comp hc).congr fun r ↦ ?_
  simp [slope_def_field]

/-- **The rate at `0` in `L¹`**: let `X` be an Itô diffusion started at `x`, let `q` be continuous
and bounded below, and let `Z_r = exp(-∫_0^r q(X_s) ds)`. Then `(1 - Z_r) / r → q(x)` in `L¹` as
`r ↓ 0`. -/
private lemma tendsto_integral_abs_one_sub_exp_div_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) {C : ℝ} (hC : ∀ y, C ≤ q y) :
    Tendsto (fun r : ℝ≥0 ↦
      ∫ ω, |(1 - Real.exp (-∫ s, q (X s ω) ∂(timeVolume 0 r))) / r - q x| ∂P) (𝓝[>] 0) (𝓝 0) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ, ∀ r ω,
      Z r ω = Real.exp (-∫ s, q (X s ω) ∂(timeVolume 0 r)) := ⟨_, fun _ _ ↦ rfl⟩
  simp only [← hZ]
  have hZm : ∀ r, Measurable (Z r) := fun r ↦ by
    simpa only [← hZ] using measurable_exp_neg_integral hq.measurable hX.measurable r
  have hZ0 : ∀ r ω, 0 ≤ Z r ω := fun r ω ↦ by
    rw [hZ]
    exact (Real.exp_pos _).le
  have hZC : ∀ (r : ℝ≥0) ω, Z r ω ≤ Real.exp (|C| * r) := fun r ω ↦ by
    rw [hZ]
    exact exp_neg_integral_le hC (fun s ↦ X s ω) r
  have hZz : ∀ ω, Z 0 ω = 1 := fun ω ↦ by simp [hZ, timeVolume_zero_zero]
  have hXm : ∀ r, Measurable (X r) := fun r ↦ hX.measurable.comp measurable_prodMk_left
  have hZi : ∀ r, Integrable (Z r) P := fun r ↦
    .of_bound (hZm r).aestronglyMeasurable (Real.exp (|C| * r)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hZ0 r ω)]
      exact hZC r ω)
  -- a cutoff function that is `1` near `x`
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχx⟩ : ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 χ ∧
      HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧ χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
    let φ : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨φ, φ.contDiff, φ.hasCompactSupport, fun y ↦ φ.nonneg, fun y ↦ φ.le_one,
      φ.eventuallyEq_one⟩
  have hx1 : χ x = 1 := hχx.eq_of_nhds
  have hL : diffusionOperator b σ χ x = 0 := by
    rw [diffusionOperator_congr hχx]
    simp [diffusionOperator]
  have hZχi : ∀ r, Integrable (fun ω ↦ Z r ω * χ (X r ω)) P := fun r ↦
    .of_bound ((hZm r).mul (hχ.continuous.measurable.comp (hXm r))).aestronglyMeasurable
      (Real.exp (|C| * r)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hZ0 r ω) (hχ0 _))]
        exact (mul_le_of_le_one_right (hZ0 r ω) (hχ1 _)).trans (hZC r ω))
  -- `(1 - E[Z_r χ(X_r)]) / r → q(x)`, by the time derivative at `0`
  have hup : Tendsto (fun r : ℝ≥0 ↦ (1 - ∫ ω, Z r ω * χ (X r ω) ∂P) / r) (𝓝[>] 0)
      (𝓝 (q x)) := by
    have hd := hasDerivWithinAt_integral_exp_neg_mul_comp_of_isItoDiffusion hX hχ hχc hq ⟨C, hC⟩ 0
    simp only [← hZ] at hd
    have h1 : ∫ ω, Z 0 ω * (diffusionOperator b σ χ (X 0 ω) - q (X 0 ω) * χ (X 0 ω)) ∂P =
        -q x := by
      have h : ∀ᵐ ω ∂P, Z 0 ω * (diffusionOperator b σ χ (X 0 ω) - q (X 0 ω) * χ (X 0 ω)) =
          -q x := by
        filter_upwards [hX.ae_eq_initial] with ω hω
        rw [hω, hL, hx1, hZz]
        ring
      rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
    have h2 : ∫ ω, Z 0 ω * χ (X 0 ω) ∂P = 1 := by
      have h : ∀ᵐ ω ∂P, Z 0 ω * χ (X 0 ω) = 1 := by
        filter_upwards [hX.ae_eq_initial] with ω hω
        rw [hω, hx1, hZz, one_mul]
      rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
    rw [h1] at hd
    have h3 := (tendsto_div_of_hasDerivWithinAt (F := fun r ↦ ∫ ω, Z r ω * χ (X r ω) ∂P) hd).neg
    rw [neg_neg] at h3
    refine h3.congr fun r ↦ ?_
    rw [add_zero, h2]
    ring
  -- the limit on almost every path
  have hpath : ∀ᵐ ω ∂P, Tendsto (fun r : ℝ≥0 ↦ (1 - Z r ω) / r) (𝓝[>] 0) (𝓝 (q x)) := by
    filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hc h0
    have hd := (hasDerivWithinAt_of_eq_add_integral_timeVolume
      (S := fun t ↦ ∫ s, q (X s ω) ∂(timeVolume 0 t)) (v := 0) (hq.comp hc)
      (fun _ ↦ (zero_add _).symm) 0).fun_neg.exp
    simp only [← hZ, NNReal.coe_zero, Real.toNNReal_zero, hZz, one_mul, Function.comp_apply,
      h0] at hd
    have h3 := (tendsto_div_of_hasDerivWithinAt (F := fun r ↦ Z r ω) (t := 0)
      (by simpa only [NNReal.coe_zero] using hd)).neg
    rw [neg_neg] at h3
    refine h3.congr fun r ↦ ?_
    rw [add_zero, hZz]
    ring
  -- the quotient is bounded below
  have hlow : ∀ r : ℝ≥0, 0 < r → r ≤ 1 → ∀ ω, -(|C| * Real.exp |C|) ≤ (1 - Z r ω) / r := by
    intro r hr hr1 ω
    have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
    have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
    rw [le_div_iff₀ hr']
    have h1 := hZC r ω
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(|C| * r)))
      (Real.exp_pos (|C| * r)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have h4 : Real.exp (|C| * r) ≤ Real.exp |C| :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right (abs_nonneg C) hr1')
    have h5 : |C| * r * Real.exp (|C| * r) ≤ |C| * r * Real.exp |C| :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg C) hr'.le)
    linarith
  -- the expectation of the negative part tends to `0`
  have hneg : Tendsto (fun r : ℝ≥0 ↦ ∫ ω, max (q x - (1 - Z r ω) / r) 0 ∂P) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ≥0 ↦ ∫ ω, max (q x - (1 - Z r ω) / r) 0 ∂P) (𝓝[>] 0)
        (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ |q x| + |C| * Real.exp |C|) ?_ ?_ (integrable_const _) ?_
      · exact .of_forall fun r ↦ ((measurable_const.sub
          ((measurable_const.sub (hZm r)).div_const _)).max measurable_const).aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ≥0)] with r hr
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hlow r hr.1 hr.2 ω, le_abs_self (q x)]) (by positivity)
      · filter_upwards [hpath] with ω hω
        simpa using ((tendsto_const_nhds (x := q x)).sub hω).max
          (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [integral_zero] at h
  -- `|a| = a + 2 a⁻`
  have hsum := (hup.sub_const (q x)).add (hneg.const_mul 2)
  rw [sub_self, mul_zero, add_zero] at hsum
  refine squeeze_zero' (.of_forall fun r ↦ integral_nonneg fun ω ↦ abs_nonneg _) ?_ hsum
  refine .of_forall fun r ↦ ?_
  have hgi : Integrable (fun ω ↦ (1 - Z r ω) / r) P :=
    ((integrable_const (1 : ℝ)).sub (hZi r)).div_const _
  have hmi : Integrable (fun ω ↦ max (q x - (1 - Z r ω) / r) 0) P :=
    ((integrable_const (q x)).sub hgi).pos_part
  have h1 : ∀ ω, |(1 - Z r ω) / r - q x| =
      ((1 - Z r ω) / r - q x) + 2 * max (q x - (1 - Z r ω) / r) 0 := fun ω ↦ by
    rcases le_total (q x) ((1 - Z r ω) / r) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
  have h2 : ∫ ω, (1 - Z r ω) / r ∂P ≤ (1 - ∫ ω, Z r ω * χ (X r ω) ∂P) / r := by
    rw [integral_div, integral_sub (integrable_const _) (hZi r), integral_const, probReal_univ,
      one_smul]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (integral_mono (hZχi r) (hZi r)
      fun ω ↦ mul_le_of_le_one_right (hZ0 r ω) (hχ1 _)) 1) r.2
  have h3 : ∫ ω, ((1 - Z r ω) / r - q x + 2 * max (q x - (1 - Z r ω) / r) 0) ∂P =
      ∫ ω, (1 - Z r ω) / r ∂P - q x + 2 * ∫ ω, max (q x - (1 - Z r ω) / r) 0 ∂P := by
    rw [integral_add (f := fun ω ↦ (1 - Z r ω) / r - q x)
      (g := fun ω ↦ 2 * max (q x - (1 - Z r ω) / r) 0) (hgi.sub (integrable_const _))
      (hmi.const_mul 2), integral_sub hgi (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  simp only [h1]
  rw [h3]
  linarith

/-- **The Feynman–Kac formula** (Øksendal, Theorem 8.2.1 a)): let `X y` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `f` be a `C²` function with compact support,
let `q` be a continuous function that is bounded below, and let
`v(t, y) = E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]` (8.2.1). Then `v(0, x) = f(x)` (8.2.3). For every `t`
and `x` the function `v(t, ·)` is in `D_A(x)`, and `∂v/∂t = A v - q v` at `(t, x)` (8.2.2), where
`A` is the generator of the diffusion, applied to `v(t, ·)`. Both sides are
`E^x[exp(-∫_0^t q(X_s) ds) (A f - q f)(X_t)]`. -/
theorem feynman_kac_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) {v : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ t y, v t y =
      ∫ ω, Real.exp (-∫ s, q (X y s ω) ∂(timeVolume 0 t)) * f (X y t ω) ∂P) :
    (∀ x, v 0 x = f x) ∧ ∀ t x, ∃ a : ℝ,
      a - q x * v t x = ∫ ω, Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 t)) *
          (diffusionOperator b σ f (X x t ω) - q (X x t ω) * f (X x t ω)) ∂P ∧
        HasGeneratorAt (X x) P (v t) x a ∧
        HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal x) (a - q x * v t x) (Set.Ici 0) t := by
  have := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hqb
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  simp only [Real.norm_eq_abs] at hM
  refine ⟨fun x ↦ ?_, fun t x ↦ ?_⟩
  · have h : ∀ᵐ ω ∂P, Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 0)) * f (X x 0 ω) = f x := by
      filter_upwards [(hX x).ae_eq_initial] with ω hω
      rw [hω, timeVolume_zero_zero, integral_zero_measure, neg_zero, Real.exp_zero, one_mul]
    rw [hv, integral_congr_ae h, integral_const, probReal_univ, one_smul]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∫ ω, Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 t)) *
      (diffusionOperator b σ f (X x t ω) - q (X x t ω) * f (X x t ω)) ∂P := ⟨_, rfl⟩
  have hd : HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal x) D (Set.Ici 0) t := by
    simp only [hv, hD]
    exact hasDerivWithinAt_integral_exp_neg_mul_comp_of_isItoDiffusion (hX x) hf hfc hq ⟨C, hC⟩ t
  refine ⟨D + q x * v t x, by rw [add_sub_cancel_right, hD], ?_, by rwa [add_sub_cancel_right]⟩
  -- the factor `Z_r`, and `W_r = exp(-∫_0^t q(X_{r+s}) ds) f(X_{r+t})`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ, ∀ r ω,
      Z r ω = Real.exp (-∫ s, q (X x s ω) ∂(timeVolume 0 r)) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0 → Ω → ℝ, ∀ r ω,
      W r ω = Real.exp (-∫ s, q (X x (r + s) ω) ∂(timeVolume 0 t)) * f (X x (r + t) ω) :=
    ⟨_, fun _ _ ↦ rfl⟩
  set K : ℝ := Real.exp (|C| * t) * M with hK
  have hXm : ∀ r, Measurable (X x r) := fun r ↦
    (hX x).measurable.comp measurable_prodMk_left
  have hZm : ∀ r, Measurable (Z r) := fun r ↦ by
    simpa only [← hZ] using measurable_exp_neg_integral hq.measurable (hX x).measurable r
  have hWm : ∀ r, Measurable (W r) := fun r ↦ by
    have h : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ X x (r + s) ω) :=
      (hX x).measurable.comp ((measurable_fst.const_add r).prodMk measurable_snd)
    rw [show W r = fun ω ↦ Real.exp (-∫ s, q (X x (r + s) ω) ∂(timeVolume 0 t)) *
      f (X x (r + t) ω) from funext (hW r)]
    exact (measurable_exp_neg_integral hq.measurable h t).mul
      (hf.continuous.measurable.comp (hXm (r + t)))
  have hbound : ∀ (w : ℝ≥0 → EuclideanSpace ℝ (Fin n)) y,
      |Real.exp (-∫ s, q (w s) ∂(timeVolume 0 t)) * f y| ≤ K := fun w y ↦ by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (exp_neg_integral_le hC w t) (hM y) (abs_nonneg _) (Real.exp_pos _).le
  have hWK : ∀ r ω, |W r ω| ≤ K := fun r ω ↦ by
    rw [hW]
    exact hbound (fun s ↦ X x (r + s) ω) _
  have hWi : ∀ r, Integrable (W r) P := fun r ↦
    .of_bound (hWm r).aestronglyMeasurable K (ae_of_all _ fun ω ↦ hWK r ω)
  have hW0 : ∫ ω, W 0 ω ∂P = v t x := by simp only [hW, hv, zero_add]
  -- `v(t, ·)` is bounded and measurable
  have hvm : Measurable (v t) := by
    have h : v t = fun y ↦
        ∫ ω, Real.exp (-∫ s, q (X y s ω) ∂(timeVolume 0 t)) * f (X y t ω) ∂P := funext (hv t)
    rw [h]
    exact measurable_integral_exp_neg_mul_comp_of_isItoDiffusion hX hf.continuous.measurable
      ⟨M, hM⟩ hq ⟨C, hC⟩ t
  have hvb : ∀ y, ‖v t y‖ ≤ K := fun y ↦ by
    rw [hv]
    refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun ω ↦ ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    exact hbound (fun s ↦ X y s ω) _
  refine ⟨.of_forall fun r ↦ .of_bound (hvm.comp (hXm r)).aestronglyMeasurable K
    (ae_of_all _ fun ω ↦ hvb _), ?_⟩
  -- the Markov property
  have hMk : ∀ r, ∫ ω, v t (X x r ω) ∂P = ∫ ω, W r ω ∂P := fun r ↦ by
    simp only [hv, hW]
    exact integral_integral_exp_neg_mul_comp_eq_of_isItoDiffusion hX hf.continuous.measurable
      ⟨M, hM⟩ hq ⟨C, hC⟩ r t x
  -- `Z_{r+t} f(X_{r+t}) = Z_r W_r`
  have hZW : ∀ r, v (r + t) x = ∫ ω, Z r ω * W r ω ∂P := fun r ↦ by
    rw [hv]
    refine integral_congr_ae ?_
    filter_upwards [(hX x).ae_continuous] with ω hω
    have h := integral_timeVolume_add (hq.comp hω) r t
    simp only [Function.comp_apply] at h
    rw [hZ, hW, h, neg_add, Real.exp_add, mul_assoc]
  have hZi : ∀ r, Integrable (Z r) P := fun r ↦
    .of_bound (hZm r).aestronglyMeasurable (Real.exp (|C| * r)) (ae_of_all _ fun ω ↦ by
      rw [hZ, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_neg_integral_le hC (fun s ↦ X x s ω) r)
  have hgi : ∀ r : ℝ≥0, Integrable (fun ω ↦ (1 - Z r ω) / r - q x) P := fun r ↦
    (((integrable_const (1 : ℝ)).sub (hZi r)).div_const _).sub (integrable_const _)
  have hgWi : ∀ r : ℝ≥0, Integrable (fun ω ↦ ((1 - Z r ω) / r - q x) * W r ω) P := fun r ↦
    (hgi r).mul_bdd (c := K) (hWm r).aestronglyMeasurable (ae_of_all _ fun ω ↦ hWK r ω)
  -- `E[((1 - Z_r) / r - q(x)) W_r] → 0`, since `W_r` is bounded
  have hlim₁ : Tendsto (fun r : ℝ≥0 ↦ ∫ ω, ((1 - Z r ω) / r - q x) * W r ω ∂P) (𝓝[>] 0)
      (𝓝 0) := by
    have h := (tendsto_integral_abs_one_sub_exp_div_sub (hX x) hq hC).mul_const K
    simp only [← hZ, zero_mul] at h
    refine squeeze_zero_norm (fun r ↦ ?_) h
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hgi r).abs.mul_const K) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hWK r ω) (abs_nonneg _)
  -- `E[W_r] → v(t, x)`
  have hlim₂ : Tendsto (fun r : ℝ≥0 ↦ ∫ ω, W r ω ∂P) (𝓝[>] 0) (𝓝 (v t x)) := by
    rw [← hW0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (.of_forall fun r ↦ (hWm r).aestronglyMeasurable)
      (.of_forall fun r ↦ ae_of_all _ fun ω ↦ hWK r ω) (integrable_const K) ?_
    filter_upwards [(hX x).ae_continuous] with ω hω
    have hS := continuous_integral_timeVolume (hq.comp hω)
    simp only [Function.comp_apply] at hS
    have hc : Continuous fun r : ℝ≥0 ↦ W r ω := by
      have h : (fun r : ℝ≥0 ↦ W r ω) = fun r : ℝ≥0 ↦
          Real.exp (-(∫ s, q (X x s ω) ∂(timeVolume 0 (r + t)) -
            ∫ s, q (X x s ω) ∂(timeVolume 0 r))) * f (X x (r + t) ω) := by
        funext r
        have h := integral_timeVolume_add (hq.comp hω) r t
        simp only [Function.comp_apply] at h
        rw [hW, h, add_sub_cancel_left]
      rw [h]
      have h1 : Continuous fun r : ℝ≥0 ↦ r + t := continuous_id.add continuous_const
      exact (Real.continuous_exp.comp ((hS.comp h1).sub hS).neg).mul
        (hf.continuous.comp (hω.comp h1))
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the quotient for the generator
  have hsum := ((tendsto_div_of_hasDerivWithinAt (F := fun r ↦ v r x) hd).add hlim₁).add
    (hlim₂.const_mul (q x))
  rw [add_zero] at hsum
  refine hsum.congr fun r ↦ ?_
  have hZWi : Integrable (fun ω ↦ Z r ω * W r ω) P :=
    (hZi r).mul_bdd (c := K) (hWm r).aestronglyMeasurable (ae_of_all _ fun ω ↦ hWK r ω)
  have h1 : ∫ ω, ((1 - Z r ω) / r - q x) * W r ω ∂P =
      (∫ ω, W r ω ∂P - ∫ ω, Z r ω * W r ω ∂P) / r - q x * ∫ ω, W r ω ∂P := by
    have h2 : ∫ ω, ((W r ω - Z r ω * W r ω) / r - q x * W r ω) ∂P =
        ∫ ω, (W r ω - Z r ω * W r ω) / r ∂P - ∫ ω, q x * W r ω ∂P :=
      integral_sub (((hWi r).sub hZWi).div_const _) ((hWi r).const_mul _)
    rw [← integral_sub (hWi r) hZWi, ← integral_div, ← integral_const_mul, ← h2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    ring
  rw [hMk r, h1, hZW r]
  ring

end AnalysisBase.Stochastic
