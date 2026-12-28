/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.SDEUniqueness

/-! # Stability of the solutions of stochastic differential equations in the initial value

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.1.2 (the Markov property of
Itô diffusions). If `X₁` and `X₂` solve `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` from `Z₁`
and `Z₂`, then `E|X₁(t) - X₂(t)|² ≤ 2 e^{4(1+T)D²T} E|Z₁ - Z₂|²` for `t ≤ T`.

The estimate `lintegral_norm_sub_sq_le_of_sde` of the uniqueness proof, applied to the processes
`X_k - Z_k`, which start from `0`, gives
`E|(X₁ - Z₁)(t) - (X₂ - Z₂)(t)|² ≤ 2 (1 + T) D² ∫_0^t E|X₁ - X₂|² ds`, so `v(t) = E|X₁(t) - X₂(t)|²`
satisfies `v(t) ≤ 2 E|Z₁ - Z₂|² + 4 (1 + T) D² ∫_0^t v(s) ds`. Grönwall's inequality with a constant
follows from the one with zero constant: if `v ≤ a + c ∫ v`, then the truncated difference
`w = v - a e^{ct}` satisfies `w ≤ c ∫ w`, so `w = 0`.

The file also has what the Markov property needs of a solution and of its coefficients: a solution
on `[0, T]` is one on every shorter interval, `E|X_t|² < ∞` for each `t ≤ T` when `E|X_0|² < ∞`, and
coefficients that do not depend on time and satisfy the Lipschitz condition (7.1.5) are measurable
and have linear growth (5.2.1).

## Main results

* `AnalysisBase.Stochastic.le_mul_exp_of_le_add_mul_lintegral_timeVolume`: Grönwall's inequality
  for lower integrals, with a constant.
* `AnalysisBase.Stochastic.lintegral_norm_sub_sq_le_of_isSDESolution`: stability in the initial
  value.
* `AnalysisBase.Stochastic.IsSDESolution.mono`: a solution on `[0, T]` is one on `[0, S]`, `S ≤ T`.
* `AnalysisBase.Stochastic.IsSDESolution.lintegral_norm_sq_lt_top`: `E|X_t|² < ∞`.
* `AnalysisBase.Stochastic.exists_growth_of_lipschitz`,
  `AnalysisBase.Stochastic.measurable_of_lipschitz`: (7.1.5) gives linear growth and
  measurability. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Gronwall

/-- `1 + ∫_0^t c e^{cs} ds = e^{ct}`, as a lower integral against `timeVolume 0 t`. -/
private lemma one_add_mul_lintegral_exp {c : ℝ} (hc : 0 ≤ c) (t : ℝ≥0) :
    1 + ENNReal.ofReal c * ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (c * s)) ∂(timeVolume 0 t) =
      ENNReal.ofReal (Real.exp (c * t)) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : (timeVolume 0 t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Icc (0 : ℝ) t) := by
    have hpre : Set.Icc (0 : ℝ≥0) t = ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (0 : ℝ) t := by
      ext s
      simp
    rw [timeVolume, hpre, ← he.restrict_map, he.map_comap,
      Measure.restrict_restrict measurableSet_Icc, NNReal.range_coe,
      Set.inter_eq_left.2 Set.Icc_subset_Ici_self]
  have hcont : Continuous fun x : ℝ ↦ c * Real.exp (c * x) := by fun_prop
  have h1 : ENNReal.ofReal c * ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (c * s)) ∂(timeVolume 0 t) =
      ∫⁻ x in Set.Icc (0 : ℝ) t, ENNReal.ofReal (c * Real.exp (c * x)) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← hmap,
      lintegral_map hcont.measurable.ennreal_ofReal NNReal.continuous_coe.measurable]
    exact lintegral_congr fun s ↦ (ENNReal.ofReal_mul hc).symm
  have h2 : ∫ x in (0 : ℝ)..t, c * Real.exp (c * x) = Real.exp (c * t) - 1 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * x)) x := fun x _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp
  have h3 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (by positivity)
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (Filter.Eventually.of_forall fun x ↦ by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg, h2,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
  congr 1
  ring

/-- **Grönwall's inequality with a constant, for lower integrals**: if `v : ℝ≥0 → ℝ≥0∞` has finite
lower integral on `[0, T]` and `v(t) ≤ a + c ∫_0^t v(s) ds` for every `t ≤ T`, with `c ≥ 0`, then
`v(t) ≤ a e^{ct}` for `t ≤ T`. No continuity or measurability of `v` is needed. -/
theorem le_mul_exp_of_le_add_mul_lintegral_timeVolume {v : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0} {a : ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (hvT : ∫⁻ s, v s ∂(timeVolume 0 T) ≠ ∞)
    (hv : ∀ t ≤ T, v t ≤ a + ENNReal.ofReal c * ∫⁻ s, v s ∂(timeVolume 0 t)) :
    ∀ t ≤ T, v t ≤ a * ENNReal.ofReal (Real.exp (c * t)) := by
  set φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ a * ENNReal.ofReal (Real.exp (c * t)) with hφ
  have hφm : Measurable φ := by fun_prop
  have hexp : ∀ t : ℝ≥0, a + ENNReal.ofReal c * ∫⁻ s, φ s ∂(timeVolume 0 t) = φ t := fun t ↦ by
    simp only [hφ]
    rw [lintegral_const_mul _ (by fun_prop), ← one_add_mul_lintegral_exp hc t]
    ring
  have hw : ∀ t ≤ T, v t - φ t ≤
      ENNReal.ofReal c * ∫⁻ s, (v s - φ s) ∂(timeVolume 0 t) := fun t ht ↦ by
    rw [tsub_le_iff_left]
    calc v t ≤ a + ENNReal.ofReal c * ∫⁻ s, v s ∂(timeVolume 0 t) := hv t ht
      _ ≤ a + ENNReal.ofReal c * ∫⁻ s, (φ s + (v s - φ s)) ∂(timeVolume 0 t) := by
          gcongr
          exact le_add_tsub
      _ = φ t + ENNReal.ofReal c * ∫⁻ s, (v s - φ s) ∂(timeVolume 0 t) := by
          rw [lintegral_add_left hφm, mul_add, ← add_assoc, hexp t]
  have hwT : ∫⁻ s, (v s - φ s) ∂(timeVolume 0 T) ≠ ∞ :=
    ne_top_of_le_ne_top hvT (lintegral_mono fun s ↦ tsub_le_self)
  intro t ht
  exact tsub_eq_zero_iff_le.1
    (eq_zero_of_le_mul_lintegral_timeVolume (v := fun t ↦ v t - φ t) ENNReal.ofReal_ne_top hwT hw
      t ht)

end Gronwall

section Solution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}

/-- The inequality `|x + y|² ≤ 2|x|² + 2|y|²`, in `ℝ≥0∞`. -/
private lemma enorm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [norm_add_le x y, norm_nonneg (x + y), norm_nonneg x, norm_nonneg y,
      sq_nonneg (‖x‖ - ‖y‖)]
  rw [← ofReal_norm, ← ofReal_norm x, ← ofReal_norm y, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc ENNReal.ofReal (‖x + y‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- The second moments of a jointly measurable process with `E ∫_0^T |X_t|² dt < ∞` have a finite
integral on `[0, T]`. -/
private lemma lintegral_lintegral_sq_lt_top_swap [SFinite P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable (Function.uncurry X))
    (hX2 : ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) :
    ∫⁻ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) < ∞ := by
  have hm : Measurable (Function.uncurry fun t ω ↦ ‖X t ω‖ₑ ^ 2) := hX.enorm.pow_const 2
  rwa [lintegral_lintegral_swap hm.aemeasurable]

/-- **Stability in the initial value**: let `B` be an `m`-dimensional Brownian motion for `ℱ`, and
let `b` and `σ` be measurable, with linear growth (5.2.1) and Lipschitz (5.2.2) in `x` for `t ≤ T`.
If `X₁` and `X₂` solve `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` on `[0, T]` from `Z₁` and `Z₂`, then
`E|X₁(t) - X₂(t)|² ≤ 2 e^{4(1+T)D²T} E|Z₁ - Z₂|²` for `t ≤ T`. -/
theorem lintegral_norm_sub_sq_le_of_isSDESolution (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z₁ Z₂ : Ω → EuclideanSpace ℝ (Fin n)} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (h₁ : IsSDESolution X₁ b σ Z₁ B ℱ P T)
    (h₂ : IsSDESolution X₂ b σ Z₂ B ℱ P T) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (2 * Real.exp (4 * (1 + T) * D ^ 2 * T)) *
        ∫⁻ ω, ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  set c : ℝ := 4 * (1 + T) * D ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- the estimate `v(t) ≤ 2 E|Z₁ - Z₂|² + c ∫_0^t v`
  have hest : ∀ t ≤ T, ∫⁻ ω, ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 ∂P ≤
      2 * ∫⁻ ω, ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 ∂P + ENNReal.ofReal c *
        ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := fun t ht ↦ by
    have hW : ∀ {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin n)},
        IsSDESolution X b σ Z B ℱ P T → ∀ i, (fun ω ↦ (X t ω - Z ω) i) =ᵐ[P] fun ω ↦
          (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) ω i + ∫ s, b s (X s ω) i ∂(timeVolume 0 t) +
            ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) ω := by
      intro X Z h i
      filter_upwards [h.ae_eq t ht i] with ω hω
      simp only [PiLp.sub_apply, PiLp.zero_apply, hω]
      ring
    have hd := lintegral_norm_sub_sq_le_of_sde hB hb hσ hC hD h₁.measurable h₁.adapted
      h₁.lintegral_sq_lt_top h₂.measurable h₂.adapted h₂.lintegral_sq_lt_top ht
      (hW h₁) (hW h₂)
    have hm : Measurable fun ω ↦ 2 * ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 :=
      ((hZ₁.sub hZ₂).enorm.pow_const 2).const_mul 2
    calc ∫⁻ ω, ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 +
            2 * ‖(X₁ t ω - Z₁ ω) - (X₂ t ω - Z₂ ω)‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          have h := enorm_add_sq_le (Z₁ ω - Z₂ ω) ((X₁ t ω - Z₁ ω) - (X₂ t ω - Z₂ ω))
          rwa [show Z₁ ω - Z₂ ω + ((X₁ t ω - Z₁ ω) - (X₂ t ω - Z₂ ω)) = X₁ t ω - X₂ t ω by
            abel] at h
      _ = 2 * ∫⁻ ω, ‖Z₁ ω - Z₂ ω‖ₑ ^ 2 ∂P +
            2 * ∫⁻ ω, ‖(X₁ t ω - Z₁ ω) - (X₂ t ω - Z₂ ω)‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ _ := by
          have h2 : 2 * ENNReal.ofReal (2 * (1 + T) * D ^ 2) = ENNReal.ofReal c := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), hc]
            congr 1
            ring
          refine add_le_add le_rfl ((mul_le_mul_right hd 2).trans_eq ?_)
          rw [← mul_assoc, h2]
  -- `∫_0^T v < ∞`
  have hvT : ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) ≠ ∞ := by
    have h1 := lintegral_lintegral_sq_lt_top_swap h₁.measurable h₁.lintegral_sq_lt_top
    have h2 := lintegral_lintegral_sq_lt_top_swap h₂.measurable h₂.lintegral_sq_lt_top
    have hm1 : Measurable fun s ↦ ∫⁻ ω, ‖X₁ s ω‖ₑ ^ 2 ∂P :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ≥0 × Ω ↦ ‖X₁ p.1 p.2‖ₑ ^ 2)
        (h₁.measurable.enorm.pow_const 2)
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (a := 2) ENNReal.ofNat_ne_top h1.ne,
        ENNReal.mul_ne_top (a := 2) ENNReal.ofNat_ne_top h2.ne⟩) ?_
    rw [← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top, ← lintegral_add_left (hm1.const_mul 2)]
    refine lintegral_mono fun s ↦ ?_
    have hm : Measurable fun ω ↦ 2 * ‖X₁ s ω‖ₑ ^ 2 :=
      (h₁.measurable.of_uncurry_left.enorm.pow_const 2).const_mul 2
    calc ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖X₁ s ω‖ₑ ^ 2 + 2 * ‖X₂ s ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          have h := enorm_add_sq_le (X₁ s ω) (-X₂ s ω)
          rwa [← sub_eq_add_neg, enorm_neg] at h
      _ = _ := by
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (le_mul_exp_of_le_add_mul_lintegral_timeVolume hc0 hvT hest t ht).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_right_comm]
  gcongr

/-- **A solution on `[0, T]` is a solution on every shorter interval `[0, S]`.** -/
theorem IsSDESolution.mono {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T) {S : ℝ≥0}
    (hS : S ≤ T) : IsSDESolution X b σ Z B ℱ P S where
  measurable := hX.measurable
  adapted := hX.adapted
  ae_continuousOn := hX.ae_continuousOn.mono fun _ h ↦ h.mono (Set.Icc_subset_Icc_right hS)
  lintegral_sq_lt_top := (lintegral_mono fun _ ↦
    lintegral_mono' (timeVolume_zero_mono hS) le_rfl).trans_lt hX.lintegral_sq_lt_top
  measurable_drift := hX.measurable_drift
  adapted_drift := hX.adapted_drift
  ae_lintegral_drift_lt_top i := by
    filter_upwards [hX.ae_lintegral_drift_lt_top i] with ω hω
    exact (lintegral_mono' (timeVolume_zero_mono hS) le_rfl).trans_lt hω
  mem_itoClassW i j := by
    obtain ⟨hm, ha, hsq⟩ := hX.mem_itoClassW i j
    refine ⟨hm, ha, ?_⟩
    filter_upwards [hsq] with ω hω
    exact (lintegral_mono' (timeVolume_zero_mono hS) le_rfl).trans_lt hω
  ae_eq t ht := hX.ae_eq t (ht.trans hS)

/-- **A solution is square integrable at each time**: if `E|Z|² < ∞`, a solution `X` on `[0, T]`
from `Z` has `E|X_t|² < ∞` for `t ≤ T`. -/
theorem IsSDESolution.lintegral_norm_sq_lt_top (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable Z) (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T) {t : ℝ≥0}
    (ht : t ≤ T) : ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P < ∞ := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hd := lintegral_norm_sub_sq_le_of_sde_growth hB hb hσ hC hX.measurable hX.adapted
    hX.lintegral_sq_lt_top ht (hX.ae_eq t ht)
  -- the right side of the estimate is finite
  have hfin : ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖X s ω‖) ^ 2) ∂P ∂(timeVolume 0 t) < ∞ := by
    have h1 := lintegral_lintegral_sq_lt_top_swap hX.measurable hX.lintegral_sq_lt_top
    have h1t : ∫⁻ s, ∫⁻ ω, ‖X s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) < ∞ :=
      (lintegral_mono' (timeVolume_zero_mono ht) le_rfl).trans_lt h1
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal ((1 + ‖x‖) ^ 2) ≤ 2 + 2 * ‖x‖ₑ ^ 2 := fun x ↦ by
      rw [← ofReal_norm x, ← ENNReal.ofReal_pow (norm_nonneg _)]
      generalize ‖x‖ = r
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (1 - r)]
    calc ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖X s ω‖) ^ 2) ∂P ∂(timeVolume 0 t)
        ≤ ∫⁻ s, (2 + 2 * ∫⁻ ω, ‖X s ω‖ₑ ^ 2 ∂P) ∂(timeVolume 0 t) := by
          refine lintegral_mono fun s ↦ (lintegral_mono fun ω ↦ hpt (X s ω)).trans_eq ?_
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ = 2 * timeVolume 0 t Set.univ + 2 * ∫⁻ s, ∫⁻ ω, ‖X s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ < ∞ := ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _),
            ENNReal.mul_lt_top ENNReal.ofNat_lt_top h1t⟩
  have hdfin : ∫⁻ ω, ‖X t ω - Z ω‖ₑ ^ 2 ∂P < ∞ :=
    hd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hm : Measurable fun ω ↦ 2 * ‖Z ω‖ₑ ^ 2 := (hZ.enorm.pow_const 2).const_mul 2
  calc ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖Z ω‖ₑ ^ 2 + 2 * ‖X t ω - Z ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h := enorm_add_sq_le (Z ω) (X t ω - Z ω)
        rwa [add_sub_cancel] at h
    _ = 2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖X t ω - Z ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hZ2,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top hdfin⟩

end Solution

section Coefficients

variable {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {D : ℝ}

/-- The square root of a sum of squares is the norm of the family in `ℓ²`. -/
private lemma sqrt_sum_sum_sq_eq_norm (q : Fin n → Fin m → ℝ) :
    Real.sqrt (∑ i, ∑ j, q i j ^ 2) =
      ‖(WithLp.toLp 2 fun p : Fin n × Fin m ↦ q p.1 p.2 : EuclideanSpace ℝ (Fin n × Fin m))‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp

/-- **The Lipschitz condition (7.1.5) gives linear growth (5.2.1)**, for coefficients that do not
depend on time. -/
theorem exists_growth_of_lipschitz
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖) :
    ∃ C : ℝ, ∀ x, ‖b x‖ + Real.sqrt (∑ i, ∑ j, σ x i j ^ 2) ≤ C * (1 + ‖x‖) := by
  set s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin m) :=
    fun x ↦ WithLp.toLp 2 fun p ↦ σ x p.1 p.2 with hs
  have hsub : ∀ x y, Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) = ‖s x - s y‖ := fun x y ↦ by
    rw [sqrt_sum_sum_sq_eq_norm fun i j ↦ σ x i j - σ y i j]
    rfl
  refine ⟨‖b 0‖ + ‖s 0‖ + |D|, fun x ↦ ?_⟩
  have h := hD x 0
  rw [hsub, sub_zero] at h
  rw [sqrt_sum_sum_sq_eq_norm]
  have h1 : ‖b x‖ ≤ ‖b x - b 0‖ + ‖b 0‖ := by simpa using norm_add_le (b x - b 0) (b 0)
  have h2 : ‖s x‖ ≤ ‖s x - s 0‖ + ‖s 0‖ := by simpa using norm_add_le (s x - s 0) (s 0)
  have h3 : D * ‖x‖ ≤ |D| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg x)
  have h4 : 0 ≤ (‖b 0‖ + ‖s 0‖) * ‖x‖ := by positivity
  change ‖b x‖ + ‖s x‖ ≤ _
  nlinarith [abs_nonneg D]

/-- **The Lipschitz condition (7.1.5) gives measurability**: the coefficients, as functions of time
and space that do not depend on time, are measurable. -/
theorem measurable_of_lipschitz
    (hD : ∀ x y, ‖b x - b y‖ + Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ D * ‖x - y‖) :
    Measurable (Function.uncurry fun _ : ℝ≥0 ↦ b) ∧
      Measurable (Function.uncurry fun _ : ℝ≥0 ↦ σ) := by
  have hDle : ∀ x y : EuclideanSpace ℝ (Fin n), D * ‖x - y‖ ≤ D.toNNReal * ‖x - y‖ := fun x y ↦
    mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal D) (norm_nonneg _)
  have hb : LipschitzWith D.toNNReal b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    linarith [hD x y, hDle x y, Real.sqrt_nonneg (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2)]
  have hσ : ∀ i j, LipschitzWith D.toNNReal fun x ↦ σ x i j := fun i j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 : |σ x i j - σ y i j| ≤ Real.sqrt (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        calc (σ x i j - σ y i j) ^ 2 ≤ ∑ j, (σ x i j - σ y i j) ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ (σ x i j - σ y i j) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ i, ∑ j, (σ x i j - σ y i j) ^ 2 :=
              Finset.single_le_sum (f := fun i ↦ ∑ j, (σ x i j - σ y i j) ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [Real.dist_eq, dist_eq_norm]
      linarith [hD x y, hDle x y, norm_nonneg (b x - b y)]
  refine ⟨hb.continuous.measurable.comp measurable_snd, ?_⟩
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  exact (hσ i j).continuous.measurable.comp measurable_snd

end Coefficients

end AnalysisBase.Stochastic
