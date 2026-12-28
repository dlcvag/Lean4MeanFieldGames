/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Interface.GaussianHermite
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.BrownianMotionMoments

/-!
# The fourth moment of the increments of Brownian motion

Øksendal, *Stochastic Differential Equations*, (2.2.14), p. 14 (Exercise 2.8): for an
`n`-dimensional Brownian motion `B`,
`E[|B_t - B_s|⁴] = n (n + 2) |t - s|²`,
so that, by the remark on p. 15, Brownian motion satisfies Kolmogorov's condition (2.2.13) with
`α = 4`, `D = n (n + 2)` and `β = 1`.

The coordinates `Zᵢ = B_t^{(i)} - B_s^{(i)}` of an increment are independent centred Gaussians
with variance `v = |t - s|`, and `|B_t - B_s|⁴ = (∑ᵢ Zᵢ²)² = ∑ᵢ ∑ⱼ Zᵢ² Zⱼ²`. The diagonal terms
have mean `E[Zᵢ⁴] = 3 v²`, the fourth moment of a centred Gaussian, which comes from the
orthogonality of the Hermite polynomial `H₂(x) = x² - 1` under the standard Gaussian (through
`AnalysisBase.Interface.GaussianHermite`): `E[(Z² - 1)²] = 2` for a standard Gaussian `Z`, so
`E[Z⁴] = 3`. The other terms have mean `E[Zᵢ²] E[Zⱼ²] = v²` by independence. The sum is
`3 n v² + n (n - 1) v² = n (n + 2) v²`.

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four`: `|B_t - B_s|⁴` is
  integrable.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_pow_four`:
  `E[|B_t - B_s|⁴] = n (n + 2) (t - s)²` ((2.2.14)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.isKolmogorovProcess`: with measurable values `B t`,
  `B` is a Kolmogorov process with exponents `4` and `2` and constant `n (n + 2)` (p. 15).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Moments of a centred Gaussian -/

/-- Every power is integrable for a centred Gaussian distribution. -/
private lemma integrable_pow_gaussianReal_zero (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  have h : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) k
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  refine h.integrable_norm_pow'.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [norm_pow]

/-- The second moment of a centred Gaussian is its variance: `E[X²] = v` for `X ∼ N(0, v)`. -/
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp [integral_id_gaussianReal])
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

/-- The fourth moment of a standard Gaussian: `E[Z⁴] = 3`, from `E[(Z² - 1)²] = 2`, the
orthogonality of the Hermite polynomial `H₂(x) = x² - 1` under the standard Gaussian. -/
private lemma integral_pow_four_gaussianReal_zero_one :
    ∫ z, z ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hH : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
    intro x
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.derivative_X, map_one]
    ring
  have h22 : ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 := by
    calc ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)
        = ∫ x, Polynomial.aeval x (Polynomial.hermite 2) *
            Polynomial.aeval x (Polynomial.hermite 2) ∂(gaussianReal 0 1) := by
          congr 1
          funext x
          rw [hH]
          ring
      _ = 2 := by
          rw [Upstream.integral_hermite_mul_hermite_gaussianReal]
          simp
  have h2 : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using integral_sq_gaussianReal_zero 1
  have hi4 := integrable_pow_gaussianReal_zero 1 4
  have hi2 := integrable_pow_gaussianReal_zero 1 2
  have hexp : ∫ z, (z ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, z ^ 4 ∂(gaussianReal 0 1) - 2 * ∫ z, z ^ 2 ∂(gaussianReal 0 1) + 1 := by
    have e : (fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) = fun z ↦ (z ^ 4 - 2 * z ^ 2) + 1 := by
      funext z
      ring
    have hi42 : Integrable (fun z : ℝ ↦ z ^ 4 - 2 * z ^ 2) (gaussianReal 0 1) :=
      hi4.sub (hi2.const_mul 2)
    rw [e, integral_add hi42 (integrable_const 1), integral_sub hi4 (hi2.const_mul 2),
      integral_const_mul]
    simp
  linarith

/-- The fourth moment of a centred Gaussian: `E[X⁴] = 3 v²` for `X ∼ N(0, v)`. -/
private lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hmap : (gaussianReal 0 1).map (fun z ↦ Real.sqrt v * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (measurable_const_mul _).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable]
  have e : (fun z : ℝ ↦ (Real.sqrt v * z) ^ 4) = fun z ↦ (v : ℝ) ^ 2 * z ^ 4 := by
    funext z
    rw [mul_pow, show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring,
      Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [e, integral_const_mul, integral_pow_four_gaussianReal_zero_one]
  ring

/-! ### Sums of squares of independent centred Gaussians -/

/-- For `n` centred Gaussians `Zᵢ` with variance `v` whose squares are pairwise independent,
`E[(∑ᵢ Zᵢ²)²] = n (n + 2) v²`. -/
private lemma integral_sum_sq_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n → Ω → ℝ} {v : ℝ≥0}
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 v) P)
    (hind : ∀ i j, i ≠ j → IndepFun (fun ω ↦ Z i ω ^ 2) (fun ω ↦ Z j ω ^ 2) P) :
    ∫ ω, (∑ i, Z i ω ^ 2) ^ 2 ∂P = n * (n + 2) * (v : ℝ) ^ 2 := by
  have h2 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = v := by
    intro i
    rw [← integral_sq_gaussianReal_zero v]
    exact (hlaw i).integral_comp
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
  have h4 : ∀ i, ∫ ω, Z i ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
    intro i
    rw [← integral_pow_four_gaussianReal_zero v]
    exact (hlaw i).integral_comp
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable
  have hL2 : ∀ i, MemLp (fun ω ↦ Z i ω ^ 2) 2 P := by
    intro i
    have hsq : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
      rw [memLp_two_iff_integrable_sq
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
      refine (integrable_pow_gaussianReal_zero v 4).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    exact (hlaw i).memLp_comp hsq
  have hint : ∀ i j, Integrable (fun ω ↦ Z i ω ^ 2 * Z j ω ^ 2) P :=
    fun i j ↦ (hL2 i).integrable_mul (hL2 j)
  have hij : ∀ i j, ∫ ω, Z i ω ^ 2 * Z j ω ^ 2 ∂P =
      (v : ℝ) ^ 2 + if i = j then 2 * (v : ℝ) ^ 2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have e : (fun ω ↦ Z i ω ^ 2 * Z i ω ^ 2) = fun ω ↦ Z i ω ^ 4 := by
        funext ω
        ring
      rw [e, h4]
      simp
      ring
    · rw [(hind i j h).integral_fun_mul_eq_mul_integral
        (hL2 i).aestronglyMeasurable (hL2 j).aestronglyMeasurable, h2, h2]
      simp [h]
      ring
  calc ∫ ω, (∑ i, Z i ω ^ 2) ^ 2 ∂P = ∫ ω, ∑ i, ∑ j, Z i ω ^ 2 * Z j ω ^ 2 ∂P := by
        congr 1
        funext ω
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∫ ω, Z i ω ^ 2 * Z j ω ^ 2 ∂P := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
    _ = ∑ i : Fin n, ∑ j : Fin n, ((v : ℝ) ^ 2 + if i = j then 2 * (v : ℝ) ^ 2 else 0) := by
        simp_rw [hij]
    _ = n * (n + 2) * (v : ℝ) ^ 2 := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
        ring

/-! ### The fourth moment of an increment -/

/-- The fourth power of the length of an increment of an `n`-dimensional pre-Brownian motion is
integrable. -/
theorem IsPreBrownianMotion.integrable_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    Integrable (fun ω ↦ ‖B t ω - B s ω‖ ^ 4) P := by
  have hP := hB.isProbabilityMeasure
  have h4 : MemLp (fun ω ↦ B t ω - B s ω) ((4 : ℕ) : ℝ≥0∞) P :=
    (hB.memLp_eval t (ENNReal.natCast_ne_top 4)).sub (hB.memLp_eval s (ENNReal.natCast_ne_top 4))
  exact h4.integrable_norm_pow'

/-- (2.2.14): `E[|B_t - B_s|⁴] = n(n + 2)|t - s|²` for an `n`-dimensional pre-Brownian motion. -/
theorem IsPreBrownianMotion.integral_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 4 ∂P = n * (n + 2) * ((t : ℝ) - s) ^ 2 := by
  have hP := hB.isProbabilityMeasure
  have hlaw : ∀ i, HasLaw (fun ω ↦ B t ω i - B s ω i)
      (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P := by
    intro i
    have h := (hB.isPreBrownianReal_coord i).hasLaw_sub t s
    convert h using 1
    all_goals first
      | rfl
      | (funext ω; simp only [Pi.sub_apply]; ring)
  have hφ : Measurable fun f : ℝ≥0 → ℝ ↦ (f t - f s) ^ 2 :=
    ((measurable_pi_apply t).sub (measurable_pi_apply s)).pow_const 2
  have hind : ∀ i j, i ≠ j → IndepFun (fun ω ↦ (B t ω i - B s ω i) ^ 2)
      (fun ω ↦ (B t ω j - B s ω j) ^ 2) P :=
    fun i j hij ↦ (hB.iIndepFun_coord.indepFun hij).comp hφ hφ
  have hnorm : ∀ ω, ‖B t ω - B s ω‖ ^ 4 = (∑ i, (B t ω i - B s ω i) ^ 2) ^ 2 := by
    intro ω
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, EuclideanSpace.real_norm_sq_eq]
    simp
  simp_rw [hnorm]
  rw [integral_sum_sq_sq_of_hasLaw (Z := fun i ω ↦ B t ω i - B s ω i) hlaw hind, coe_nndist,
    Real.dist_eq, sq_abs]

/-! ### Kolmogorov's condition -/

/-- An `n`-dimensional pre-Brownian motion whose values `B t` are measurable satisfies
Kolmogorov's condition (2.2.13) with `α = 4`, `D = n(n + 2)` and `β = 1`: Mathlib's
`IsKolmogorovProcess B P 4 2 (n (n + 2))` (Øksendal, p. 15). -/
theorem IsPreBrownianMotion.isKolmogorovProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (hBm : ∀ t, Measurable (B t)) :
    IsKolmogorovProcess B P 4 2 (n * (n + 2)) := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hBm (fun s t ↦ ?_) (by norm_num)
    (by norm_num)
  have hpt : ∀ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) = ENNReal.ofReal (‖B s ω - B t ω‖ ^ 4) := by
    intro ω
    rw [ENNReal.rpow_ofNat, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hB.integrable_norm_sub_pow_four t s)
    (ae_of_all _ fun ω ↦ by positivity), hB.integral_norm_sub_pow_four t s]
  refine le_of_eq ?_
  rw [ENNReal.rpow_ofNat, edist_dist, NNReal.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), sq_abs]
  congr 1

end AnalysisBase.Stochastic
