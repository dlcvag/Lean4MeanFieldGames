/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.ApproximateLimits
import AnalysisBase.Lp.ApproximateContinuity
import AnalysisBase.Spec.Lp.Approximate

/-!
# Approximate differentiability

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Section 6.1.3: Definition 6.1 and Theorem 6.3 (pp. 262–263).

* `AnalysisBase.Lp.HasApproxFDerivAt f L x` (Definition 6.1, p. 262): the continuous linear map
  `L : ℝ^n →L[ℝ] ℝ^m` is an approximate derivative of `f : ℝ^n → ℝ^m` at `x ∈ ℝ^n`, stated without
  division by zero as Lebesgue density `0` at `x` (with respect to closed balls `B(x, r)`) of
  `{y | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}` for every `ε > 0` (the unpacked condition `(⋆)` on
  p. 262).
* `AnalysisBase.Lp.ApproxDifferentiableAt f x` (Definition 6.1, p. 262): `f` is approximately
  differentiable at `x`, i.e. `∃ L, HasApproxFDerivAt f L x`.
* `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit`: equivalence between `HasApproxFDerivAt`
  and `AnalysisBase.Lp.HasApproxLimit` applied to the difference quotient punctured at `y = x`.
* `AnalysisBase.Lp.HasApproxFDerivAt.unique` (Theorem 6.3, first assertion, p. 262): an approximate
  derivative at `x`, if it exists, is unique.
* `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet` and
  `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero` (Theorem 6.3, second assertion, p. 262): if `{f = 0}`
  is `ℒⁿ`-measurable (in particular when `f` is `ℒⁿ`-measurable, `AEMeasurable f volume`), then
  `HasApproxFDerivAt f 0 x` holds for `ℒⁿ`-a.e. `x ∈ {f = 0}`.
* `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt` (Theorem 6.3, unconditional locality, p. 262):
  for arbitrary `f : ℝ^n → ℝ^m` (without measurability), at `ℒⁿ`-a.e. `x` with `f x = 0`, any
  approximate derivative `L` of `f` at `x` satisfies `L = 0`.

## Mathematical notes on fidelity

1. **Avoiding division by zero at `y = x` and behaviour at `n = 0`.** Definition 6.1 writes
   `ap lim_{y → x} |f(y) - f(x) - L(y - x)| / |y - x| = 0` and immediately rewrites it on p. 262
   as `(⋆)`: `{y | |f(y) - f(x) - L(y - x)| > ε |y - x|}` has density `0` at `x` for every `ε > 0`.
   Stating `HasApproxFDerivAt` with `ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖` avoids relying on
   `0 / 0 = 0` at `y = x`, excludes `y = x` automatically (`0 < 0` is false), works uniformly for
   all `n : ℕ` (including `n = 0`, where `volume {x} = 1` and `HasApproxFDerivAt f 0 x` holds just
   like `HasFDerivAt f 0 x`), and is equivalent to `HasApproxLimit` on the punctured difference
   quotient (`hasApproxFDerivAt_iff_hasApproxLimit`).
2. **Linear maps.** Every `ℝ`-linear map `ℝ^n →ₗ[ℝ] ℝ^m` is continuous because `ℝ^n` is
   finite-dimensional (`LinearMap.toContinuousLinearMap`), so `ℝ^n →L[ℝ] ℝ^m` represents the exact
   same class of linear maps as Definition 6.1 while matching Mathlib's `HasFDerivAt`.
3. **Non-vacuity and measurability in `"ap Df = 0 ℒⁿ-a.e. on {f = 0}"`.** We do not introduce a
   total `approxFDeriv` function defaulting to `0` where `f` is not approximately differentiable,
   so `HasApproxFDerivAt f 0 x` genuinely asserts approximate differentiability at `x` with
   derivative `0`. Asserting existence (`HasApproxFDerivAt f 0 x` `ℒⁿ`-a.e. on `{f = 0}`) requires
   `{f = 0}` to be `ℒⁿ`-measurable: if `V ⊆ [0, 1] ⊆ ℝ` is a Vitali set and `f = Vᶜ.indicator 1`,
   then `{f = 0} = V` has positive outer measure, yet `volume (closedBall x r \ V) =
   volume (closedBall x r)` for every `x ∈ V` and `r > 0`, so `HasApproxFDerivAt f 0 x` fails at
   every `x ∈ V`. Under `NullMeasurableSet {x | f x = 0} volume` (and hence for every
   `ℒⁿ`-measurable `f`, as in Theorem 6.13 on p. 285), `HasApproxFDerivAt f 0 x` holds `ℒⁿ`-a.e.
   on `{f = 0}`, while unconditional locality (`HasApproxFDerivAt f L x → L = 0` `ℒⁿ`-a.e. on
   `{f = 0}`) holds for arbitrary `f` with no measurability assumption.
-/

set_option autoImplicit false

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Pointwise

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- If `L` is an approximate derivative of `f` at `x`, then `f` is approximately differentiable at
`x`. -/
theorem HasApproxFDerivAt.approxDifferentiableAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasApproxFDerivAt f L x) :
    ApproxDifferentiableAt f x :=
  ⟨L, h⟩

/-- Equivalence between `HasApproxFDerivAt` and `HasApproxLimit` (Evans–Gariepy, Definition 6.1,
p. 262, and Definition 1.27, p. 56) applied to the difference quotient punctured at `y = x` (where
`‖y - x‖⁻¹` is evaluated only for `y ≠ x`, avoiding division by zero). For `y ≠ x`,
`‖‖y - x‖⁻¹ • (f y - f x - L (y - x)) - 0‖ = ‖f y - f x - L (y - x)‖ / ‖y - x‖`. -/
theorem hasApproxFDerivAt_iff_hasApproxLimit {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    HasApproxFDerivAt f L x ↔
      HasApproxLimit
        (fun y => if y = x then 0 else ‖y - x‖⁻¹ • (f y - f x - L (y - x))) x 0 := by
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun r => ENNReal.div_le_div_right (measure_mono ?_) _)
    rintro y ⟨hyr, hyε⟩
    refine ⟨hyr, ?_⟩
    simp only [Set.mem_ofPred_eq, sub_zero] at hyε ⊢
    by_cases hyx : y = x
    · simp [hyx] at hyε
      linarith
    · rw [ite_eq_right hyx, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hyε
      have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
      have hle : ε * ‖y - x‖ ≤ ‖f y - f x - L (y - x)‖ :=
        calc ε * ‖y - x‖ ≤ (‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right hyε hpos.le
          _ = ‖f y - f x - L (y - x)‖ := by
              rw [mul_comm _ ‖y - x‖, mul_inv_cancel_left₀ hpos.ne']
      have hlt : (ε / 2) * ‖y - x‖ < ε * ‖y - x‖ :=
        mul_lt_mul_of_pos_right (half_lt_self hε) hpos
      exact hlt.trans_le hle
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h ε hε) (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun r => ENNReal.div_le_div_right (measure_mono ?_) _)
    rintro y ⟨hyr, hyε⟩
    refine ⟨hyr, ?_⟩
    simp only [Set.mem_ofPred_eq, sub_zero] at hyε ⊢
    have hyx : y ≠ x := by
      rintro rfl
      simp at hyε
    rw [ite_eq_right hyx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    calc ε = ‖y - x‖⁻¹ * (ε * ‖y - x‖) := by
          rw [mul_comm ε, inv_mul_cancel_left₀ hpos.ne']
      _ ≤ ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ :=
          mul_le_mul_of_nonneg_left hyε.le (inv_nonneg.mpr hpos.le)

/-- Classical Fréchet differentiability at `x` implies approximate differentiability at `x` with
the same linear derivative. -/
theorem HasFDerivAt.hasApproxFDerivAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasFDerivAt f L x) :
    HasApproxFDerivAt f L x := by
  intro ε hε
  rcases Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp h.isLittleO hε) with ⟨ρ, hρ, hball⟩
  refine tendsto_const_nhds.congr' ?_
  have hsmall : Ioo (0 : ℝ) ρ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, mem_Iio.mpr hρ, fun r ⟨hr1, hr0⟩ => ⟨hr0, hr1⟩⟩
  filter_upwards [hsmall] with r ⟨_, hrρ⟩
  have hempty : closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖} = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_closedBall, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and, not_lt]
    intro hyr
    exact hball (lt_of_le_of_lt hyr hrρ)
  rw [hempty]
  simp

/-- Approximate differentiability at `x` implies approximate continuity at `x`. -/
theorem HasApproxFDerivAt.approxContinuousAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasApproxFDerivAt f L x) :
    ApproxContinuousAt f x := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h 1 one_pos)
    (Eventually.of_forall fun _ => zero_le) ?_
  set ρ : ℝ := min (ε / 2) (ε / (2 * (‖L‖ + 1)))
  have hρ : 0 < ρ := by
    have hL : 0 ≤ ‖L‖ := norm_nonneg L
    positivity
  have hsmall : Ioo (0 : ℝ) ρ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, mem_Iio.mpr hρ, fun r ⟨hr1, hr0⟩ => ⟨hr0, hr1⟩⟩
  filter_upwards [hsmall] with r ⟨hr0, hrρ⟩
  refine ENNReal.div_le_div_right (measure_mono ?_) _
  rintro y ⟨hyr, hyε⟩
  refine ⟨hyr, ?_⟩
  simp only [Set.mem_ofPred_eq, one_mul] at hyε ⊢
  have hyx_le : ‖y - x‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hyr
  have hr1 : r < ε / 2 := lt_of_lt_of_le hrρ (min_le_left _ _)
  have hr2 : r < ε / (2 * (‖L‖ + 1)) := lt_of_lt_of_le hrρ (min_le_right _ _)
  have hLy : ‖L (y - x)‖ ≤ ε / 2 := by
    have hpos : 0 < 2 * (‖L‖ + 1) := by linarith [norm_nonneg L]
    have hrL : r * (2 * (‖L‖ + 1)) < ε := (lt_div_iff₀ hpos).mp hr2
    calc ‖L (y - x)‖ ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm (y - x)
      _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hyx_le (norm_nonneg L)
      _ ≤ (‖L‖ + 1) * r := by nlinarith [hr0]
      _ ≤ ε / 2 := by linarith
  have htri : ‖f y - f x‖ ≤ ‖f y - f x - L (y - x)‖ + ‖L (y - x)‖ := by
    calc ‖f y - f x‖ = ‖(f y - f x - L (y - x)) + L (y - x)‖ := by congr 1; abel
      _ ≤ ‖f y - f x - L (y - x)‖ + ‖L (y - x)‖ := norm_add_le _ _
  linarith

/-- Sector-ball helper for a nonzero continuous linear map `D`: there exist `v`, `a > 0`, and
`δ > 0` such that for every `x` and `r > 0`, the rescaled ball `closedBall (x + r • v) (r * δ)` is
contained in `closedBall x r` and satisfies `(a / 3) * ‖y - x‖ < ‖D (y - x)‖` on it. -/
private theorem exists_sector_closedBall_of_ne_zero {n m : ℕ} {D : E n →L[ℝ] E m} (hD : D ≠ 0) :
    ∃ (v : E n) (a δ : ℝ), 0 < a ∧ 0 < δ ∧
      ∀ (x : E n) {r : ℝ}, 0 < r → ∀ ⦃y : E n⦄, y ∈ closedBall (x + r • v) (r * δ) →
        y ∈ closedBall x r ∧ (a / 3) * ‖y - x‖ < ‖D (y - x)‖ := by
  have hex : ∃ u : E n, D u ≠ 0 := by
    by_contra! h
    exact hD (ContinuousLinearMap.ext h)
  rcases hex with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (map_zero D)
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set v : E n := (2 * ‖u‖)⁻¹ • u
  have hv_norm : ‖v‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), mul_inv,
      mul_assoc, inv_mul_cancel₀ hunorm.ne', mul_one, one_div]
  have hDv_ne : D v ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero (by positivity)) hu
  set a : ℝ := ‖D v‖
  have ha : 0 < a := norm_pos_iff.mpr hDv_ne
  set δ : ℝ := min (1 / 4) (a / (2 * (‖D‖ + 1)))
  have hδ : 0 < δ := by
    have hDnn : 0 ≤ ‖D‖ := norm_nonneg D
    positivity
  refine ⟨v, a, δ, ha, hδ, ?_⟩
  intro x r hr y hy
  have hy_sub : ‖y - (x + r • v)‖ ≤ r * δ := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_op : δ ≤ a / (2 * (‖D‖ + 1)) := min_le_right _ _
  have hyx_le : ‖y - x‖ ≤ r := by
    calc ‖y - x‖ = ‖(y - (x + r • v)) + r • v‖ := by congr 1; abel
      _ ≤ ‖y - (x + r • v)‖ + ‖r • v‖ := norm_add_le _ _
      _ ≤ r * δ + r * (1 / 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv_norm]
        linarith
      _ ≤ r * (1 / 4) + r * (1 / 2) := by nlinarith
      _ ≤ r := by linarith
  have hyr : y ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hyx_le
  have hD_err : ‖D (y - (x + r • v))‖ ≤ r * (a / 2) := by
    have hpos : 0 < 2 * (‖D‖ + 1) := by linarith [norm_nonneg D]
    have hmul : δ * (2 * (‖D‖ + 1)) ≤ a := (le_div_iff₀ hpos).mp hδ_op
    calc ‖D (y - (x + r • v))‖ ≤ ‖D‖ * ‖y - (x + r • v)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * (r * δ) := mul_le_mul_of_nonneg_left hy_sub (norm_nonneg D)
      _ ≤ (‖D‖ + 1) * (r * δ) := by nlinarith [hr, hδ]
      _ ≤ r * (a / 2) := by nlinarith
  have hD_rv : ‖D (r • v)‖ = r * a := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hD_low : r * (a / 2) ≤ ‖D (y - x)‖ := by
    have htri : ‖D (r • v)‖ ≤ ‖D (y - x)‖ + ‖D (y - (x + r • v))‖ := by
      calc ‖D (r • v)‖ = ‖D ((y - x) - (y - (x + r • v)))‖ := by congr 2; abel
        _ = ‖D (y - x) - D (y - (x + r • v))‖ := by rw [map_sub]
        _ ≤ ‖D (y - x)‖ + ‖D (y - (x + r • v))‖ := norm_sub_le _ _
    linarith
  have hstrict : (a / 3) * ‖y - x‖ < r * (a / 2) := by
    have : (a / 3) * ‖y - x‖ ≤ (a / 3) * r :=
      mul_le_mul_of_nonneg_left hyx_le (by positivity)
    have : (a / 3) * r < r * (a / 2) := by nlinarith
    linarith
  exact ⟨hyr, hstrict.trans_le hD_low⟩

/-- **Uniqueness of approximate derivatives** (Evans–Gariepy, Theorem 6.3, first assertion,
p. 262): if `L` and `L'` are both approximate derivatives of `f : ℝ^n → ℝ^m` at `x ∈ ℝ^n`, then
`L = L'`. -/
theorem HasApproxFDerivAt.unique {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : HasApproxFDerivAt f L x) (h' : HasApproxFDerivAt f L' x) : L = L' := by
  by_contra hne
  rcases exists_sector_closedBall_of_ne_zero (sub_ne_zero.mpr hne) with
    ⟨v, a, δ, ha, hδ, hsector⟩
  set ε : ℝ := a / 6
  have hε : 0 < ε := by positivity
  have hsum : Tendsto (fun r : ℝ =>
      volume (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}) /
        volume (closedBall x r) +
      volume (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L' (y - x)‖}) /
        volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h ε hε).add (h' ε hε)
  have hge : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (δ ^ n) ≤
      volume (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}) /
        volume (closedBall x r) +
      volume (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L' (y - x)‖}) /
        volume (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have h0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr').ne'
    have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hsub : closedBall (x + r • v) (r * δ) ⊆
        (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L (y - x)‖}) ∪
        (closedBall x r ∩ {y : E n | ε * ‖y - x‖ < ‖f y - f x - L' (y - x)‖}) := by
      intro y hy
      rcases hsector x hr' hy with ⟨hyr, hD⟩
      by_contra hcon
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hcon
      have h1 := hcon.1 hyr
      have h2 := hcon.2 hyr
      have htri : ‖(L - L') (y - x)‖ ≤
          ‖f y - f x - L' (y - x)‖ + ‖f y - f x - L (y - x)‖ := by
        calc ‖(L - L') (y - x)‖ =
              ‖(f y - f x - L' (y - x)) - (f y - f x - L (y - x))‖ := by
              rw [sub_apply]
              congr 1
              abel
          _ ≤ ‖f y - f x - L' (y - x)‖ + ‖f y - f x - L (y - x)‖ := norm_sub_le _ _
      dsimp [ε] at h1 h2
      linarith
    have hvol_ball : volume (closedBall (x + r • v) (r * δ)) =
        ENNReal.ofReal (δ ^ n) * volume (closedBall x r) := by
      have hrδ : 0 ≤ r * δ := mul_nonneg hr'.le hδ.le
      rw [Measure.addHaar_closedBall' (μ := (volume : Measure (E n))) (x + r • v) hrδ,
        Measure.addHaar_closedBall' (μ := (volume : Measure (E n))) x hr'.le]
      simp only [finrank_euclideanSpace_fin]
      rw [mul_comm r δ, mul_pow, ENNReal.ofReal_mul (pow_nonneg hδ.le n), mul_assoc]
    rw [← ENNReal.add_div]
    calc ENNReal.ofReal (δ ^ n)
        = (ENNReal.ofReal (δ ^ n) * volume (closedBall x r)) / volume (closedBall x r) := by
          rw [ENNReal.mul_div_cancel_right h0 htop]
      _ = volume (closedBall (x + r • v) (r * δ)) / volume (closedBall x r) := by
          rw [hvol_ball]
      _ ≤ _ := by
          gcongr
          exact (measure_mono hsub).trans (measure_union_le _ _)
  have hle0 : ENNReal.ofReal (δ ^ n) ≤ 0 := ge_of_tendsto hsum hge
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ n) := ENNReal.ofReal_pos.mpr (pow_pos hδ n)
  exact (not_lt_of_ge hle0) hpos

/-- **Approximate derivative on `{f = 0}` for `ℒⁿ`-measurable zero sets** (Evans–Gariepy,
Theorem 6.3, second assertion, p. 262): if `{x ∈ ℝ^n | f x = 0}` is `ℒⁿ`-measurable
(`NullMeasurableSet {x | f x = 0} volume`), then `f` is approximately differentiable with
approximate derivative `0` at `ℒⁿ`-almost every `x ∈ {f = 0}`. -/
theorem ae_hasApproxFDerivAt_zero_of_nullMeasurableSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hZ : NullMeasurableSet {x | f x = 0} volume) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  set Z : Set (E n) := {x : E n | f x = 0}
  rcases hZ.exists_measurable_subset_ae_eq with ⟨Z₀, hZ₀_sub, hZ₀_meas, hZ₀_ae⟩
  have hdens :=
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure (E n))
      hZ₀_meas.compl
  rw [ae_restrict_iff'₀ hZ]
  filter_upwards [hZ₀_ae, hdens] with x hx_iff hx_dens hxZ ε hε
  have hxZ₀ : x ∈ Z₀ := hx_iff.mpr hxZ
  have hx_zero : f x = 0 := hxZ
  have hlim0 : Tendsto (fun r : ℝ =>
      volume (Z₀ᶜ ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [hxZ₀] using hx_dens
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun r => ENNReal.div_le_div_right (measure_mono ?_) _)
  rintro y ⟨hyr, hyε⟩
  refine ⟨fun hyZ₀ => ?_, hyr⟩
  have hyZ : f y = 0 := hZ₀_sub hyZ₀
  simp only [Set.mem_ofPred_eq, hx_zero, hyZ, sub_self, zero_apply, norm_zero] at hyε
  exact (not_lt_of_ge (mul_nonneg hε.le (norm_nonneg _))) hyε

/-- **Approximate derivative on `{f = 0}` for `ℒⁿ`-measurable maps** (Evans–Gariepy, Theorem 6.3,
second assertion, p. 262): if `f : ℝ^n → ℝ^m` is `ℒⁿ`-measurable (`AEMeasurable f volume`), then
`f` is approximately differentiable with approximate derivative `0` at `ℒⁿ`-almost every
`x ∈ {f = 0}`. -/
theorem ae_hasApproxFDerivAt_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AEMeasurable f volume) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x :=
  ae_hasApproxFDerivAt_zero_of_nullMeasurableSet
    (hf.nullMeasurable (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin m))))

/-- Unrestricted almost-everywhere form of `ae_hasApproxFDerivAt_zero`. -/
theorem ae_hasApproxFDerivAt_zero_of_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AEMeasurable f volume) :
    ∀ᵐ x ∂volume, f x = 0 →
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  have hZ : NullMeasurableSet {x : E n | f x = 0} volume :=
    hf.nullMeasurable (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin m)))
  exact (ae_restrict_iff'₀ hZ).mp (ae_hasApproxFDerivAt_zero hf)

private theorem eq_zero_of_hasApproxFDerivAt_of_density_one {n m : ℕ} {f : E n → E m} {x : E n}
    {L : E n →L[ℝ] E m} (hx : f x = 0) (hf' : HasApproxFDerivAt f L x)
    (hdens : Tendsto (fun r : ℝ =>
      volume ({y : E n | f y = 0} ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1)) :
    L = 0 := by
  by_contra hL
  rcases exists_sector_closedBall_of_ne_zero hL with ⟨v, a, δ, ha, hδ, hsector⟩
  set t : Set (E n) := closedBall v δ
  have ht_meas : MeasurableSet t := measurableSet_closedBall
  have ht0 : volume t ≠ 0 := (measure_closedBall_pos volume v hδ).ne'
  have httop : volume t ≠ ∞ := measure_closedBall_lt_top.ne
  have hlim1 : Tendsto (fun r : ℝ =>
      volume ({y : E n | f y = 0} ∩ ({x} + r • t)) / volume ({x} + r • t))
      (𝓝[>] 0) (𝓝 1) :=
    Measure.tendsto_addHaar_inter_smul_one_of_density_one volume {y : E n | f y = 0} x hdens t
      ht_meas ht0 httop
  set A : Set (E n) := {y : E n | (a / 3) * ‖y - x‖ < ‖f y - f x - L (y - x)‖}
  have hAdens : Tendsto (fun r : ℝ =>
      volume (A ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [inter_comm] using hf' (a / 3) (by positivity)
  have hlim0 : Tendsto (fun r : ℝ =>
      volume (A ∩ ({x} + r • t)) / volume ({x} + r • t)) (𝓝[>] 0) (𝓝 0) :=
    Measure.tendsto_addHaar_inter_smul_zero_of_density_zero volume A x hAdens t ht_meas httop
  have hle : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume ({y : E n | f y = 0} ∩ ({x} + r • t)) / volume ({x} + r • t) ≤
        volume (A ∩ ({x} + r • t)) / volume ({x} + r • t) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    refine ENNReal.div_le_div_right (measure_mono ?_) _
    rintro y ⟨hy0, hyt⟩
    refine ⟨?_, hyt⟩
    have hy_zero : f y = 0 := hy0
    have hy_ball : y ∈ closedBall (x + r • v) (r * δ) := by
      rcases Set.mem_add.mp hyt with ⟨x', hx', w, hw, rfl⟩
      rw [Set.mem_singleton_iff] at hx'
      subst x'
      rcases Set.mem_smul_set.mp hw with ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr']
      exact mul_le_mul_of_nonneg_left (by simpa [t, mem_closedBall, dist_eq_norm] using hz) hr'.le
    rcases hsector x hr' hy_ball with ⟨_, hL_gt⟩
    dsimp only [A, Set.mem_ofPred_eq]
    rwa [hy_zero, hx, sub_self, zero_sub, norm_neg]
  have h1le0 : (1 : ℝ≥0∞) ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim0 hle
  simp at h1le0

/-- **Unconditional locality of the approximate derivative on `{f = 0}`** (Evans–Gariepy,
Theorem 6.3, second assertion, p. 262): for arbitrary `f : ℝ^n → ℝ^m` (with no measurability
hypothesis on `f` or `{f = 0}`), at `ℒⁿ`-almost every `x ∈ ℝ^n` with `f x = 0`, any approximate
derivative `L` of `f` at `x` satisfies `L = 0`. -/
theorem ae_eq_zero_of_hasApproxFDerivAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ∀ᵐ x ∂volume, f x = 0 →
      ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasApproxFDerivAt f L x → L = 0 := by
  set Z : Set (E n) := {y : E n | f y = 0}
  have hdens : ∀ᵐ x ∂(volume : Measure (E n)).restrict Z,
      Tendsto (fun r : ℝ => volume (Z ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 1) :=
    Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (E n)) Z
  set N : Set (E n) :=
    {x : E n | ¬ Tendsto (fun r : ℝ => volume (Z ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1)}
  have hN0 : ((volume : Measure (E n)).restrict Z) N = 0 := hdens
  set U : Set (E n) := toMeasurable ((volume : Measure (E n)).restrict Z) N
  have hU_meas : MeasurableSet U := measurableSet_toMeasurable _ _
  have hNU : N ⊆ U := subset_toMeasurable _ _
  have hUZ : volume (U ∩ Z) = 0 := by
    rw [← Measure.restrict_apply hU_meas, measure_toMeasurable]
    exact hN0
  rw [ae_iff]
  refine measure_mono_null ?_ hUZ
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall] at hx
  rcases hx with ⟨hx0, L, hL, hLne⟩
  refine ⟨hNU fun hxdens => hLne ?_, hx0⟩
  exact eq_zero_of_hasApproxFDerivAt_of_density_one hx0 hL hxdens

end AnalysisBase.Lp
