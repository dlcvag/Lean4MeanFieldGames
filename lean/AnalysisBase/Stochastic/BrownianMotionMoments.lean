/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Stochastic.BrownianMotion

/-!
# Brownian motion: moments and covariance

Mean, covariance and orthogonality of increments of an `n`-dimensional pre-Brownian motion
(Øksendal, *Stochastic Differential Equations*, Section 2.2).

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval`: `B t` has finite moments of all
  finite orders.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_eval`: `B t` is integrable.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_eval`: `E[B t] = x` ((2.2.8)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start`: the product
  `⟪B t - x, B s - x⟫` is integrable.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_start`:
  `E⟪B t - x, B s - x⟫ = n min(s, t)` ((2.2.9)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_start_sq`:
  `E|B t - x|² = n t` ((2.2.9)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero`: increments over
  disjoint intervals are orthogonal ((2.2.12)).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace AnalysisBase.Stochastic

/-- Each shifted coordinate `B t · i - x i` has finite moments of every finite order. -/
private lemma memLp_coord_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (i : Fin n) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω ↦ B t ω i - x i) p P :=
  ((hB.isPreBrownianReal_coord i).hasLaw_eval t).memLp (memLp_id_gaussianReal' p hp)

/-- Each coordinate `B t · i` has finite moments of every finite order. -/
private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (i : Fin n) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω ↦ B t ω i) p P := by
  have := hB.isProbabilityMeasure
  have h := (memLp_coord_sub hB i t hp).add (memLp_const (x i))
  convert h using 1
  funext ω
  simp

/-- The coordinates of a shifted coordinate have mean zero. -/
private lemma integral_coord_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (i : Fin n) (t : ℝ≥0) :
    ∫ ω, (B t ω i - x i) ∂P = 0 :=
  (hB.isPreBrownianReal_coord i).integral_eval t

/-- The coordinates of `B t` have finite moments of all finite orders, so the vector does. -/
theorem IsPreBrownianMotion.memLp_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (B t) p P := by
  exact MemLp.of_eval_piLp fun i ↦ memLp_coord hB i t hp

/-- `B t` is integrable. -/
theorem IsPreBrownianMotion.integrable_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    Integrable (B t) P :=
  memLp_one_iff_integrable.1 (hB.memLp_eval t (by simp))

/-- The mean of a pre-Brownian motion started at `x` is `x` at every time
(Øksendal, (2.2.8)). -/
theorem IsPreBrownianMotion.integral_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    ∫ ω, B t ω ∂P = x := by
  have := hB.isProbabilityMeasure
  ext i
  rw [eval_integral_piLp (fun i ↦ (integrable_piLp_iff.1 (hB.integrable_eval t)) i)]
  have h := integral_coord_sub hB i t
  rw [integral_sub ((integrable_piLp_iff.1 (hB.integrable_eval t)) i) (integrable_const _)] at h
  simp at h
  linarith

/-- The covariance of the shifted coordinates is the minimum of the times. -/
private lemma integral_coord_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (i : Fin n) (s t : ℝ≥0) :
    ∫ ω, (B t ω i - x i) * (B s ω i - x i) ∂P = min (s : ℝ) t := by
  have h := (hB.isPreBrownianReal_coord i).covariance_eval s t
  unfold covariance at h
  rw [(hB.isPreBrownianReal_coord i).integral_eval, (hB.isPreBrownianReal_coord i).integral_eval]
    at h
  simp only [sub_zero] at h
  rw [← NNReal.coe_min, ← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- The product of two shifted coordinates is integrable. -/
private lemma integrable_coord_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (i : Fin n) (s t : ℝ≥0) :
    Integrable (fun ω ↦ (B t ω i - x i) * (B s ω i - x i)) P :=
  (memLp_coord_sub hB i t (p := 2) (by simp)).integrable_mul
    (memLp_coord_sub hB i s (p := 2) (by simp))

/-- The inner product of `B t - x` and `B s - x` is the sum of the products of coordinates. -/
private lemma inner_sub_eq_sum {n : ℕ} (a b c : EuclideanSpace ℝ (Fin n)) :
    ⟪a - c, b - c⟫_ℝ = ∑ i, (a i - c i) * (b i - c i) := by
  simp [PiLp.inner_apply, mul_comm]

/-- The product `⟪B t - x, B s - x⟫` is integrable. -/
theorem IsPreBrownianMotion.integrable_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : Integrable (fun ω ↦ ⟪B t ω - x, B s ω - x⟫_ℝ) P := by
  simp_rw [inner_sub_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_coord_mul hB i s t

/-- The covariance of a pre-Brownian motion started at `x`:
`E⟪B t - x, B s - x⟫ = n min(s, t)` (Øksendal, (2.2.9)). -/
theorem IsPreBrownianMotion.integral_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : ∫ ω, ⟪B t ω - x, B s ω - x⟫_ℝ ∂P = n * min (s : ℝ) t := by
  simp_rw [inner_sub_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_coord_mul hB i s t]
  simp [integral_coord_mul hB]

/-- The mean square distance from the start: `E|B t - x|² = n t` (Øksendal, (2.2.9)). -/
theorem IsPreBrownianMotion.integral_norm_sub_start_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (t : ℝ≥0) : ∫ ω, ‖B t ω - x‖ ^ 2 ∂P = n * (t : ℝ) := by
  have h := hB.integral_inner_sub_start t t
  simp only [min_self, real_inner_self_eq_norm_sq] at h
  exact h

/-- Increments over disjoint time intervals are orthogonal in `L²`:
`E⟪B s - B r, B v - B u⟫ = 0` for `r ≤ s ≤ u ≤ v` (Øksendal, (2.2.12)). -/
theorem IsPreBrownianMotion.integral_inner_sub_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    ∫ ω, ⟪B s ω - B r ω, B v ω - B u ω⟫_ℝ ∂P = 0 := by
  have key : ∀ ω, ⟪B s ω - B r ω, B v ω - B u ω⟫_ℝ =
      ⟪B s ω - x, B v ω - x⟫_ℝ - ⟪B s ω - x, B u ω - x⟫_ℝ
        - ⟪B r ω - x, B v ω - x⟫_ℝ + ⟪B r ω - x, B u ω - x⟫_ℝ := by
    intro ω
    simp only [inner_sub_left, inner_sub_right]
    ring
  simp_rw [key]
  have a1 := hB.integrable_inner_sub_start v s
  have a2 := hB.integrable_inner_sub_start u s
  have a3 := hB.integrable_inner_sub_start v r
  have a4 := hB.integrable_inner_sub_start u r
  have e1 : Integrable
      (fun ω ↦ ⟪B s ω - x, B v ω - x⟫_ℝ - ⟪B s ω - x, B u ω - x⟫_ℝ) P := a1.sub a2
  have e2 : Integrable (fun ω ↦ ⟪B s ω - x, B v ω - x⟫_ℝ - ⟪B s ω - x, B u ω - x⟫_ℝ
      - ⟪B r ω - x, B v ω - x⟫_ℝ) P := e1.sub a3
  rw [integral_add e2 a4, integral_sub e1 a3, integral_sub a1 a2,
    hB.integral_inner_sub_start, hB.integral_inner_sub_start, hB.integral_inner_sub_start,
    hB.integral_inner_sub_start]
  have h1 : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have h2 : (s : ℝ) ≤ u := by exact_mod_cast hsu
  have h3 : (u : ℝ) ≤ v := by exact_mod_cast huv
  rw [min_eq_right (by linarith : (s : ℝ) ≤ v), min_eq_right h2,
    min_eq_right (by linarith : (r : ℝ) ≤ v), min_eq_right (by linarith : (r : ℝ) ≤ u)]
  ring

end AnalysisBase.Stochastic
