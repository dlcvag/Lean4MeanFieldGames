/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Elementary operations on Fréchet supergradients and subgradients

How `IsSupergradient` and `IsSubgradient` change when a constant is subtracted from the function,
when the function is translated or negated, and when it is Lipschitz. These are the facts that the
viscosity-solution arguments of `PDEBase.HamiltonJacobi` use at every step.

## Main declarations

* `AnalysisBase.Convex.isSupergradient_sub_const`, `AnalysisBase.Convex.isSubgradient_sub_const`
* `AnalysisBase.Convex.isSupergradient_translate`, `AnalysisBase.Convex.isSubgradient_translate`
* `AnalysisBase.Convex.frechetSubdiff_neg_iff`
* `AnalysisBase.Convex.norm_le_of_isSupergradient_lipschitz`,
  `AnalysisBase.Convex.norm_le_of_isSubgradient_lipschitz`
* `AnalysisBase.Convex.isSupergradient_of_isLocalMax_sub`
* `AnalysisBase.Convex.hasFDerivAt_norm_sub_sq`
-/

open Filter Topology Metric Set
open scoped NNReal RealInnerProductSpace

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting a constant from `u` does not change its Fréchet supergradients. -/
lemma isSupergradient_sub_const (u : E → ℝ) (C : ℝ) (y q : E) :
    IsSupergradient (fun z => u z - C) y q ↔
      IsSupergradient u y q := by
  unfold IsSupergradient
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    linarith
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    linarith

/-- Subtracting a constant from `u` does not change its Fréchet subgradients. -/
lemma isSubgradient_sub_const (u : E → ℝ) (C : ℝ) (y q : E) :
    IsSubgradient (fun z => u z - C) y q ↔
      IsSubgradient u y q := by
  unfold IsSubgradient
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    linarith
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    linarith

/-- The Fréchet supergradients of `u (· + s)` at `y` are those of `u` at `y + s`. -/
lemma isSupergradient_translate (u : E → ℝ) (s y q : E) :
    IsSupergradient (fun z => u (z + s)) y q ↔
      IsSupergradient u (y + s) q := by
  unfold IsSupergradient
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    simpa only [add_right_comm y x s] using hx
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    simpa only [add_right_comm y x s] using hx

/-- The Fréchet subgradients of `u (· + s)` at `y` are those of `u` at `y + s`. -/
lemma isSubgradient_translate (u : E → ℝ) (s y q : E) :
    IsSubgradient (fun z => u (z + s)) y q ↔
      IsSubgradient u (y + s) q := by
  unfold IsSubgradient
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    simpa only [add_right_comm y x s] using hx
  · intro h ε hε
    filter_upwards [h ε hε] with x hx
    simpa only [add_right_comm y x s] using hx

/-- `-p` is in the superdifferential of `-u` at `x` exactly when `p` is in the subdifferential of
`u` at `x`. -/
lemma frechetSubdiff_neg_iff (u : E → ℝ) (x p : E) :
    -p ∈ frechetSuperdiff (-u) x ↔
      p ∈ frechetSubdiff u x := by
  rw [mem_frechetSuperdiff, mem_frechetSubdiff]
  have h := isSupergradient_iff_neg_isSubgradient_neg (-u) x (-p)
  simpa using h

/-- A Fréchet supergradient of a `K`-Lipschitz function has norm at most `K`. -/
lemma norm_le_of_isSupergradient_lipschitz {u : E → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K u) {y z : E} (h : IsSupergradient u y z) :
    ‖z‖ ≤ K := by
  by_contra hcon
  push Not at hcon
  have hz : 0 < ‖z‖ := lt_of_le_of_lt K.coe_nonneg hcon
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (‖z‖ - K) / 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h ε hεpos)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ / (2 * (‖z‖ + 1)) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have htz : t * ‖z‖ < δ := by
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖(-t) • z‖ = t * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos htpos]
  have h1 := hball (show dist ((-t) • z) 0 < δ by rw [dist_zero_right, hnorm]; exact htz)
  have h2 := hL.dist_le_mul (y + (-t) • z) y
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, hnorm] at h2
  have h3 : inner ℝ z ((-t) • z) = -(t * ‖z‖ ^ 2) := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [h3, hnorm] at h1
  have h4 := neg_abs_le (u (y + (-t) • z) - u y)
  have key : t * ‖z‖ * (‖z‖ - K - ε) ≤ 0 := by nlinarith
  have hpos : 0 < t * ‖z‖ * (‖z‖ - K - ε) := by
    have : ‖z‖ - K - ε = ε := by rw [hε]; ring
    rw [this]; positivity
  linarith

/-- A Fréchet subgradient of a `K`-Lipschitz function has norm at most `K`. -/
lemma norm_le_of_isSubgradient_lipschitz {u : E → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K u) {y z : E} (h : IsSubgradient u y z) :
    ‖z‖ ≤ K := by
  have h1 : IsSupergradient (fun x => -u x) y (-z) := by
    rw [isSupergradient_iff_neg_isSubgradient_neg]
    simpa using h
  have h2 : LipschitzWith K (fun x => -u x) := hL.neg
  have := norm_le_of_isSupergradient_lipschitz h2 h1
  simpa using this

/-- If `u - φ` has a local maximum at `x` and `φ` has gradient `p` at `x`, then `p` is a Fréchet
supergradient of `u` at `x`. -/
lemma isSupergradient_of_isLocalMax_sub [CompleteSpace E] {u φ : E → ℝ} {x p : E}
    (hmax : IsLocalMax (fun z => u z - φ z) x) (hgrad : HasGradientAt φ p x) :
    IsSupergradient u x p := by
  intro ε hε
  have hlo := (hasGradientAt_iff_isLittleO_nhds_zero.1 hgrad).def hε
  have hT : Tendsto (fun h : E => x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
  filter_upwards [hT.eventually hmax, hlo] with h h1 h2
  rw [Real.norm_eq_abs, abs_le] at h2
  linarith [h1, h2.2]

/-- The derivative of `w ↦ ‖w - y₀‖²` at `z` is `2 ⟪z - y₀, ·⟫`. -/
lemma hasFDerivAt_norm_sub_sq (y₀ z : E) :
    HasFDerivAt (fun w : E => ‖w - y₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - y₀)) z := by
  refine ((hasFDerivAt_id z).sub_const y₀).norm_sq.congr_fderiv ?_
  ext v
  simp [two_mul]

end AnalysisBase.Convex
