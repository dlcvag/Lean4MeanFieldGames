/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Touching Test Functions and Fréchet Differentials

If `f - φ` has a local maximum at `y` and `φ` is Fréchet differentiable at `y` with gradient `p`,
then `p` belongs to the Fréchet superdifferential `D⁺f(y)`. Dually, a local minimum of `f - ψ`
gives `∇ψ(y) ∈ D⁻f(y)`. Global extrema are a special case.

## Main declarations

* `AnalysisBase.Convex.mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax`
* `AnalysisBase.Convex.mem_frechetSubdiff_of_hasFDerivAt_isLocalMin`
* `AnalysisBase.Convex.mem_frechetSuperdiff_of_hasFDerivAt_isMax`
* `AnalysisBase.Convex.mem_frechetSubdiff_of_hasFDerivAt_isMin`
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

variable {n : ℕ}

/-- A smooth test function touching `f` from above at a local maximum of `f - φ` gives its
gradient as an element of the Fréchet superdifferential of `f`. -/
lemma mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ} {y p : EuclideanSpace ℝ (Fin n)}
    (hfd : HasFDerivAt φ (innerSL ℝ p) y)
    (hmax : IsLocalMax (fun z => f z - φ z) y) :
    p ∈ frechetSuperdiff f y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  intro ε hε
  have hmax_zero : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      f (y + h) - φ (y + h) ≤ f y - φ y := by
    have hcont : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => y + h) (𝓝 0) (𝓝 y) := by
      simpa using (continuous_const_add y).tendsto (0 : EuclideanSpace ℝ (Fin n))
    exact hcont.eventually hmax
  filter_upwards [hfd hε, hmax_zero] with h hh_fd hh_max
  have habs : |φ (y + h) - φ y - inner ℝ p h| ≤ ε * ‖h‖ := by
    simpa [Real.norm_eq_abs, innerSL_apply_apply] using hh_fd
  have hle := (abs_le.mp habs).2
  linarith

/-- A smooth test function touching `f` from below at a local minimum of `f - ψ` gives its
gradient as an element of the Fréchet subdifferential of `f`. -/
lemma mem_frechetSubdiff_of_hasFDerivAt_isLocalMin
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {y q : EuclideanSpace ℝ (Fin n)}
    (hfd : HasFDerivAt ψ (innerSL ℝ q) y)
    (hmin : IsLocalMin (fun z => f z - ψ z) y) :
    q ∈ frechetSubdiff f y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  intro ε hε
  have hmin_zero : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      f y - ψ y ≤ f (y + h) - ψ (y + h) := by
    have hcont : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => y + h) (𝓝 0) (𝓝 y) := by
      simpa using (continuous_const_add y).tendsto (0 : EuclideanSpace ℝ (Fin n))
    exact hcont.eventually hmin
  filter_upwards [hfd hε, hmin_zero] with h hh_fd hh_min
  have habs : |ψ (y + h) - ψ y - inner ℝ q h| ≤ ε * ‖h‖ := by
    simpa [Real.norm_eq_abs, innerSL_apply_apply] using hh_fd
  have hle := (abs_le.mp habs).1
  linarith

/-- Global-maximum form of `mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax`. -/
lemma mem_frechetSuperdiff_of_hasFDerivAt_isMax
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ p : EuclideanSpace ℝ (Fin n)}
    (hφ : HasFDerivAt φ (innerSL ℝ p) x₀)
    (hmax : ∀ x, u x - φ x ≤ u x₀ - φ x₀) :
    p ∈ frechetSuperdiff u x₀ :=
  mem_frechetSuperdiff_of_hasFDerivAt_isLocalMax hφ (Filter.Eventually.of_forall hmax)

/-- Global-minimum form of `mem_frechetSubdiff_of_hasFDerivAt_isLocalMin`. -/
lemma mem_frechetSubdiff_of_hasFDerivAt_isMin
    {u ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ q : EuclideanSpace ℝ (Fin n)}
    (hψ : HasFDerivAt ψ (innerSL ℝ q) x₀)
    (hmin : ∀ x, u x₀ - ψ x₀ ≤ u x - ψ x) :
    q ∈ frechetSubdiff u x₀ :=
  mem_frechetSubdiff_of_hasFDerivAt_isLocalMin hψ (Filter.Eventually.of_forall hmin)

end AnalysisBase.Convex
