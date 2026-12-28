/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: positivity for the stationary Fokker–Planck equation

Targets from `PDEBase.FokkerPlanck.StationaryPositivity`: the strong positivity dichotomy
(`m ≡ 0` or `m > 0`) for nonnegative `C²` supersolutions and solutions of the stationary
Fokker–Planck equation `ε Δm - div(m b) = 0` with `C¹` drift `b`, and the uniform positive lower
bound for nontrivial `ℤ^d`-periodic solutions. The strong minimum principle used is Evans,
*Partial Differential Equations*, §6.4.2, Theorem 4. Each statement is the proved one, with
`sorry` for its proof.
-/

open MeasureTheory Set Filter Finset Topology
open scoped BigOperators ContDiff

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **Strong positivity dichotomy for stationary Fokker–Planck supersolutions on connected open
sets.** Let `U ⊆ ℝ^d` be a preconnected open set and `ε > 0`. If `m ∈ C²(U)` is nonnegative on `U`
and satisfies `ε Δm - div(m b) ≤ 0` pointwise on `U` for a `C¹` drift `b : ℝ^d → ℝ^d`, then
either `m ≡ 0` on `U` or `0 < m x` for all `x ∈ U`. -/
theorem stationary_fokker_planck_supersolution_pos_or_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m U) (hb : ContDiffOn ℝ 1 b U)
    (hm_nonneg : ∀ x ∈ U, 0 ≤ m x)
    (hpde : ∀ x ∈ U,
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) ≤ 0) :
    (∀ x ∈ U, m x = 0) ∨ (∀ x ∈ U, 0 < m x) := by
  sorry

/-- **Strict positivity dichotomy for the stationary Fokker–Planck equation with viscosity on
`ℝ^d`.** Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative and solves `ε Δm - div(m b) = 0` on `ℝ^d`
for a `C¹` vector field `b : ℝ^d → ℝ^d`, then either `m ≡ 0` on `ℝ^d` or `0 < m x` everywhere. -/
theorem stationary_fokker_planck_pos_or_zero_viscosity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0) :
    (∀ x : EuclideanSpace ℝ (Fin d), m x = 0) ∨
      (∀ x : EuclideanSpace ℝ (Fin d), 0 < m x) := by
  sorry

/-- **Strict positivity dichotomy for the stationary Fokker–Planck equation on `ℝ^d`.**
If `m ∈ C²(ℝ^d)` is nonnegative and solves `Δm - div(m b) = 0` on `ℝ^d` for a `C¹` vector field
`b : ℝ^d → ℝ^d`, then either `m ≡ 0` on `ℝ^d` or `0 < m x` for every `x`. -/
theorem stationary_fokker_planck_pos_or_zero {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0) :
    (∀ x : EuclideanSpace ℝ (Fin d), m x = 0) ∨
      (∀ x : EuclideanSpace ℝ (Fin d), 0 < m x) := by
  sorry

/-- **Uniform positive lower bound for nontrivial periodic stationary Fokker–Planck solutions.**
Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative, `ℤ^d`-periodic, not identically zero, and solves
`ε Δm - div(m b) = 0` for a `C¹` vector field `b`, then `∃ δ > 0, ∀ x, δ ≤ m x`. -/
theorem stationary_fokker_planck_periodic_pos_lower_bound_viscosity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0)
    (hm_ne : ∃ x₀ : EuclideanSpace ℝ (Fin d), m x₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin d), δ ≤ m x := by
  sorry

/-- **Uniform positive lower bound from strictly positive unit-cell mass.**
Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative, `ℤ^d`-periodic, has strictly positive integral over
`AnalysisBase.Domains.euclideanCell d`, and solves `ε Δm - div(m b) = 0` for a `C¹` vector field
`b`, then `∃ δ > 0, ∀ x, δ ≤ m x`. -/
theorem stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0)
    (hint : 0 < ∫ x in AnalysisBase.Domains.euclideanCell d, m x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin d), δ ≤ m x := by
  sorry

end PDEBase.FokkerPlanck

end
