/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Harmonic-function interface to Mathlib and TauCeti

Thin interface layer re-exporting harmonic-function results from Mathlib and TauCeti in
`PDEBase.Elliptic`, corresponding to L. C. Evans, *Partial Differential Equations*, 2nd ed.,
Section 2.2 (Theorems 2, 3, 4, 5, 8, and 11).

## Main declarations

* `PDEBase.Elliptic.harmonic_average_toSphere_eq`: spherical mean-value formula (Theorem 2, p. 25).
* `PDEBase.Elliptic.harmonic_setAverage_ball_eq`: solid-ball mean-value formula (Theorem 2, p. 25).
* `PDEBase.Elliptic.harmonicOnNhd_of_setAverage_ball_eq`: converse to the ball mean-value property
  (Theorem 3, p. 26).
* `PDEBase.Elliptic.exists_mem_frontier_isMaxOn_of_harmonicOnNhd`: boundary attainment of the
  maximum on a compact set (Theorem 4(i), p. 27).
* `PDEBase.Elliptic.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`: strong maximum principle on
  a preconnected open set (Theorem 4(ii), p. 27).
* `PDEBase.Elliptic.eqOn_of_laplacian_eqOn_of_eqOn_frontier`: Dirichlet uniqueness for the Poisson
  equation on a compact set (Theorem 5, p. 28).
* `PDEBase.Elliptic.bounded_harmonic_on_complex_plane_is_constant`: Liouville's theorem on the
  complex plane (Theorem 8, p. 30).
* `PDEBase.Elliptic.harnack_inequality`: Harnack's inequality on compact subsets of a preconnected
  open set (Theorem 11, p. 32).
-/

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology

namespace PDEBase.Elliptic

/-- **Spherical mean-value formula for harmonic functions** (Evans, Section 2.2.2, Theorem 2,
p. 25; upstream `InnerProductSpace.HarmonicOnNhd.average_toSphere_eq`). A Banach-space-valued
function harmonic on a neighborhood of `closedBall x₀ R` (`0 ≤ R`) in a nontrivial
finite-dimensional real inner product space equals at `x₀` its spherical average over the sphere of
radius `R` centered at `x₀`. -/
theorem harmonic_average_toSphere_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x₀ : E} {R : ℝ} (hu : HarmonicOnNhd u (closedBall x₀ R)) (hR : 0 ≤ R) :
    ⨍ θ : sphere (0 : E) 1, u (x₀ + R • (θ : E)) ∂μ.toSphere = u x₀ :=
  hu.average_toSphere_eq hR

/-- **Ball mean-value formula for harmonic functions** (Evans, Section 2.2.2, Theorem 2, p. 25;
upstream `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq`). A Banach-space-valued function
harmonic on a neighborhood of `closedBall x₀ R` (`0 < R`) in a finite-dimensional real inner
product space equals at `x₀` its average over `ball x₀ R`. -/
theorem harmonic_setAverage_ball_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x₀ : E} {R : ℝ} (hu : HarmonicOnNhd u (closedBall x₀ R)) (hR : 0 < R) :
    ⨍ x in ball x₀ R, u x ∂μ = u x₀ :=
  hu.setAverage_ball_eq hR

/-- **Converse to the ball mean-value property** (Evans, Section 2.2.2, Theorem 3, p. 26; upstream
`TauCeti.harmonicOnNhd_of_setAverage_ball_eq`). A continuous real-valued function on an open set
`U` that equals its average over `ball x r` for arbitrarily small radii `r > 0` at each `x ∈ U` is
harmonic on `U`. -/
theorem harmonicOnNhd_of_setAverage_ball_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {u : E → ℝ} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hmean : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, ⨍ y in ball x r, u y ∂μ = u x) :
    HarmonicOnNhd u U :=
  TauCeti.harmonicOnNhd_of_setAverage_ball_eq hU hu hmean

/-- **Boundary attainment of the maximum for harmonic functions** (Evans, Section 2.2.3,
Theorem 4(i), p. 27; upstream `TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd`). A continuous
real-valued function on a nonempty compact set `K` in a nontrivial finite-dimensional real inner
product space that is harmonic on `interior K` attains its maximum over `K` at a point of
`frontier K`. -/
theorem exists_mem_frontier_isMaxOn_of_harmonicOnNhd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {K : Set E} {u : E → ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hcont : ContinuousOn u K) (hu : HarmonicOnNhd u (interior K)) :
    ∃ x ∈ frontier K, IsMaxOn u K x :=
  TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd hK hne hcont hu

/-- **Strong maximum principle for harmonic functions** (Evans, Section 2.2.3, Theorem 4(ii),
p. 27; upstream `TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`). A real-valued harmonic
function on a preconnected open set `U` that attains its maximum over `U` at some point `x₀ ∈ U` is
constant on `U`. -/
theorem eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {u : E → ℝ} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hUconn : IsPreconnected U) (hu : HarmonicOnNhd u U) (hmax : IsMaxOn u U x₀) :
    EqOn u (Function.const E (u x₀)) U :=
  TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hU hx₀ hUconn hu hmax

/-- **Uniqueness for the Dirichlet problem of Poisson's equation** (Evans, Section 2.2.3,
Theorem 5, p. 28; upstream `TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier`). Two continuous
real-valued functions on a compact set `K` in a nontrivial finite-dimensional real inner product
space that are twice continuously differentiable on `interior K`, have equal Laplacians on
`interior K`, and agree on `frontier K` agree throughout `K`. -/
theorem eqOn_of_laplacian_eqOn_of_eqOn_frontier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {K : Set E} {u₁ u₂ : E → ℝ} (hK : IsCompact K)
    (hu₁c : ContinuousOn u₁ K) (hu₂c : ContinuousOn u₂ K)
    (hu₁d : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 u₁ x)
    (hu₂d : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 u₂ x)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ u₁ x = Δ u₂ x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → u₁ x = u₂ x) :
    EqOn u₁ u₂ K :=
  TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier hK hu₁c hu₂c hu₁d hu₂d hlap hbdry

/-- **Liouville's theorem on the complex plane** (Evans, Section 2.2.3, Theorem 8, p. 30, planar
case; upstream `InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant`). A bounded
harmonic function on `ℂ` with values in a real normed vector space is constant. -/
theorem bounded_harmonic_on_complex_plane_is_constant
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℂ → F)
    (hu : HarmonicOnNhd u univ) (hbdd : Bornology.IsBounded (range u)) :
    ∀ z w, u z = u w :=
  InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant u hu hbdd

/-- **Harnack's inequality** (Evans, Section 2.2.3, Theorem 11, p. 32; upstream
`IsCompact.harnack_inequality`). For every compact subset `K` of a preconnected open set `U` in a
finite-dimensional real inner product space, there exists `C ≥ 0` depending only on `K` and `U`
such that every nonnegative harmonic function `u` on `U` satisfies `u x ≤ C * u y` for all
`x, y ∈ K`. -/
theorem harnack_inequality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hUc : IsPreconnected U) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ u : E → ℝ, HarmonicOnNhd u U → (∀ z ∈ U, 0 ≤ u z) →
      ∀ x ∈ K, ∀ y ∈ K, u x ≤ C * u y :=
  hK.harnack_inequality hU hUc hKU

end PDEBase.Elliptic
