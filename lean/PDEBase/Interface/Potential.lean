/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Newtonian-potential and Poisson-integral interface to TauCeti

Thin interface layer re-exporting fundamental solutions, Newtonian potentials, and half-space and
unit-ball Poisson integrals from TauCeti in `PDEBase.Elliptic`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 2.2 (pp. 22–23, Theorem 1, Theorem 14, and
Theorem 15).

## Main declarations

* `PDEBase.Elliptic.newtonianKernel`, `PDEBase.Elliptic.harmonicOnNhd_newtonianKernel`: the
  Euclidean Newtonian kernel (fundamental solution for `n ≥ 3`, p. 22) and its harmonicity away
  from the origin.
* `PDEBase.Elliptic.planarNewtonianKernel`, `PDEBase.Elliptic.harmonicOnNhd_planarNewtonianKernel`:
  the logarithmic fundamental solution on `ℂ` (`n = 2`, p. 22) and its harmonicity away from `0`.
* `PDEBase.Elliptic.contDiff_newtonianKernel_convolution`,
  `PDEBase.Elliptic.laplacian_newtonianKernel_convolution`,
  `PDEBase.Elliptic.contDiff_planarNewtonianKernel_convolution`,
  `PDEBase.Elliptic.laplacian_planarNewtonianKernel_convolution`: regularity and Poisson's equation
  `-Δ(Φ ⋆ f) = f` for compactly supported `C²` sources (Theorem 1, p. 23).
* `PDEBase.Elliptic.halfSpacePoissonKernel`, `PDEBase.Elliptic.halfSpacePoissonIntegral`,
  `PDEBase.Elliptic.harmonicOnNhd_halfSpacePoissonIntegral`,
  `PDEBase.Elliptic.tendsto_halfSpacePoissonIntegral`: Poisson's kernel and formula for an open
  half-space (Theorem 14, p. 37).
* `PDEBase.Elliptic.ballPoissonKernel`, `PDEBase.Elliptic.ballPoissonIntegral`,
  `PDEBase.Elliptic.harmonicOnNhd_ballPoissonIntegral`,
  `PDEBase.Elliptic.tendsto_ballPoissonIntegral`: Poisson's kernel and formula for the open unit
  ball (Theorem 15, p. 41, unit-radius case).
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Convolution RealInnerProductSpace Topology

namespace PDEBase.Elliptic

noncomputable section

/-- **Euclidean Newtonian kernel** (Evans, Section 2.2.1, p. 22, higher-dimensional branch;
upstream `TauCeti.newtonianKernel`). Defined on `ℝⁿ` by
`((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball 0 1))⁻¹ * ‖x‖ ^ (2 - (n : ℝ))`. For `3 ≤ n` and
`x ≠ 0` this is the fundamental solution of `-Δ`; at `x = 0` it takes the value `0`, and at
`n = 0` or `n = 2` the prefactor vanishes by `0⁻¹ = 0` (use `planarNewtonianKernel` for the
planar case). -/
abbrev newtonianKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.newtonianKernel n x

/-- **Harmonicity of the Euclidean Newtonian kernel away from the origin** (Evans, Section 2.2.1,
p. 22; upstream `TauCeti.harmonicOnNhd_newtonianKernel`). On `{0}ᶜ`, `newtonianKernel n` is
harmonic; for `3 ≤ n` this gives harmonicity of the fundamental solution of `-Δ` away from `0`. -/
theorem harmonicOnNhd_newtonianKernel (n : ℕ) :
    HarmonicOnNhd (newtonianKernel n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  TauCeti.harmonicOnNhd_newtonianKernel n

/-- **Planar Newtonian kernel** (Evans, Section 2.2.1, p. 22, two-dimensional branch; upstream
`TauCeti.planarNewtonianKernel`). Defined on `ℂ` by `-(2 * Real.pi)⁻¹ * Real.log ‖z‖`, taking the
value `0` at `z = 0`. -/
abbrev planarNewtonianKernel (z : ℂ) : ℝ :=
  TauCeti.planarNewtonianKernel z

/-- **Harmonicity of the planar Newtonian kernel away from the origin** (Evans, Section 2.2.1,
p. 22; upstream `TauCeti.harmonicOnNhd_planarNewtonianKernel`). The logarithmic fundamental
solution `planarNewtonianKernel` is harmonic on `{0}ᶜ ⊆ ℂ`. -/
theorem harmonicOnNhd_planarNewtonianKernel :
    HarmonicOnNhd planarNewtonianKernel ({0}ᶜ : Set ℂ) :=
  TauCeti.harmonicOnNhd_planarNewtonianKernel

/-- **Regularity of the Euclidean Newtonian potential** (Evans, Section 2.2.1, Theorem 1(i),
p. 23; upstream `TauCeti.contDiff_newtonianKernel_convolution`). If `f` is `C^k` with compact
support on `ℝⁿ`, then `newtonianKernel n ⋆ f` is `C^k` on `ℝⁿ`. -/
theorem contDiff_newtonianKernel_convolution
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ k (newtonianKernel n ⋆ f) :=
  TauCeti.contDiff_newtonianKernel_convolution hf hc

/-- **The Euclidean Newtonian potential solves Poisson's equation** (Evans, Section 2.2.1,
Theorem 1(ii), p. 23, case `3 ≤ n`; upstream `TauCeti.laplacian_newtonianKernel_convolution`). For
`3 ≤ n` and `f` of class `C²` with compact support on `ℝⁿ`, `Δ (newtonianKernel n ⋆ f) = -f`. -/
theorem laplacian_newtonianKernel_convolution
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hn : 3 ≤ n) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    Δ (newtonianKernel n ⋆ f) = -f :=
  TauCeti.laplacian_newtonianKernel_convolution hn hf hc

/-- **Regularity of the planar Newtonian potential** (Evans, Section 2.2.1, Theorem 1(i), p. 23,
planar case; upstream `TauCeti.contDiff_planarNewtonianKernel_convolution`). If `f` is `C^k` with
compact support on `ℂ`, then `planarNewtonianKernel ⋆ f` is `C^k` on `ℂ`. -/
theorem contDiff_planarNewtonianKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {k : ℕ∞}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (planarNewtonianKernel ⋆ f) :=
  TauCeti.contDiff_planarNewtonianKernel_convolution hf hc

/-- **The planar Newtonian potential solves Poisson's equation** (Evans, Section 2.2.1,
Theorem 1(ii), p. 23, planar case; upstream
`TauCeti.laplacian_planarNewtonianKernel_convolution`). For `f` of class `C²` with compact support
on `ℂ`, `Δ (planarNewtonianKernel ⋆ f) = -f`. -/
theorem laplacian_planarNewtonianKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ → F}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (planarNewtonianKernel ⋆ f) = -f :=
  TauCeti.laplacian_planarNewtonianKernel_convolution hf hc

/-- **Poisson kernel for an open half-space** (Evans, Section 2.2.4, p. 37; upstream
`TauCeti.halfSpacePoissonKernel`). For unit inward normal `v` in `ℝⁿ`,
`K(x, y) = 2 ⟪v, x⟫ / (n ωₙ ‖y - x‖ⁿ)`. -/
abbrev halfSpacePoissonKernel (n : ℕ) (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.halfSpacePoissonKernel n v x y

/-- **Poisson integral for an open half-space** (Evans, Section 2.2.4, p. 37; upstream
`TauCeti.halfSpacePoissonIntegral`). Integrates boundary data `g` on the bounding hyperplane
`(ℝ ∙ v)ᗮ` against `halfSpacePoissonKernel n v x` with respect to Lebesgue measure. -/
abbrev halfSpacePoissonIntegral {n : ℕ} (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    (g : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.halfSpacePoissonIntegral v g x

/-- **Harmonicity of the half-space Poisson integral** (Evans, Section 2.2.4, Theorem 14(i)–(ii),
p. 37; upstream `TauCeti.harmonicOnNhd_halfSpacePoissonIntegral`). For bounded almost-everywhere
strongly measurable data `g` on `(ℝ ∙ v)ᗮ`, `halfSpacePoissonIntegral v g` is harmonic on the open
half-space `{x | 0 < ⟪v, x⟫}`. -/
theorem harmonicOnNhd_halfSpacePoissonIntegral
    {n : ℕ} (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    {g : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ y, |g y| ≤ C) :
    HarmonicOnNhd (halfSpacePoissonIntegral v g)
      {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫} :=
  TauCeti.harmonicOnNhd_halfSpacePoissonIntegral v hg hC

/-- **Boundary limit of the half-space Poisson integral** (Evans, Section 2.2.4, Theorem 14(iii),
p. 37; upstream `TauCeti.tendsto_halfSpacePoissonIntegral`). For bounded almost-everywhere strongly
measurable data `g` on `(ℝ ∙ v)ᗮ` continuous at `ξ`, `halfSpacePoissonIntegral v g x` tends to
`g ξ` as `x` approaches `ξ` within `{x | 0 < ⟪v, x⟫}`. -/
theorem tendsto_halfSpacePoissonIntegral
    {n : ℕ} (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    {g : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g) (hC : ∀ y, |g y| ≤ C)
    {ξ : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ} (hξ : ContinuousAt g ξ) :
    Tendsto (halfSpacePoissonIntegral v g)
      (𝓝[{x : EuclideanSpace ℝ (Fin n) | 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫}]
        (ξ : EuclideanSpace ℝ (Fin n)))
      (𝓝 (g ξ)) :=
  TauCeti.tendsto_halfSpacePoissonIntegral v hg hC hξ

/-- **Poisson kernel for the Euclidean unit ball** (Evans, Section 2.2.4, pp. 40–41, unit-ball
case; upstream `TauCeti.ballPoissonKernel`). Defined on `ℝⁿ` by
`(1 - ‖x‖ ^ 2) / (n ωₙ ‖x - y‖ ^ n)`. -/
abbrev ballPoissonKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.ballPoissonKernel n x y

/-- **Poisson integral for the Euclidean unit ball** (Evans, Section 2.2.4, pp. 40–41, unit-ball
case; upstream `TauCeti.ballPoissonIntegral`). Integrates boundary data `g` on `sphere 0 1`
against `ballPoissonKernel n x` with respect to the spherical surface measure `volume.toSphere`. -/
abbrev ballPoissonIntegral {n : ℕ} (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.ballPoissonIntegral g x

/-- **Harmonicity of the unit-ball Poisson integral** (Evans, Section 2.2.4, Theorem 15(i)–(ii),
p. 41, unit-ball case; upstream `TauCeti.harmonicOnNhd_ballPoissonIntegral`). For boundary data `g`
integrable with respect to `volume.toSphere` on `sphere 0 1`, `ballPoissonIntegral g` is harmonic
on `(sphere 0 1)ᶜ` (and in particular on `ball 0 1`). -/
theorem harmonicOnNhd_ballPoissonIntegral
    {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Integrable g volume.toSphere) :
    HarmonicOnNhd (ballPoissonIntegral g) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ :=
  TauCeti.harmonicOnNhd_ballPoissonIntegral hg

/-- **Boundary limit of the unit-ball Poisson integral** (Evans, Section 2.2.4, Theorem 15(iii),
p. 41, unit-ball case; upstream `TauCeti.tendsto_ballPoissonIntegral`). For continuous boundary
data `g` on `sphere 0 1` and `z : sphere 0 1`, `ballPoissonIntegral g x` tends to `g z` as `x`
approaches `z` within `ball 0 1`. -/
theorem tendsto_ballPoissonIntegral
    {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Continuous g) (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (ballPoissonIntegral g) (𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n))) (𝓝 (g z)) :=
  TauCeti.tendsto_ballPoissonIntegral hg z

end

end PDEBase.Elliptic
