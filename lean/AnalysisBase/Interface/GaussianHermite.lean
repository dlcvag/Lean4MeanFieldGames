/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Interface to TauCeti's orthogonality of the Hermite polynomials under the Gaussian

Thin interface layer restating `TauCeti.integral_hermite_mul_hermite_gaussianReal`, from
`TauCeti/Analysis/SpecialFunctions/Hermite/Orthogonality.lean`, in
`AnalysisBase.Stochastic.Upstream`. Nothing is proved here: library modules compute moments of
the standard Gaussian, such as `E[(Z² - 1)²] = 2`, without importing TauCeti directly.
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace AnalysisBase.Stochastic.Upstream

/-- **The Hermite polynomials are orthogonal under the standard Gaussian**: for the probabilists'
Hermite polynomials `Hₙ` (`Polynomial.hermite`),
`∫ x, Hₘ(x) Hₙ(x) ∂(gaussianReal 0 1) = if m = n then n! else 0`. -/
theorem integral_hermite_mul_hermite_gaussianReal (m n : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) ∂(gaussianReal 0 1))
      = if m = n then (n.factorial : ℝ) else 0 :=
  TauCeti.integral_hermite_mul_hermite_gaussianReal m n

end AnalysisBase.Stochastic.Upstream
