/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the periodic grid `ℤ/N` with mesh `1/N`, differences and inner product

Definitions only. This file is part of the trusted specification layer. On the periodic grid
`ZMod N` with mesh `h = 1 / N`, it defines the forward and backward differences
`(D₊ y)ᵢ = N (yᵢ₊₁ - yᵢ)` and `(D₋ y)ᵢ = N (yᵢ - yᵢ₋₁)`, the discrete `L²` inner product
`⟨y, z⟩ₕ = h ∑ᵢ yᵢ zᵢ`, and the discrete spectral gap `4 N² sin²(π / N)`.

The intended regime is `N ≥ 1`: the grid has `N` points, the mesh is `1 / N`, and the inner
product needs `NeZero N` to sum over the grid. For `N = 0` Lean's division by `0` is `0` and the
type `ZMod 0` is `ℤ`, which is not meant.

## Main definitions

* `NumericsBase.Schemes.periodicForwardDiff`, `NumericsBase.Schemes.periodicBackwardDiff`.
* `NumericsBase.Schemes.periodicGridInner`.
* `NumericsBase.Schemes.periodicGridGap`.
-/

set_option autoImplicit false

noncomputable section

namespace NumericsBase.Schemes

/-- Forward periodic difference `(D₊ y)ᵢ = N (yᵢ₊₁ - yᵢ)` on `ZMod N`, with mesh `1 / N`. -/
def periodicForwardDiff (N : ℕ) (y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (N : ℝ) * (y (i + 1) - y i)

/-- Backward periodic difference `(D₋ y)ᵢ = N (yᵢ - yᵢ₋₁)` on `ZMod N`, with mesh `1 / N`. -/
def periodicBackwardDiff (N : ℕ) (y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (N : ℝ) * (y i - y (i - 1))

/-- The discrete `L²` inner product `⟨y, z⟩ₕ = h ∑ᵢ yᵢ zᵢ` on `ZMod N`, with mesh `h = 1 / N`. -/
def periodicGridInner (N : ℕ) [NeZero N] (y z : ZMod N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : ZMod N, y i * z i

/-- The discrete spectral gap `λ₁,N = 4 N² sin²(π / N)`. -/
def periodicGridGap (N : ℕ) : ℝ :=
  4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi / (N : ℝ))) ^ 2

end NumericsBase.Schemes
