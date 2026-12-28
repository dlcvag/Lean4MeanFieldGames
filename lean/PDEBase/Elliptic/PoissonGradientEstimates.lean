/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import PDEBase.Elliptic.PoissonGradientEstimates.CubeAndFirstEstimate
import PDEBase.Elliptic.PoissonGradientEstimates.CubeSameDirection
import PDEBase.Elliptic.PoissonGradientEstimates.LogLipschitz

/-!
# Gradient Estimates for Poisson's Equation by Comparison

This file proves the cube gradient estimate `(3.15)` and Theorem 3.9 (`(3.16)` and `(3.20)`)
from D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
(Classics in Mathematics, Springer, 2001), Chapter 3, Section 3.4, pp. 37–41:

* `PDEBase.Elliptic.gt_poisson_cube_gradient_estimate` (`(3.15)`, p. 37): gradient bound at
  the center of a cube `Q = (-d, d)ⁿ` for solutions of `Δu = f`, proved by odd reflection
  and a quadratic barrier on a half-cube.
* `PDEBase.Elliptic.gt_poisson_gradient_estimate` (Theorem 3.9, `(3.16)`, pp. 38, 41):
  interior gradient estimate `d_x ‖Du(x)‖ ≤ C(n) (M + K)` on an arbitrary open set `Ω ⊆ ℝⁿ`.
* `PDEBase.Elliptic.gt_poisson_gradient_log_lipschitz` (Theorem 3.9, `(3.20)`, pp. 39–41):
  interior log-Lipschitz gradient oscillation estimate on an arbitrary open set `Ω ⊆ ℝⁿ`.

This module is an umbrella that imports its three pieces, in
`PDEBase/Elliptic/PoissonGradientEstimates/`:

* `CubeAndFirstEstimate`: auxiliary lemmas, `(3.15)` and `(3.16)`;
* `CubeSameDirection`: auxiliaries for `(3.20)` and the same-direction estimate `(3.18)`;
* `LogLipschitz`: the transverse estimate `(3.19)` and `(3.20)`.
-/
