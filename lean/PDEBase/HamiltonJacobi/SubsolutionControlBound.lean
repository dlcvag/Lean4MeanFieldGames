/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import PDEBase.HamiltonJacobi.SubsolutionControlBound.GaussianBounds
import PDEBase.HamiltonJacobi.SubsolutionControlBound.ControlBound

/-!
# Optimal-control upper bound for Hamilton–Jacobi subsolutions on the torus

Following D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), Section 3.4, Proposition 3.12 (printed pp. 27–28; PDF pp. 27–28), we analyze the
`L^∞` upper bound for nonnegative `C²` periodic subsolutions of the first-order Hamilton–Jacobi
inequality (3.28) `-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ 0` on `[0, T] × 𝕋^d` with `γ > 1` and
`p > d + 1`.

**Mathematical finding (error in GPV Proposition 3.12, pp. 27–28):**
As printed in the book, Proposition 3.12 claims
`‖u‖_{L^∞(𝕋^d × [0, T])} ≤ C + C ‖V‖_{L^p(𝕋^d × [0, T])}^{γ' p / (d + γ' p)}`.
For `d ≥ 1`, the exponent `θ = γ' p / (d + γ' p)` is strictly less than `1`, so this bound is
**false** for large negative constant potentials `V(t, x) = -K`, `u(t, x) = K (T - t)` (where
`u(T, ·) = 0`, `‖u‖_{L^∞} = K T` grows linearly in `K`, while `‖V‖_{L^p}^θ = O(K^θ) = o(K)`).
We prove this refutation in `gpv_prop_3_12_printed_false`.

The error in the book's proof occurs in (3.30) on p. 28: the `L^{p'}(𝕋^d)` norm of the periodized
Gaussian `∑_{k ∈ ℤ^d} G_ρ(· + k)` is bounded by `C (1 + ρ^{-d/p})`, not `C ρ^{-d/p}` (as
`ρ → ∞`, the periodized Gaussian approaches `1`, not `0`). Retaining the `+ 1` term from the
periodization yields the true bound (`subsolution_control_bound`):
`u(t, x) ≤ C + C ‖V‖_{L^p}^{γ' p / (d + γ' p)} + C ‖V‖_{L^p}`.

## Main declarations

* `PDEBase.HamiltonJacobi.gpv_prop_3_12_printed_false`: counterexample refuting the printed
  sublinear-only bound of GPV §3.4, Proposition 3.12 (pp. 27–28) for every `d ≥ 1`, `T > 0`,
  `γ > 1`, `p > d + 1`.
* `PDEBase.HamiltonJacobi.subsolution_control_bound`: corrected GPV §3.4, Proposition 3.12
  (pp. 27–28), proved by the book's straight-line optimal-control argument and Gaussian averaging.
* `PDEBase.HamiltonJacobi.subsolution_control_bound_top`: the endpoint `p = ∞` of Proposition
  3.12, `u(t, x) ≤ M_T + (T - t) ‖V‖_{L^∞}`, by integrating `u_t ≥ V ≥ -‖V‖_{L^∞}` in time.

This module is an umbrella that imports its pieces, in
`PDEBase/HamiltonJacobi/SubsolutionControlBound/`:

* `GaussianBounds`: The counterexample, the straight-line bound and Gaussian averaging
* `ControlBound`: The corrected Proposition 3.12 and its endpoint `p = ∞`
-/
