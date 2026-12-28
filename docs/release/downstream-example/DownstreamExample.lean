-- Built locally on 15 December 2026 with a path requirement (docs/release/CLEAN_BUILD.md).
import Mathlib
import PDEBase.Parabolic.HeatCauchy

/-!
# Using Lean4MFG from another package

`PDEBase.Parabolic.heatKernel_pos` says that the fundamental solution `Φ` of the heat equation
is positive: `0 < Φ(x, t)` for every `x ∈ ℝⁿ` and `t > 0`. Here it is applied at `n = 1`, `x = 0`,
`t = 1`.
-/

example : 0 < PDEBase.Parabolic.heatKernel 1 (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  PDEBase.Parabolic.heatKernel_pos 0 one_pos

-- The same, for every point and time, with the implicit dimension left to unification.
example (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 < t) :
    0 < PDEBase.Parabolic.heatKernel 3 x t :=
  PDEBase.Parabolic.heatKernel_pos x ht
