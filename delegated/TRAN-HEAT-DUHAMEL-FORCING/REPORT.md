# Report: TRAN-HEAT-DUHAMEL-FORCING

Written by the coordinating Claude session from the worker's final report: the worker's tool
refused to write this file.

## Summary

Duhamel's formula for `v_t − ε Δv = f` on `ℝⁿ` with a bounded forcing that has a bounded gradient.
All four items of `TASK.md` are proved without `sorry`, in `lean/PDEBase/Parabolic/HeatDuhamelForcing.lean`
(namespace `PDEBase.Parabolic`, 1766 lines). Signatures are in `docs/proposals/TRAN-HEAT-DUHAMEL-FORCING.md`.

`v = heatDuhamelBounded ε f`, with `v(x, t) = ∫₀ᵗ heatCauchy (f(·, s)) x (ε (t − s)) ds`. The hypotheses
on `f` are `IsDuhamelForcingOn T f M L`: continuous and bounded by `M` on `ℝⁿ × [0, T]`, `C¹` in `x`, and
`D_x f` continuous and bounded by `L` there.

## What was stated and proved

1. `heatDuhamelBounded_item1`: `v` is continuous on `ℝⁿ × [0, T]`, `v(·, 0) = 0`, `|v| ≤ t M`.
2. `heatDuhamelBounded_item2`: for `t ∈ (0, T]`, `v(·, t)` is `C²`, with
   `‖Dv‖ ≤ 2 · 2^{n/2} (t/ε)^{1/2} M` and `‖D²v‖ ≤ 2 · 2^{n/2} (t/ε)^{1/2} L`; the coordinate first and
   second derivatives are continuous on `ℝⁿ × (0, T]`.
3. `heatDuhamelBounded_isHeatRegular`, `heatDuhamelBounded_pde_on`: `v` is `IsHeatRegular T` and
   `v_t − ε Δv = f` on `ℝⁿ × (0, T)`.
4. `heat_viscous_duhamel_representation`: a bounded `IsHeatRegular T` solution `w` of `w_t − ε Δw = f`
   with `w(·, 0) = g` equals `heatCauchy g x (ε t) + v(x, t)` for `t ∈ (0, T]`.

## Method

- The time integral is rescaled as `t ∫₀¹ S(ε t u) f(·, t(1 − u)) du`, so every dominated-convergence
  argument runs on `(0, 1)` with the integrable bound `u^{-1/2}`.
- `D S g = S Dg` (`fderiv_heatCauchy_eq`) identifies `Dv · e` with the Duhamel integral of `D_x f · e`.
- The time derivative follows the plan of `TRAN-HEAT-BOUNDED-DUHAMEL`: `v(x, t) = ∫₀ᵗ (f + ε Δv)(x, σ) dσ`
  by the fundamental theorem of calculus in `σ` and Fubini on the triangle.
- `f` is clamped in time to `[0, T]` (`IsDuhamelForcingOn.clamp`).

## Deviations

- Item 4 assumes `g` continuous and bounded, not uniformly continuous: continuity of `S g` at `t = 0`
  comes from `heatCauchy_tendsto`. `0 < n` is used because `heat_viscous_uniqueness` needs it.
- The file has 1766 lines, over the guideline of about 1000; it could be split at its section comments.
- No book proof to follow: Tran takes the viscous solution from the literature (`chapter1-HJ.tex`,
  line 1295). The docstrings cite that place, with Evans §2.3.1, Theorem 2, as the model.

## New definitions needing owner approval

`heatDuhamelBounded`, `IsDuhamelForcing`, `IsDuhamelForcingOn`, and the helpers `heatDuhamelBoundedGrad`,
`heatDuhamelBoundedLap`, `heatLapKernel`, `dirDeriv`, `clampTime`, `heatSemigroupExt`,
`heatSemigroupDuhamel`.

## Verification

Compiled with `lean` through `with-slot` against the main checkout's build: no errors; warnings are
one `simpa` linter and two deprecated `Set.mem_setOf_eq`. `#print axioms` on the five main theorems:
`propext`, `Classical.choice`, `Quot.sound` only. `mfg.py check` was not run; the landing runs the gates.

## Misprints and open questions

None found. `heatDuhamelBounded` is defined for all `t` and is meaningful for `t ≥ 0` only.
