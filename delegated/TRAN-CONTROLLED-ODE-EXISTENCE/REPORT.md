# Report: TRAN-CONTROLLED-ODE-EXISTENCE

## Proved (`lean/PDEBase/Control/ControlledODEExistence.lean`)
- `PDEBase.Control.controlledODE_exists`: a continuous-on-`[0,∞)` solution of the integral equation
  exists, under exactly the hypotheses of `controlledODE_unique`.
- `PDEBase.Control.controlledODE_exists_unique_lipschitz`: existence, `C`-Lipschitz in time, and
  uniqueness among curves continuous on `[0,∞)` (uses `controlledODE_lipschitz_time` and
  `controlledODE_unique`).
Signatures are in `docs/proposals/TRAN-CONTROLLED-ODE-EXISTENCE.md`.

## Proof
Picard iteration (not a contraction mapping): iterates of `y ↦ x + ∫₀ᵗ b(y,v)` from the constant `x`,
increments bounded by `(Ct)^(k+1)/(k+1)!`, summed with `Real.summable_pow_div_factorial`; the limit is
`C`-Lipschitz (limit of `C`-Lipschitz maps), and the equation passes to the limit by dominated
convergence (`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`). The book gives no
proof, so there was no book argument to follow.

## Mathlib
`Mathlib/Analysis/ODE/PicardLindelof.lean`: `IsPicardLindelof` requires `ContinuousOn (f · x)` in
time, so it does not apply to a measurable control. Not used.

## New definitions
One private auxiliary `PDEBase.Control.picard` (not exported); needs the owner's approval if
private definitions count.

## Notes
- A single constant `C` bounds `b` and is its Lipschitz constant, as in the book and the library.
  `C ≥ 0` is derived from `hb_bound` and `v 0`, so it is not a hypothesis.
- The control is `v : ℝ → V`; only `[0,∞)` matters. Solution values for `t < 0` are unconstrained,
  so uniqueness is stated on `t ≥ 0`.
- No misprints found. Nothing left unproved.

## Build
`lake build PDEBase.Control.ControlledODEExistence check_axioms`: "Build completed successfully
(9055 jobs)". `lake exe check_axioms PDEBase.Control.ControlledODEExistence`: "check_axioms: OK
(42 declarations)". No `sorry`.
