# CONTINUITY-EQUATION-INTERVAL-FORM: report

File: `lean/PDEBase/FokkerPlanck/ContinuityEquationIntervalForm.lean` (about 815 lines). Parts 1
(interval form) and 2 (initial trace) proved, no `sorry`, standard axioms only. Adapted from an
existing one-dimensional proof (cutoffs `ζ(x) τ_k(r) ψ`, forward form on `(0, T)` then on `[0, T]`
by continuity, subtraction for the interval form, initial trace by the fundamental lemma).

## Statements and changes from TASK.md

* `interval_form` and `initial_trace` are stated with unpacked hypotheses exactly as proposed
  (`deriv` for the partial derivatives; all integrands proved integrable inside, via the helper
  `IsDensityCurve.integrable_mul`). `IsTestFunction` and `WeakContinuity` as proposed.
* Helper definitions in `PDEBase.FokkerPlanck.IntervalForm`: the structure `IsDensityCurve`
  (bundles the standing hypotheses of the theorems), the abbreviations `dx`, `dt`, the smooth
  step `st`, the cutoffs `zeta`, `tau`, and the functions `gfun`, `hfun`, `Psi`. All are
  proof-internal and need the owner's approval or can be made private.
* NOT done: part 3 (the open-interval variant, test functions supported in `ℝ × (0, T)` with no
  initial datum). It needs a second cutoff at time `0` with a second limit of a mollified Dirac
  mass, and the continuity extension of both sides to `[0, T]`; not attempted for lack of time.

## New definitions (owner approval needed)

`IsTestFunction`, `WeakContinuity` (as in the task), and the internal helpers listed above.

## Doubts

None known.
