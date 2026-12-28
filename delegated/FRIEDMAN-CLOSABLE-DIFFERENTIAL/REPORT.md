# Report for FRIEDMAN-CLOSABLE-DIFFERENTIAL

## Summary

Stated and proved Theorem 4.7.2 of A. Friedman, *Foundations of Modern Analysis* (Dover, 1982, printed p. 146) in full generality for constant-coefficient linear partial differential operators of arbitrary order $m$ on an open set $\Omega \subseteq \mathbb{R}^n$ in $L^p(\Omega)$ ($1 \le p < \infty$), in both the direct sequential form and Mathlib's `LinearPMap.IsClosable` form, together with the first-order special case and compactly supported integration by parts.

Files created:
- `lean/AnalysisBase/Sobolev/ClosableDifferentialOperator.lean`
- `docs/proposals/FRIEDMAN-CLOSABLE-DIFFERENTIAL.md`

## What Was Stated and Proved

1. **Compactly supported integration by parts:**
   - `AnalysisBase.Sobolev.integral_partialDeriv_mul_of_hasCompactSupport`: $\int_\Omega \partial_i u\,\varphi\,dx = -\int_\Omega u\,\partial_i \varphi\,dx$ for $u \in C^1(\Omega)$ and $\varphi \in C_c^\infty(\Omega)$.
   - `AnalysisBase.Sobolev.integral_constCoeffDiffOp_mul_of_hasCompactSupport`: $\int_\Omega (P(D) u)\,\varphi\,dx = \int_\Omega u\,(P(-D)\varphi)\,dx$ for $u \in C^m(\Omega)$, $P(D)$ of order $\le m$, and $\varphi \in C_c^\infty(\Omega)$.
2. **Sequential closability in $L^p(\Omega)$ (Theorem 4.7.2, p. 146):**
   - `AnalysisBase.Sobolev.constCoeffDiffOp_closable_lp`: if $u_k \in C^m(\Omega)$ with $u_k \to 0$ and $P(D) u_k \to v$ in $L^p(\Omega)$ ($1 \le p < \infty$), then $v = 0$ a.e. on $\Omega$.
   - `AnalysisBase.Sobolev.firstOrderDiffOp_closable_lp`: first-order special case $\sum_i a_i \partial_i u + c u$ stated without new definitions.
3. **Operator-theoretic closability (`LinearPMap.IsClosable`, Theorem 4.7.2, p. 146):**
   - `AnalysisBase.Sobolev.constCoeffDiffOpPMap_isClosable`: `(constCoeffDiffOpPMap hΩ p m S hS a).IsClosable` on `Lp ℝ p (volume.restrict Ω)` with domain Friedman's $\hat{C}^m(\Omega)$ (`cmHatSubmodule`).

## Mathlib / Library Reuse

- Reused `AnalysisBase.Domains.box_integration_by_parts_zero_boundary` for the compactly supported divergence/IBP step.
- Reused Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (Friedman Problem 3.3.6), `LinearPMap.IsClosable`, `Submodule.toLinearPMap`, `eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ`, and `ContDiffOn.fderiv_of_isOpen`.
- Searched Mathlib and `lean/` first: `LinearPMap.IsClosable` exists in Mathlib, but closability of differential operators in $L^p$ was absent from both Mathlib and `lean/`.

## New Definitions (Needing Owner Approval)

1. `AnalysisBase.Sobolev.iterPartialDeriv` — iterated coordinate partial derivative along `α : List (Fin n)`.
2. `AnalysisBase.Sobolev.constCoeffDiffOp` — constant-coefficient linear differential operator $P(D) = \sum_{\alpha \in S} a_\alpha D^\alpha$.
3. `AnalysisBase.Sobolev.cmHatSubmodule` — Friedman's domain $\hat{C}^m(\Omega)$ (eq. (4.7.4), p. 146) as a `Submodule ℝ (Lp ℝ p (volume.restrict Ω))`.
4. `AnalysisBase.Sobolev.constCoeffDiffOpPMap` — $P(D)$ as a `LinearPMap` on `Lp ℝ p (volume.restrict Ω)` with domain `cmHatSubmodule`.

## Nothing Left Unproved

Everything in the task (first-order, general-order, and `LinearPMap.IsClosable`) is proved with zero `sorry`, zero new axioms, and zero linter warnings.

## Verification

- `lake build AnalysisBase.Sobolev.ClosableDifferentialOperator check_axioms`: **PASSED** (`Build completed successfully (9054 jobs).`, zero linter warnings).
- `lake exe check_axioms AnalysisBase.Sobolev.ClosableDifferentialOperator`: **PASSED** (`check_axioms: OK (89 declarations)`).
- `python3 tools/mfg.py check`: **PASSED** (exit code 0):
  - `check_replay: OK (11286 declarations in 470 modules), in 89 s`
  - `check_axioms: OK (10447 declarations)`
  - `coherence: 462 notes, 0 problems`
  - (Pre-existing unrelated LaTeX error on `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` due to Unicode `∞`.)
