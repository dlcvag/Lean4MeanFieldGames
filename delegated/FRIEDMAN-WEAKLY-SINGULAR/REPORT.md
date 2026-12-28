# Report: FRIEDMAN-WEAKLY-SINGULAR

## Summary

Formalized A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), Section 5.4, Theorem 5.4.1
and Problem 5.4.1 (printed pp. 196–199): compactness and the Fredholm alternative for weakly
singular integral operators on $C(G, \mathbb{R})$ for compact $G \subseteq \mathbb{R}^n$.

## Files Written

- `lean/AnalysisBase/FunctionalAnalysis/WeaklySingularKernel.lean`
  - `integrableOn_ball_rpow_neg`: integrability of $\|x\|^{-\alpha}$ on Euclidean balls for
    $0 < \alpha < n$.
  - `weaklySingularIntegralOp`: bounded linear operator $T_K : C(G, \mathbb{R}) \toL[\mathbb{R}]
    C(G, \mathbb{R})$ defined by $(T_K f)(x) = \int_G K(x, y)\, f(y)\, dy$ for kernels $K$
    continuous off the diagonal on $G \times G$ with $|K(x, y)| \le C \|x - y\|^{-\alpha}$
    ($0 < \alpha < n$).
  - `weaklySingularIntegralOp_apply`: pointwise integral evaluation formula for
    `weaklySingularIntegralOp`.
  - `isCompactOperator_weaklySingularIntegralOp`: compactness (`IsCompactOperator`) of
    `weaklySingularIntegralOp`, proved by approximating $K$ by Friedman's continuous truncated
    kernels $K_\varepsilon$ (with exponent $\beta = (\alpha + n)/2$), proving compactness of
    continuous-kernel operators via `BoundedContinuousFunction.arzela_ascoli`, and passing to the
    operator-norm limit via `isCompactOperator_of_tendsto`.
- `lean/AnalysisBase/FunctionalAnalysis/WeaklySingularFredholm.lean`
  - `continuousOn_swap_kernel` and `bound_swap_kernel`: symmetry of the weak-singularity
    hypotheses under $(x, y) \mapsto (y, x)$.
  - `weaklySingular_fubini`: Fubini/Tonelli duality
    $\int_G (T_K f)(x)\, \psi(x)\, dx = \int_G f(y)\, (T_{K^*} \psi)(y)\, dy$.
  - `weaklySingular_fredholm_alternative`: full Fredholm alternative (Friedman Theorem 5.4.1,
    p. 198) for $f = g + \lambda T_K f$ on $C(G, \mathbb{R})$:
    1. Dichotomy: either unique solvability for every $g \in C(G, \mathbb{R})$ or existence of a
       nonzero solution to $f = \lambda T_K f$.
    2. Finite-dimensionality and equal dimension of $\ker(I - \lambda T_K)$ and
       $\ker(I - \lambda T_{K^*})$.
    3. Solvability of $f = g + \lambda T_K f$ if and only if
       $\int_G g(x)\, \psi(x)\, dx = 0$ for all $\psi \in \ker(I - \lambda T_{K^*})$.
- `docs/proposals/FRIEDMAN-WEAKLY-SINGULAR.md`: proposed vault notes, new definition record, and
  exact Lean signatures.

## Library Reuse

- Reused `fredholm_alternative` and `schauder_compact_adjoint` from
  `AnalysisBase.FunctionalAnalysis.CompactOperators`.
- Reused `BoundedContinuousFunction.arzela_ascoli`, `isCompactOperator_of_tendsto`,
  `integrableOn_Ioo_rpow_of_lt`, `integral_comp_smul`, and `MeasureTheory.integral_integral_swap`
  from Mathlib.
- New public definition: `AnalysisBase.FunctionalAnalysis.weaklySingularIntegralOp`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.WeaklySingularKernel AnalysisBase.FunctionalAnalysis.WeaklySingularFredholm check_axioms`:
  `Build completed successfully (9055 jobs).`
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeaklySingularKernel AnalysisBase.FunctionalAnalysis.WeaklySingularFredholm`:
  `check_axioms: OK (139 declarations)`
- `python3 tools/mfg.py check`:
  - `check_replay: OK (11291 declarations in 471 modules), in 83 s`
  - `check_axioms: OK (10452 declarations)`
  - `coherence: 462 notes, 0 problems`
  - Exit code 0 (note: pre-existing LaTeX build failure on unrelated
    `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` reported as non-fatal warning).
