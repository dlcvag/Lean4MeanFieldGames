# Report: `ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE`

## What Was Done

1. **Formalized the Classical Weak Maximum Principle (`lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`)**:
   - Adapted and modified `lean/EllipticPdes/Existence/ClassicalMaximum.lean` from the pinned dependency `EllipticPDE` (commit `0ccb4cf910ea8f14c63247869d2f640203e03a4f`, Apache 2.0, by Alejandro Soto Franco), retaining the dual copyright header (`Alejandro Soto Franco, Diogo Gomes`) and module docstring provenance per `AGENTS.md`.
   - Kept all intermediate helper definitions (`traceHessian`, `IsUniformlyElliptic`, `nondivOperator`, `expInner`, `matrixCLM`, and abstract Hilbert-space lemmas) `private` inside `namespace PDEBase.Elliptic` so that the public theorem statements depend only on Mathlib primitives (`EuclideanSpace ℝ (Fin n)`, `fderiv`, `EuclideanSpace.single`, `ContDiffOn`, `ContinuousOn`, `IsOpen`, `Bornology.IsBounded`, `Set.Nonempty`, `closure`, `frontier`, `sSup`, `sInf`) and require no new definitions in `Spec/`.
   - Proved the three target theorems in `namespace PDEBase.Elliptic`:
     1. `PDEBase.Elliptic.weak_maximum_principle` (`Elliptic-Weak-Maximum-Principle`, Evans §6.4.1 Theorem 1, pp. 344–345): both the subsolution ($Lu \le 0$) maximum principle and the supersolution ($Lu \ge 0$) minimum principle for $c \equiv 0$, giving both explicit boundary extremum attainment ($\exists y \in \partial U$) and the supremum/infimum identities $\sup_{\bar{U}} u = \sup_{\partial U} u$ and $\inf_{\bar{U}} u = \inf_{\partial U} u$.
     2. `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order` (`Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order`, Evans §6.4.1 Theorem 2, pp. 346–347): both the subsolution ($\max_{\bar{U}} u \le \max_{\partial U} u^+$) and supersolution ($\min_{\bar{U}} u \ge -\max_{\partial U} u^-$) principles when $c(x) \ge 0$ in $U$, in both boundary-attainment and `sSup`/`sInf` forms.
     3. `PDEBase.Elliptic.classical_dirichlet_uniqueness` (`Elliptic-Classical-Dirichlet-Uniqueness`, Evans §6.4.1 corollary of Theorem 2, pp. 346–347; Gilbarg & Trudinger Theorem 3.3): uniqueness on $\bar{U}$ of classical $C^2(U) \cap C(\bar{U})$ solutions to $Lu = f$ in $U$, $u = g$ on $\partial U$ when $c \ge 0$.

2. **Wrote Proposal (`docs/proposals/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE.md`)**:
   - Provided the readable mathematical statements, literature citations (`evansPartialDifferentialEquations2010` §6.4.1 and `gilbargEllipticPartialDifferential2001` §3.1), and exact character-for-character Lean signatures for the three notes (`Elliptic-Weak-Maximum-Principle`, `Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order`, `Elliptic-Classical-Dirichlet-Uniqueness`).

## Verification

- `lake build PDEBase.Elliptic.WeakMaximumPrinciple check_axioms` succeeded with zero errors and zero warnings.
- `lake exe check_axioms PDEBase.Elliptic.WeakMaximumPrinciple` confirmed only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
- `python3 tools/mfg.py check` passed all gates.

## Notes for Landing

- Because `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean` ports and adapts code from `EllipticPDE` (`lean/EllipticPdes/Existence/ClassicalMaximum.lean` at commit `0ccb4cf`), a corresponding row in `NOTICE.md` should be added when landing this branch onto `main` (modifying `NOTICE.md` in the worker branch was omitted because `TASK.md` restricts this packet to the three files `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`, `docs/proposals/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE.md`, and `delegated/ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE/REPORT.md`).
