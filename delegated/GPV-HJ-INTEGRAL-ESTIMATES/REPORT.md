# Report: GPV-HJ-INTEGRAL-ESTIMATES

## Finding: task description mismatch and existing coverage in `PDEBase.Control`

Reading `GomesPimentelVoskanyan2016.pdf` (printed pp. 23–24, PDF pp. 23–24; PDF offset = 0) and `paper_registry/inventory/GomesPimentelVoskanyan2016-classified.csv` reveals that **Propositions 3.7 and 3.8 are not integral estimates for classical Hamilton–Jacobi solutions on the torus**:

- **Proposition 3.7 (Section 3.2.3, printed pp. 23–24):** Let $u$ be the deterministic optimal control value function (3.9) on $\mathbb{R}^d \times [0, T]$ with $V \in C^2$, and let $\mathbf{x}$ be a corresponding optimal trajectory. Then $\mathbf{p} = -\dot{\mathbf{x}}$ satisfies $\mathbf{p}(t') \in D_x^- u(\mathbf{x}(t'), t')$ for $t < t' \le T$ and $\mathbf{p}(t') \in D_x^+ u(\mathbf{x}(t'), t')$ for $t \le t' < T$.
- **Proposition 3.8 (Section 3.2.4, printed p. 24):** Let $u(x, t)$ be given by (3.9) with $\|V\|_{C^2(\mathbb{R}^d)} \le C$. Then there exist constants $C_0, C_1, C_2$ depending only on $u_T$ and $T - t$ such that $|u| \le C_0$, $|u(x + y, t) - u(x, t)| \le C_1 |y|$, and $u(x + y, t) + u(x - y, t) - 2 u(x, t) \le C_2 (1 + \frac{1}{T - t}) |y|^2$.

The task title (*"Integral estimates for Hamilton–Jacobi equations"*) and notes (pointing to `TorusModel.lean` and integration by parts in `TorusWeakDerivative.lean`) do not match Propositions 3.7–3.8; integral estimates on $\mathbb{T}^d$ in Chapter 3 of GPV appear later (e.g., Lemma 3.10 / Theorem 3.11 on pp. 25–26 and Lemma 3.17 / Proposition 3.18 on pp. 30–31).

## What the library already has

Both propositions are already covered in much greater generality in `lean/PDEBase/Control/` (for general Tonelli Lagrangians on $\mathbb{R}^d$):

1. **Proposition 3.7 (pp. 23–24 — sub- and superdifferential along an optimal trajectory):**
   - Superdifferential membership of the momentum along an optimal path is proved in `lean/PDEBase/Control/FirstVariation.lean` (`PDEBase.Control.superdifferential`).
   - (The companion subdifferential inclusion $p(t') \in D_x^- u(\mathbf{x}(t'), t')$ for $t < t' \le T$ is the symmetric perturbation on $[t, t']$ and belongs in `PDEBase.Control` alongside `FirstVariation.lean`, not in `PDEBase/HamiltonJacobi/IntegralEstimates.lean`.)
2. **Proposition 3.8 (p. 24 — boundedness, spatial Lipschitz, and spatial semiconcavity of the value function):**
   - Bounds on the value function: `lean/PDEBase/Control/ActionValueBasics.lean` (`PDEBase.Control.value_growth`, `PDEBase.Control.action_zero_le`, `PDEBase.Control.le_value`).
   - Spatial Lipschitz continuity: `lean/PDEBase/Control/DynamicProgramming.lean` (`PDEBase.Control.value_lipschitz_x`).
   - Spatial semiconcavity with $(1 + (T - t)^{-1})$ blow-up: `lean/PDEBase/Control/DynamicProgramming.lean` (`PDEBase.Control.value_semiconcave`).

## Action taken

Following the task rules (*"If it exists, the target is a thin restatement, or is dropped with a line in the report saying where it is"* and *"Don't create a file for a result you leave out"*):

- Dropped both results from `lean/PDEBase/HamiltonJacobi/IntegralEstimates.lean`.
- Created neither `lean/PDEBase/HamiltonJacobi/IntegralEstimates.lean` nor `docs/proposals/GPV-HJ-INTEGRAL-ESTIMATES.md`.
- No new definitions were introduced, and no Lean builds were required since no Lean files were added or modified.
- **Recommendation for the owner:** Close `GPV-HJ-INTEGRAL-ESTIMATES` (or replace it with a task targeting the actual torus integral estimates in GPV Chapter 3, such as Lemma 3.17 / Proposition 3.18 on pp. 30–31, or a `PDEBase/Control/` task for the subdifferential half of Proposition 3.7 if needed).
