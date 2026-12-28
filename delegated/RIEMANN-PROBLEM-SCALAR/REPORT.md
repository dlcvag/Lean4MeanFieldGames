# Report: `RIEMANN-PROBLEM-SCALAR`

## 1. What Was Stated and Proved

All target results from L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`, PDF page offset `+16`), §3.4.1–§3.4.4, were stated and proved without `sorry`, new axioms, or metaprogramming, with exact character-for-character matching signatures recorded in `docs/proposals/RIEMANN-PROBLEM-SCALAR.md`:

- **`lean/PDEBase/Hyperbolic/RankineHugoniot.lean`** (975 lines, namespace `PDEBase.Hyperbolic`):
  - `IsIntegralSolution`: integral solution of $u_t + F(u)_x = 0$ on $\mathbb{R} \times (0, \infty)$ with initial datum $g$ on $\mathbb{R} \times \{0\}$, requiring $u \in L^\infty(\mathbb{R} \times (0, \infty))$ (`MemLp ... ⊤`) and, for every $C^1$ test function $v$ on $\{p : \mathbb{R} \times \mathbb{R} \mid 0 \le p.2\}$ whose support in $\mathbb{R} \times [0, \infty)$ has compact closure, explicit `IntegrableOn` and `Integrable` witnesses together with the vanishing of the sum of the space-time and initial integrals (§3.4.1, Definition and eqs. (2), (4), printed p. 136; §3.4.3, eq. (37)(i), printed p. 149).
  - `isIntegralSolution_piecewiseConst_iff`: exact `↔` characterization showing that if $g(x) = u_l$ for $x < x_0$, $g(x) = u_r$ for $x > x_0$, $u(x, t) = u_l$ for $x < x_0 + \sigma t$ ($t > 0$), and $u(x, t) = u_r$ for $x > x_0 + \sigma t$ ($t > 0$), then `IsIntegralSolution F g u` holds if and only if the Rankine–Hugoniot jump condition `F u_l - F u_r = σ * (u_l - u_r)` holds (§3.4.1, eqs. (10)–(12), printed pp. 138–140). Values along the measure-zero line $x = x_0 + \sigma t$ and at $x_0$ are left completely unconstrained, and no regularity or convexity hypothesis on $F$ is needed. The proof uses Fubini's theorem, the shear $x = y + \sigma t$, and the one-dimensional fundamental theorem of calculus for the pairing formula, together with an explicit $C^1$ compactly supported polynomial bump localized along the shock line for the converse.

- **`lean/PDEBase/Hyperbolic/RiemannProblem.lean`** (986 lines, namespace `PDEBase.Hyperbolic`):
  - `SatisfiesEntropyCondition`, `riemannInit`, `riemannShock`, `fluxDerivInv`, `riemannRarefaction`: definitions for the one-sided jump entropy condition (§3.4.3, Definition, eq. (36), printed p. 148), Riemann initial data (eq. (53), p. 153), shock wave (eqs. (54)–(55), pp. 153–154), inverse flux derivative $G = (F')^{-1}$ (§3.4.2, eq. (28), p. 144), and centered rarefaction wave (eq. (56), p. 154).
  - `fluxDerivInv_spec`: for $F \in C^2(\mathbb{R})$ with $F''(z) \ge \theta > 0$ everywhere, `fluxDerivInv F` is a global two-sided inverse to `deriv F`, strictly increasing, $C^1(\mathbb{R})$, and $(1 / \theta)$-Lipschitz (`fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ` for $y_1 \le y_2$).
  - `riemann_problem_shock` (§3.4.4, Theorem 4 (i), printed pp. 153–154, without uniqueness): for $C^2$ uniformly convex $F$ ($\forall z, \theta \le F''(z)$ with $\theta > 0$) and $u_r < u_l$, `riemannShock F u_l u_r` is an integral solution for `riemannInit u_l u_r`, satisfies `SatisfiesEntropyCondition` (with $C = 0$), and satisfies Lax's shock entropy inequalities `deriv F u_r < σ ∧ σ < deriv F u_l` (§3.4.1, eq. (17), p. 142, verified in Step 1 of Theorem 4 on p. 154).
  - `riemann_problem_rarefaction` (§3.4.4, Theorem 4 (ii), printed pp. 154–155, without uniqueness): for $C^2$ uniformly convex $F$ and $u_l < u_r$, `riemannRarefaction F u_l u_r` is an integral solution for `riemannInit u_l u_r`, satisfies `SatisfiesEntropyCondition`, is continuous on $\{p : \mathbb{R} \times \mathbb{R} \mid 0 < p.2\}$, and satisfies the explicit Oleinik jump bound `u (x + z) t - u x t ≤ (1 / θ) / t * z` for all $x \in \mathbb{R}$, $t > 0$, $z > 0$. (Note: for the degenerate equal-state case $u_l = u_r = c$, the constant function $(x, t) \mapsto c$ is already covered directly by `isIntegralSolution_piecewiseConst_iff` with $u_l = u_r = c$ and trivially satisfies `SatisfiesEntropyCondition` with $C = 0$.)

## 2. What Mathlib and the Library Already Had

- **Searched `.lake/packages/mathlib` and `lean/`**: Neither Mathlib nor `lean/` had any definitions or theorems on scalar conservation laws, integral/entropy solutions, the Rankine–Hugoniot condition, or Riemann's problem (`lean/PDEBase/Hyperbolic/` contained only `DAlembert.lean` for the 1D linear wave equation).
- **Reused from Mathlib**: Fubini's theorem (`integral_prod`, `Integrable.fubini`), 1D fundamental theorem of calculus on compact intervals (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Continuous.integral_hasStrictDerivAt`), intermediate value theorem (`intermediate_value_Icc`), mean value theorem (`exists_hasDerivAt_eq_slope`, `monotone_of_deriv_nonneg`), inverse derivative (`HasDerivAt.of_local_left_inverse`), and Lebesgue's dominated convergence theorem (`tendsto_integral_of_dominated_convergence`).

## 3. What Was Left Out and Why

- **Uniqueness clause of Evans §3.4.4 Theorem 4 (i) and (ii)** (printed pp. 153–155): Evans proves that the shock wave ($u_l > u_r$) and rarefaction wave ($u_l < u_r$) are the *unique* entropy solutions by invoking §3.4.3 Theorem 3 ($L^1$-contraction / uniqueness of entropy solutions, printed pp. 149–153), which is not yet in the library. As instructed in `TASK.md`, the uniqueness clause was left out and noted in the module and theorem docstrings, `docs/proposals/RIEMANN-PROBLEM-SCALAR.md`, and here.

## 4. New Public Definitions Requiring Owner Approval

None of the new definitions were placed under `Spec/`. All six live in the two task modules under namespace `PDEBase.Hyperbolic` and require the owner's approval before challenges or vault notes freeze them:

1. `PDEBase.Hyperbolic.IsIntegralSolution` (`lean/PDEBase/Hyperbolic/RankineHugoniot.lean`) — integral solution of $u_t + F(u)_x = 0$, $u(\cdot, 0) = g$ with `MemLp ... ⊤` and explicit `IntegrableOn` / `Integrable` witnesses against $C^1$ compactly supported test functions on $\mathbb{R} \times [0, \infty)$.
2. `PDEBase.Hyperbolic.SatisfiesEntropyCondition` (`lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — Evans's one-sided jump entropy condition `∃ C ≥ 0, ∀ x t z, 0 < t → 0 < z → u (x + z) t - u x t ≤ C / t * z` (§3.4.3, Definition, eq. (36), p. 148).
3. `PDEBase.Hyperbolic.riemannInit` (`lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — piecewise-constant Riemann initial data `if x < 0 then u_l else u_r` (§3.4.4, eq. (53), p. 153).
4. `PDEBase.Hyperbolic.riemannShock` (`lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — Riemann shock wave formula `if x / t < (F u_l - F u_r) / (u_l - u_r) then u_l else u_r` (§3.4.4, eqs. (54)–(55), pp. 153–154).
5. `PDEBase.Hyperbolic.fluxDerivInv` (`lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — inverse flux derivative `Function.invFun (deriv F)` (§3.4.2, eq. (28), p. 144).
6. `PDEBase.Hyperbolic.riemannRarefaction` (`lean/PDEBase/Hyperbolic/RiemannProblem.lean`) — centered rarefaction wave formula (§3.4.4, eq. (56), p. 154).

## 5. Notes and Representation Details

- **Edition equation numbering**: `TASK.md` refers to "identity (10) of Section 3.4.1" for the definition of an integral solution. In the 2nd edition (`Evans2010.pdf`), the integral-solution identity is equation (4) in the Definition on printed p. 136 (repeated as equation (37)(i) on printed p. 149), while equations (10)–(12) on printed pp. 138–139 are the Rankine–Hugoniot jump identities. Both references are cited in the docstrings.
- **Test functions on $\mathbb{R} \times [0, \infty)$**: `IsIntegralSolution` quantifies over `v : ℝ × ℝ → ℝ` with `ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}` and `IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})` as specified in `TASK.md`. Since `{p | 0 ≤ p.2}` is closed in `ℝ × ℝ` and is an open neighborhood of every point with `0 < p.2`, relative closure coincides with ambient `closure`, `IsIntegralSolution` depends only on `v` restricted to $\mathbb{R} \times [0, \infty)$, and both partial derivatives `deriv (fun s => v (p.1, s)) p.2` and `deriv (fun y => v (y, p.2)) p.1` exist classically everywhere on $\{p \mid 0 < p.2\}$.
- **Entropy condition (36) vs (37)(ii)**: Evans defines "the entropy condition" on printed p. 148 by equation (36) (`u(x + z, t) - u(x, t) ≤ (C / t) * z` for $t > 0, z > 0$), and in Theorem 4 on pp. 154–155 verifies `≤ 0` for the shock and `≤ ((1 / θ) / t) * z` for the rarefaction wave. Including `0 ≤ C` in `SatisfiesEntropyCondition` is equivalent to the unconstrained existential (replace $C$ by $\max(C, 0)$) and immediately implies the `C * (1 + 1 / t) * z` bound of equation (37)(ii) on printed p. 149 for all $t > 0, z > 0$.

## 6. Verification

- `lake build PDEBase.Hyperbolic.RankineHugoniot PDEBase.Hyperbolic.RiemannProblem check_axioms`: passed.
- `lake exe check_axioms PDEBase.Hyperbolic.RankineHugoniot PDEBase.Hyperbolic.RiemannProblem`: `check_axioms: OK (58 declarations)` (only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check`: passed.
