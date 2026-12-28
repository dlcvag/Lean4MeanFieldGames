# Audit comparison: `GU-Theorem-Strong-Exists`

Verdict: PASS

Revised on 4 December 2026: `ProblemSetting.measurable_H` was replaced by `ProblemSetting.aemeasurable_H` (owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md`), resolving `GU-BOREL-H`; the theorem is now exact for Carathéodory Lebesgue-measurable Hamiltonians.

## Source reconstruction

- **Source:** Gomes and Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (arXiv:2606.28378v1), `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, Corollary 1.9 (`\label{strong.exists}`, lines 426–440), with Problem 1 (`\label{prob.mfg}`, lines 202–217), Definition 1.1 (`\label{def.strong.sol}`, lines 241–285), and Assumptions 1+, 2, 6, 7A, 7B (lines 597–622, 712–721, 843–862).
- **Premises in source:**
  - Setting of Problem 1: $d \in \mathbb{N}$ ($d \ge 1$), horizon $T > 0$, open cylinder $Q = (0,T) \times \mathbb{T}^d$; Hamiltonian $H : Q \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}$ Lebesgue measurable with $(p,m) \mapsto H(t,x,p,m)$ and $D_p H(t,x,p,m)$ continuous for a.e. $(t,x) \in Q$; $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$; $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$.
  - Standing exponents $\alpha > 1$, $\beta > 1$, $\beta' = \beta/(\beta-1)$ (`eq:alpha.beta`, line 604).
  - Assumption 1+ (`onH.strict-monotone`): Lasry–Lions monotonicity with strict inequality whenever $m_1 \neq m_2$.
  - Assumption 2 (`onH.powergrowth`): $C > 0$, $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$ with $V \ge 1$ a.e. and $\int_Q V^{\beta'} \le C$, and the three basic power-growth bounds.
  - Assumption 6 (`onH.high-order-pm.has-no-tx`): triple-difference deviation bound.
  - One of Assumption 7A (`onH.Lagrangianlowerbound`: $\operatorname{ess\,sup}_Q H(t,x,0,0) < \infty$) or Assumption 7B (`onm0.lowerbound`: $m_0(x) > 0$ for all $x \in \mathbb{T}^d$).
- **Conclusion in source:** There exists a unique pair $(m, u)$ such that:
  - $(m, u)$ is an MFG-solution (Definition 1.1) satisfying the five integrability bounds (`integrability.further.m`, `.du`, `.ut`, `.mdu`, `.H`);
  - for any other MFG-solution $(m', u')$ satisfying the same five integrability bounds, $m' = m$ a.e. in $Q$, $u' \le u$ a.e. in $Q$, $u' = u$ a.e. on $\{m > 0\}$, and $u'(0, \cdot) = u(0, \cdot)$ a.e. on $\{m_0 > 0\}$.

## Binder table

Target declaration: `TimeDependentMFGChallenge.Theorems.strong_exists` in `Challenges.Papers.GomesUcer2026.MainTheorems`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in Problem 1, line 200. |
| `[Fact (0 < d)]` | standing | Paper convention that $\mathbb{N}$ for the dimension of $\mathbb{T}^d$ means $d \ge 1$. |
| `(T : ℝ)` | source | Finite time horizon $T$ of $Q = (0,T) \times \mathbb{T}^d$, lines 200 and 203. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H$ of Problem 1, line 204. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H$ of Problem 1, line 204. |
| `(m₀ : Field d)` | source | Initial distribution $m_0$ of Problem 1, line 205. |
| `(uT : Field d)` | source | Terminal cost $u_T$ of Problem 1, line 205. |
| `hset.horizon_pos : 0 < T` | standing | Nonempty time horizon $Q = (0,T) \times \mathbb{T}^d$ of Problem 1. |
| `hset.periodic_H` | source | $H$ is defined on $Q = (0,T) \times \mathbb{T}^d$, modeled by space-periodic functions. |
| `hset.aemeasurable_H` | ruled | Carathéodory section Lebesgue measurability of $H$ on $Q$ (owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md`, replacing `measurable_H` and resolving `GU-BOREL-H`); implied by joint Lebesgue measurability + continuity in $(p,m)$. |
| `hset.continuous_H_pm` | source | Continuity of $(p,m) \mapsto H(t,x,p,m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t,x) \in Q$, line 204. |
| `hset.hasFDerivAt_H_p` | source | $D_p H$ is the $p$-gradient of $H$ for a.e. $(t,x) \in Q$ and all $p \in \mathbb{R}^d$, $m \ge 0$, line 204. |
| `hset.continuous_DpH_pm` | source | Continuity of $(p,m) \mapsto D_p H(t,x,p,m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t,x) \in Q$, line 204. |
| `hset.initial_continuous` | source | $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$, line 205. |
| `hset.initial_periodic` | source | $m_0$ defined on $\mathbb{T}^d$, modeled by periodic functions. |
| `hset.initial_nonneg` | source | $m_0$ takes values in $\mathbb{R}^+_0$, line 205. |
| `hset.terminal_contDiff` | source | $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$, line 205. |
| `hset.terminal_periodic` | source | $u_T$ defined on $\mathbb{T}^d$, modeled by periodic functions. |
| `hmon.toHypothesisMonotone.monotone` | source | Monotonicity part of Assumption 1+ (`onH.strict-monotone`), lines 537–547 and 597–599. |
| `hmon.strict` | source | Strict inequality for $m_1 \neq m_2$ in Assumption 1+ (`onH.strict-monotone`), lines 597–599. |
| `hpow.C`, `hpow.hC` | source | Positive constant $C > 0$ in Assumption 2 (`onH.powergrowth`), line 609. |
| `hpow.α`, `hpow.hα`, `hpow.β`, `hpow.hβ` | source | Fixed exponents $\alpha > 1$, $\beta > 1$ in `eq:alpha.beta`, line 604. |
| `hpow.V`, `hpow.V_memLp` | source | Potential $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$ in Assumption 2, line 609. |
| `hpow.V_ge_one`, `hpow.V_integral_le` | source | Normalization $V \ge 1$ a.e. and $\int_Q V^{\beta'} \le C$ in `eq:assH.potential`, lines 617–621. |
| `hpow.H_zero_momentum_upper` | source | Bound `eq:assH.upper.simple` on $H(t,x,0,m)$, line 612. |
| `hpow.DpH_upper` | source | Bound `eq:assH.DpH.upper.simple` on $D_p H$, line 613 (sup norm equivalent to Euclidean norm, absorbed into $C$). |
| `hpow.H_lower` | source | Bound `eq:assH.lower.simple` on $H(t,x,p,m)$, line 614. |
| `hjoint.bound` | source | Assumption 6 (`onH.high-order-pm.has-no-tx`), lines 712–721. |
| `hlow` (`HypothesisLagrangianLowerBound.bound` or `HypothesisPositiveInitialDensity.pos`) | source | Disjunction of Assumption 7A (`onH.Lagrangianlowerbound`, line 845) and Assumption 7B (`onm0.lowerbound`, line 861), assumed in Corollary 1.9, line 427. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The witnesses `m` and `u` depend on the problem data and assumptions, matching the source. No uniform quantitative constants are claimed.
- **Uniqueness:** Uniqueness of `(m, u)` up to null sets follows immediately by applying the maximality clause to any two pairs satisfying the conclusion in both orders (`m' = m` a.e. and `u' ≤ u ≤ u'` a.e.).
- **No vacuity:** Both `(m, u)` and `(m', u')` satisfy `IsRegularMFGPair`, which supplies `IsBVCylinder` witnesses for `u` and `u'`, so initial traces exist and `InitialTracesAgree T m₀ u' u` is non-vacuous.
- **Note vs. Lean:** The note's Statement and Fidelity section match `strong_exists` faithfully and document the 30 November 2026 change to Carathéodory Lebesgue measurability (`aemeasurable_H`), resolving `GU-BOREL-H`.

## Coherence warnings

None reported by `mfg.py coherence` for `GU-Theorem-Strong-Exists`.
