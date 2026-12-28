# Audit comparison: `GU-Theorem-Maximal-U-Exists`

Verdict: PASS

Revised on 4 December 2026: `ProblemSetting.measurable_H` was replaced by `ProblemSetting.aemeasurable_H` (owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md`), resolving `GU-BOREL-H`; the theorem is now exact for Carathéodory Lebesgue-measurable Hamiltonians.

## Source reconstruction

- **Source:** Gomes and Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (arXiv:2606.28378v1), `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, Theorem 1.8 (`\label{maximal-u-exists}`, lines 401–417), with Problem 1 (`\label{prob.mfg}`, lines 202–217), Definition 1.1 (`\label{def.strong.sol}`, lines 241–285), Definition 1.7 (`\label{def:u-classes-at-given-m}`, lines 378–397), and Assumptions 1, 1+, 2, 3, 4, 5, 6 (lines 537–721).
- **Premises in source:**
  - Setting of Problem 1: $d \in \mathbb{N}$ ($d \ge 1$ for the $d$-dimensional torus $\mathbb{T}^d$), horizon $T > 0$, open cylinder $Q = (0,T) \times \mathbb{T}^d$; Hamiltonian $H : Q \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}$ Lebesgue measurable with $(p,m) \mapsto H(t,x,p,m)$ and $D_p H(t,x,p,m)$ continuous for a.e. $(t,x) \in Q$; $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$; $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$.
  - Standing exponents $\alpha > 1$, $\beta > 1$, $\beta' = \beta/(\beta-1)$ (`eq:alpha.beta`, line 604).
  - Assumption 1 (`onH.monotone`): Lasry–Lions monotonicity for a.e. $(t,x) \in Q$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+_0$.
  - Assumption 2 (`onH.powergrowth`): $C > 0$ and $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$ with $V \ge 1$ a.e. and $\int_Q V^{\beta'} \le C$, satisfying the three power-growth bounds on $H(t,x,0,m)$, $D_p H$, and $H(t,x,p,m)$.
  - Assumption 5 (`onH.highest-order-p.has-no-txm`): nondecreasing $R : \mathbb{R}^+_0 \to \mathbb{R}^+_0$ with $R \ge 1$ and the deviation bound on $H(t,x,p,m) - H(t',x',p,0)$.
- **Conclusions in source:**
  - **(I)** Under additionally Assumption 3 (`onH.high-order-p.has-no-m`) and Assumption 4 (`onH.remedy-bound`), for every $m \in L^\beta(Q; \mathbb{R}^+_0)$ with $\mathcal{U}(m)$ nonempty, there exists a (necessarily unique) $u^* \in \mathcal{U}(m)$ such that $u \le u^*$ a.e. for all $u \in \mathcal{S}(m)$, and $\mathcal{U}(m)$ consists exactly of those $u \in \mathcal{S}(m)$ with $u = u^*$ a.e. on $\{m > 0\}$ and $u(0,\cdot) = u^*(0,\cdot)$ a.e. on $\{m_0 > 0\}$.
  - **(II)** Under additionally Assumption 1+ (`onH.strict-monotone`) and Assumption 6 (`onH.high-order-pm.has-no-tx`), there is at most one $m \in L^\beta(Q; \mathbb{R}^+_0)$ (up to a.e. equality) with $\mathcal{U}(m)$ nonempty.

## Binder table

Target declaration: `TimeDependentMFGChallenge.Theorems.maximal_u_exists` in `Challenges.Papers.GomesUcer2026.MainTheorems`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in Problem 1, line 200. |
| `[Fact (0 < d)]` | standing | Paper convention that $\mathbb{N}$ for the dimension of $\mathbb{T}^d$ means $d \ge 1$. |
| `(T : ℝ)` | source | Finite time horizon $T$ of $Q = (0,T) \times \mathbb{T}^d$, lines 200 and 203. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H$ of Problem 1, line 204. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H$ of Problem 1, line 204 (tied to `H` by `hset.hasFDerivAt_H_p`). |
| `(m₀ : Field d)` | source | Initial distribution $m_0$ of Problem 1, line 205. |
| `(uT : Field d)` | source | Terminal cost $u_T$ of Problem 1, line 205. |
| `hset.horizon_pos : 0 < T` | standing | Nonempty time horizon $Q = (0,T) \times \mathbb{T}^d$ of Problem 1. |
| `hset.periodic_H` | source | $H$ is defined on $Q = (0,T) \times \mathbb{T}^d$, modeled by space-periodic functions on $\mathbb{R} \times \mathbb{R}^d$. |
| `hset.aemeasurable_H` | ruled | Carathéodory section Lebesgue measurability of $H$ on $Q$ (owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md`, replacing `measurable_H` and resolving `GU-BOREL-H`); implied by joint Lebesgue measurability + continuity in $(p,m)$. |
| `hset.continuous_H_pm` | source | Continuity of $(p,m) \mapsto H(t,x,p,m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t,x) \in Q$, line 204. |
| `hset.hasFDerivAt_H_p` | source | $D_p H$ is the $p$-gradient of $H$ for a.e. $(t,x) \in Q$ and all $p \in \mathbb{R}^d$, $m \ge 0$, line 204. |
| `hset.continuous_DpH_pm` | source | Continuity of $(p,m) \mapsto D_p H(t,x,p,m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t,x) \in Q$, line 204. |
| `hset.initial_continuous` | source | $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$, line 205. |
| `hset.initial_periodic` | source | $m_0$ defined on $\mathbb{T}^d$, modeled by periodic functions. |
| `hset.initial_nonneg` | source | $m_0$ takes values in $\mathbb{R}^+_0$, line 205. |
| `hset.terminal_contDiff` | source | $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$, line 205. |
| `hset.terminal_periodic` | source | $u_T$ defined on $\mathbb{T}^d$, modeled by periodic functions. |
| `hmon.monotone` | source | Assumption 1 (`onH.monotone`), lines 537–547. |
| `hpow.C`, `hpow.hC` | source | Positive constant $C > 0$ in Assumption 2 (`onH.powergrowth`), line 609. |
| `hpow.α`, `hpow.hα`, `hpow.β`, `hpow.hβ` | source | Fixed exponents $\alpha > 1$, $\beta > 1$ in `eq:alpha.beta`, line 604. |
| `hpow.V`, `hpow.V_memLp` | source | Potential $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$ in Assumption 2, line 609. |
| `hpow.V_ge_one`, `hpow.V_integral_le` | source | Normalization $V \ge 1$ a.e. and $\int_Q V^{\beta'} \le C$ in `eq:assH.potential`, lines 617–621. |
| `hpow.H_zero_momentum_upper` | source | Bound `eq:assH.upper.simple` on $H(t,x,0,m)$, line 612. |
| `hpow.DpH_upper` | source | Bound `eq:assH.DpH.upper.simple` on $D_p H$, line 613 (sup norm on `Fin d → ℝ` is equivalent to Euclidean norm, absorbed into $C$). |
| `hpow.H_lower` | source | Bound `eq:assH.lower.simple` on $H(t,x,p,m)$, line 614. |
| `hhigh.R`, `hhigh.R_monotone`, `hhigh.R_ge_one`, `hhigh.bound` | source | Assumption 5 (`onH.highest-order-p.has-no-txm`), lines 659–666. |
| `HypothesisNoDensityHighOrder T H hpow` (`bound`) in (I) | source | Assumption 3 (`onH.high-order-p.has-no-m`), lines 640–646, assumed in Theorem 1.8(I). |
| `HypothesisNoTimeSpaceHighOrder T H hpow` (`bound`) in (I) | source | Assumption 4 (`onH.remedy-bound`), lines 648–655, assumed in Theorem 1.8(I). |
| `m : STField d`, `IsDensity T hpow.β m` (`memLp`, `nonneg`) in (I) | source | Density $m \in L^\beta(Q; \mathbb{R}^+_0)$ in Theorem 1.8(I), line 405. |
| `(ValueClassU ... m).Nonempty` in (I) | source | Nonemptiness of $\mathcal{U}(m)$ in Theorem 1.8(I), line 405. |
| `HypothesisSemiStrictMonotone T H DpH` (`toHypothesisMonotone`, `strict`) in (II) | source | Assumption 1+ (`onH.strict-monotone`), lines 597–599, assumed in Theorem 1.8(II). |
| `HypothesisJointHighOrderFree T H hpow` (`bound`) in (II) | source | Assumption 6 (`onH.high-order-pm.has-no-tx`), lines 712–721, assumed in Theorem 1.8(II). |
| `m₁ m₂ : STField d`, `IsDensity ... m₁`, `IsDensity ... m₂`, `(ValueClassU ... m₁).Nonempty`, `(ValueClassU ... m₂).Nonempty` in (II) | source | Two densities $m_1, m_2 \in L^\beta(Q; \mathbb{R}^+_0)$ with nonempty $\mathcal{U}(m_i)$ expressing "at most one $m$" in Theorem 1.8(II), line 414. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** In (I), the maximal value function `ustar` depends on the problem data, assumptions, and fixed density `m`, matching the source. No uniform quantitative constants are claimed in the conclusion.
- **Uniqueness of `ustar`:** Uniqueness up to null sets follows immediately from `ustar ∈ ValueClassU ⊆ SubsolutionClassS` and domination of all elements of `SubsolutionClassS` a.e., matching the source's parenthetical "(a necessarily unique)".
- **No vacuity in `InitialTracesAgree`:** Both `u ∈ SubsolutionClassS` and `ustar ∈ ValueClassU` carry `IsBVCylinder` witnesses, so both admit initial traces `u0, w0` (unique a.e.), and the universal quantification over traces in `InitialTracesAgree` is non-vacuous.
- **Note vs. Lean:** The note's Statement and Fidelity section match `maximal_u_exists` faithfully and document the 30 November 2026 change to Carathéodory Lebesgue measurability (`aemeasurable_H`), resolving `GU-BOREL-H`.

## Coherence warnings

None reported by `mfg.py coherence` for `GU-Theorem-Maximal-U-Exists`.
