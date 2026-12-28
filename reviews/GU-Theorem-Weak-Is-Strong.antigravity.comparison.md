# Audit comparison: `GU-Theorem-Weak-Is-Strong`

Verdict: PASS

Revised on 4 December 2026: `ProblemSetting.measurable_H` was replaced by `ProblemSetting.aemeasurable_H` (owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md`), resolving `GU-BOREL-H`; the theorem is now exact for Carathéodory Lebesgue-measurable Hamiltonians.

## Source reconstruction

- **Source:** Gomes and Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (arXiv:2606.28378v1), `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, Theorem 1.6 (`\label{weak.is.strong}`, lines 371–375), with Problem 1 (`\label{prob.mfg}`, lines 202–217), Definition 1.1 (`\label{def.strong.sol}`, lines 241–285), Definition 1.3 (`\label{def.weak.sol}`, lines 326–337), Remark 1.4 (lines 339–344), and Assumptions 1, 2, 5 (lines 537–666).
- **Premises in source:**
  - Setting of Problem 1: $d \in \mathbb{N}$ ($d \ge 1$), horizon $T > 0$, open cylinder $Q = (0,T) \times \mathbb{T}^d$; Hamiltonian $H : Q \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}$ Lebesgue measurable with $(p,m) \mapsto H(t,x,p,m)$ and $D_p H(t,x,p,m)$ continuous for a.e. $(t,x) \in Q$; $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$; $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$.
  - Standing exponents $\alpha > 1$, $\beta > 1$, $\beta' = \beta/(\beta-1)$ (`eq:alpha.beta`, line 604).
  - Assumption 1 (`onH.monotone`): Lasry–Lions monotonicity.
  - Assumption 2 (`onH.powergrowth`): basic power growth with $C > 0$ and $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$, $V \ge 1$ a.e., $\int_Q V^{\beta'} \le C$.
  - Assumption 5 (`onH.highest-order-p.has-no-txm`): nondecreasing $R \ge 1$ and the highest-order momentum deviation bound.
  - A VI-solution $(m, u) \in L^1(Q; \mathbb{R}^+_0) \times BV(Q)$ (Definition 1.3 with Remark 1.4) satisfying the five integrability bounds `integrability.further.m`, `.du`, `.ut`, `.mdu`, and `.H`.
- **Conclusion in source:** $(m, u)$ is an MFG-solution to Problem 1 in the sense of Definition 1.1.

## Binder table

Target declaration: `TimeDependentMFGChallenge.Theorems.weak_is_strong` in `Challenges.Papers.GomesUcer2026.MainTheorems`.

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
| `hmon.monotone` | source | Assumption 1 (`onH.monotone`), lines 537–547. |
| `hpow.C`, `hpow.hC` | source | Positive constant $C > 0$ in Assumption 2 (`onH.powergrowth`), line 609. |
| `hpow.α`, `hpow.hα`, `hpow.β`, `hpow.hβ` | source | Fixed exponents $\alpha > 1$, $\beta > 1$ in `eq:alpha.beta`, line 604. |
| `hpow.V`, `hpow.V_memLp` | source | Potential $V \in L^{\beta'}(Q; \mathbb{R}^+_0)$ in Assumption 2, line 609. |
| `hpow.V_ge_one`, `hpow.V_integral_le` | source | Normalization $V \ge 1$ a.e. and $\int_Q V^{\beta'} \le C$ in `eq:assH.potential`, lines 617–621. |
| `hpow.H_zero_momentum_upper` | source | Bound `eq:assH.upper.simple` on $H(t,x,0,m)$, line 612. |
| `hpow.DpH_upper` | source | Bound `eq:assH.DpH.upper.simple` on $D_p H$, line 613 (sup norm equivalent to Euclidean norm, absorbed into $C$). |
| `hpow.H_lower` | source | Bound `eq:assH.lower.simple` on $H(t,x,p,m)$, line 614. |
| `hhigh.R`, `hhigh.R_monotone`, `hhigh.R_ge_one`, `hhigh.bound` | source | Assumption 5 (`onH.highest-order-p.has-no-txm`), lines 659–666. |
| `(m u : STField d)`, `(Du : STGradient d)`, `(ν : SignedMeasure (SpaceTime d))`, `(u0 uEnd : Field d)` | source | Candidate pair $(m, u)$ with its BV spatial gradient, time-derivative measure, and initial/terminal traces (Definition 1.3 and Section 2.1). |
| `hvi.density_integrable`, `hvi.density_nonneg` | source | $m \in L^1(Q; \mathbb{R}^+_0)$ in Definition 1.3, line 327. |
| `hvi.value_bv` (`function_integrable`, `gradient_integrable`, `weak_gradient`, `timeDeriv_carried`, `initialTrace_integrable`, `terminalTrace_integrable`, `green`) | source | $u \in BV(Q)$ with $Du \in L^1(Q; \mathbb{R}^d)$ and traces via Green's identity in Definition 1.3 and Section 2.1. |
| `hvi.variational` | source | Variational inequality `weak-sol` with the extended-integral convention of Remark 1.4, lines 328–344. |
| `hreg.density_memLp`, `hreg.gradient_memLp`, `hreg.timeDeriv_singular_nonneg`, `hreg.timeDeriv_negPart_memLp`, `hreg.shifted_energy_bounded` | source | Four integrability bounds `integrability.further.m`, `.du`, `.ut`, `.mdu`, lines 354–359 and 374. |
| `hH.timeDeriv_singular_nonneg`, `hH.posPart_memLp` | source | Fifth integrability bound `integrability.further.H`, lines 362–364 and 374. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No new existential witnesses or constants are introduced; the conclusion asserts `IsMFGSolution` for the same tuple `(m, u, Du, ν, u0, uEnd)`, matching the source (since BV derivative data are unique up to null sets).
- **No vacuity:** All fields of `IsMFGSolution` (integrability of flux and energy, `u_t^s ≥ 0`, HJ inequality and equality on `{m > 0}`, transport equation against `C^1` tests vanishing at `T`, terminal trace inequality, and energy inequality) faithfully encode Definition 1.1.
- **Note vs. Lean:** The note's Statement and Fidelity section match `weak_is_strong` faithfully and document the 30 November 2026 change to Carathéodory Lebesgue measurability (`aemeasurable_H`), resolving `GU-BOREL-H`.

## Coherence warnings

None reported by `mfg.py coherence` for `GU-Theorem-Weak-Is-Strong`.
