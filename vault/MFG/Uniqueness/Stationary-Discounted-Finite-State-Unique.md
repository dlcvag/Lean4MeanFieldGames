---
type: "theorem"
title: "Lasry–Lions uniqueness for stationary discounted finite-state MFGs"
summary: "For positive discount rate, Markov transition rate matrices, convex Hamiltonians, and strictly Lasry–Lions monotone coupling, both distribution and value vector are unique."
tags: ["mfg", "finite-state", "uniqueness", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_discounted_unique_of_lasryLions"]
challenge: "Challenges.MFG.Uniqueness.FiniteState"
sources: ["gomesContinuousTimeFinite2013", "ferreiraSolvingMeanFieldGames2025"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $\beta \in \mathbb{R}$ with $0 < \beta$, let $H : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, and let $m_0, u_1, m_1, u_2, m_2 : \iota \to \mathbb{R}$. Suppose that:
- $(u_1, m_1)$ and $(u_2, m_2)$ are [[Stationary-Discounted-Finite-State-MFG-Solution|stationary discounted finite-state MFG solutions]] for $(\beta, H, Q, F, m_0)$;
- for every $p : \iota \to \mathbb{R}$, the matrix $(j, i) \mapsto Q_{ji}(p)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]];
- for every $j \in \iota$ and all $p_1, p_2 : \iota \to \mathbb{R}$,
$$
0 \le H_j(p_2) - H_j(p_1) + \sum_{i \in \iota} Q_{ji}(p_1)(p_{2,i} - p_{1,i});
$$
- $F$ is [[Finite-State-Strictly-Lasry-Lions-Monotone-On|strictly Lasry–Lions monotone]] on the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$.

Then $m_1 = m_2$ and $u_1 = u_2$.

## Why it matters

Unlike the ergodic case, a positive discount factor $\beta > 0$ gives full uniqueness of both the distribution $m$ and the value function $u$ at every state, including unpopulated states where $m_i = 0$.

## Proof idea

First, cross-test the two discounted systems: multiplying the difference of the Kolmogorov equations by $u_1 - u_2$ and applying the weak generator identity shows that $\sum_i (F_i(m_1) - F_i(m_2))(m_{1,i} - m_{2,i})$ equals minus the sum of the two nonnegative weighted Hamiltonian Bregman divergences, so strict Lasry–Lions monotonicity forces $m_1 = m_2$. With $m_1 = m_2$, both $u_1$ and $u_2$ solve $\beta u_i + H_i(\Delta_i u) = F_i(m_1)$. At a state $i_0$ maximizing $u_1 - u_2$, off-diagonal nonnegativity of $Q_{i_0}(\Delta_{i_0} u_2)$ and convexity of $H_{i_0}$ imply $H_{i_0}(\Delta_{i_0} u_1) - H_{i_0}(\Delta_{i_0} u_2) \ge 0$, whence $\beta (u_{1,i_0} - u_{2,i_0}) \le 0$ and thus $u_1 \le u_2$; symmetry gives $u_1 = u_2$.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint has no discounted problem: its stationary solutions (Definition 3, Section 2.12, printed p. 15) are of ergodic type, and its uniqueness results are Theorem 2 (Section 2.10, printed p. 12) and Theorem 3(b) (Section 2.13, printed p. 15), under monotonicity and contractivity assumptions that are not this note's hypotheses. Ferreira, Gomes and Üçer (2025) treat existence only: their text says that uniqueness requires a separate analysis and is not pursued there, so it is not a source for this statement. The note is a project lemma: a discounted-case adaptation of the Lasry–Lions argument, checked on its own. The two cited papers are context for the setting only. As documented in Finding F1 of `docs/proposals/FINITE-STATE-MFG.md`, off-diagonal nonnegativity of $Q$ (via `IsMarkovRateMatrix`) is genuinely required for $u_1 = u_2$ at unpopulated states: without it, there is a 2-state counterexample with $m_0 = (1, 0)$ where $u_1 \neq u_2$ at state $1$.

Vacuity check: satisfiable on any nonempty finite type $\iota$ (e.g., $\beta = 1$, $H = 0$, $Q = 0$, $F = \mathrm{id}$, $m_1 = m_2 = m_0 \in \Delta(\iota)$, $u_1 = u_2 = m_0$). Note `∀ p, IsMarkovRateMatrix (fun j i => Q j p i)` is equivalent to `(∀ j i p, j ≠ i → 0 ≤ Q j p i) ∧ (∀ j p, ∑ i, Q j p i = 0)`. No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.IsStationaryDiscountedMFGSolution`, `MFG.FiniteState.IsMarkovRateMatrix`, `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`, and `MFG.FiniteState.ProbSimplex` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.FiniteState`

**Lean:** `MFG.Uniqueness.stationary_discounted_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

```lean
MFG.Uniqueness.stationary_discounted_unique_of_lasryLions.{u_1} {ι : Type u_1} [Fintype ι] {β : ℝ}
  (hβ : 0 < β) {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
  {m₀ u₁ m₁ u₂ m₂ : ι → ℝ}
  (hSol₁ : MFG.FiniteState.IsStationaryDiscountedMFGSolution β H Q F m₀ u₁ m₁)
  (hSol₂ : MFG.FiniteState.IsStationaryDiscountedMFGSolution β H Q F m₀ u₂ m₂)
  (hMarkov : ∀ (p : ι → ℝ), MFG.FiniteState.IsMarkovRateMatrix fun j i => Q j p i)
  (hConvex : ∀ (j : ι) (p₁ p₂ : ι → ℝ), 0 ≤ H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i))
  (hMono : MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) F) :
  m₁ = m₂ ∧ u₁ = u₂
```

**Proof record:** [[Stationary-Discounted-Finite-State-Unique.proof]]

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
- [[Markov-Transition-Rate-Matrix]]
- [[Stationary-Discounted-Finite-State-MFG-Solution]]
<!-- generated:end -->
