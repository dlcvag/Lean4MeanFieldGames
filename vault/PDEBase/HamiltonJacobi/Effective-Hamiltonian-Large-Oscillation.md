---
type: "theorem"
title: "Effective Hamiltonian of a nonconvex one-well Hamiltonian when the potential oscillates enough"
summary: "For H(p) - V(y) with H of one-well type and osc V >= max of H over the closure of U, Hbar = max(Hbar_1, -min V), and Hbar is quasiconvex."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation", "PDEBase.HamiltonJacobi.quasiconvexOn_effectiveHamiltonian_of_large_oscillation"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell"
task: "TRAN-THM-4-33"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H, H_1, H_2 : \mathbb{R}^n \to \mathbb{R}$ and let $U \subset \mathbb{R}^n$ be open and bounded, with

1. $H \ge 0$, $H$ vanishes somewhere, $\{H = 0\} = \partial U$, $H$ is even, and $H = \max\{H_1, H_2\}$;
2. $H_1$ continuous, level-set quasiconvex and even, $H_1 = H$ outside $U$ and $H_1 < 0$ in $U$;
3. $H_2$ continuous and even, $H_2 = H$ in $U$, $H_2 < 0$ outside the closure $\overline{U}$, and $H_2(p) \to -\infty$ as $\lvert p \rvert \to \infty$.

Let $V : \mathbb{R}^n \to \mathbb{R}$ be continuous and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]], with a minimum point $y_0$ and a maximum point $y_1$, and assume $H(p) \le V(y_1) - V(y_0)$ for every $p \in \overline{U}$, that is, $\operatorname{osc} V \ge \max_{\overline{U}} H$. Assume that $H(p) - V(y)$ and $H_1(p) - V(y)$ are [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonians]], and let $\overline{H}$ and $\overline{H}_1$ be their [[Effective-Hamiltonian|effective Hamiltonians]]. Then

1. $\overline{H}(p) = \max\{\overline{H}_1(p), -V(y_0)\}$ for every $p$;
2. $\overline{H}$ is level-set quasiconvex on $\mathbb{R}^n$.

## Why it matters

No structure of $H$ inside $U$ is needed beyond $H > 0$ there: a large potential irons out the ripples of $H$ in $U$, and $\overline{H}$ is better behaved (quasiconvex) than $H$. This is one of the first cases where homogenization improves the shape of the Hamiltonian.

## Proof idea

The book's proof (lines 1774–1813). Reduce to $\min V = 0$ by shifting. Replace $H_2$ in $U$ by an even, quasiconcave, continuous $H_2^+ \ge H$ with the same zero set, maximum $\max_{\overline{U}} H$ and the same behaviour outside $U$, and apply Theorem 4.28 to $H^+ = \max\{H, H_2^+\}$: $\overline{H^+} = \max\{\overline{H}_1, \overline{H}_2^+, 0\}$. The large oscillation gives $\overline{H}_2^+ \le \max H_2^+ - \max V \le 0$, and $\max\{\overline{H}_1, 0\} \le \overline{H} \le \overline{H^+}$. Quasiconvexity: $\overline{H}_1$ is quasiconvex (Corollary 4.19), and so is its maximum with a constant.

## Fidelity

1. Tran (2021), Corollary 4.33 (`cor:rep3`), `chapter-periodic.tex`, statement lines 1750–1762, proof lines 1774–1813, with the conditions `eq: H bar nonconvex simplest case 1` and `2`, lines 1453–1473. The results are from Qian, Tran and Yu, which the book cites; that source is not in the bibliography.
2. Misprint: the book asks $H_2 < 0$ in $\mathbb{R}^n \setminus U$. On $\partial U$ continuity forces $H_2 = H = 0$, so as printed the hypotheses are contradictory. The statement uses $H_2 < 0$ outside $\overline{U}$, row 35 of `paper_registry/misprints/Tran2021.md`, finding `TRAN-THM-4-28-CLOSURE`.
3. Differences from the book: the book's $U$ is a bounded domain; connectedness is not used and is left out, so the statement is more general. "$\min V$" and "$\max V$" are $V(y_0)$ and $V(y_1)$ at a minimum and a maximum point. The book's equality $\max_{\overline{U}} H = \max H_2$ is a consequence of the hypotheses, not a hypothesis. Continuity and coercivity of $H$ and $H_1$ are carried by the two periodic coercive hypotheses, which is what the book's "continuous, coercive" means for the separable Hamiltonians. The quasiconcavity of $H_2$ is not assumed, as in the book.
4. The quasiconvexity of item 2 rests on the quasiconvexity of $\overline{H}_1$, which the book leaves as an exercise (lines 1160–1164).
5. Vacuity check: for $n \ge 1$ the hypotheses can be met, for instance by $H(p) = (\lvert p \rvert^2 - 1)^2$ with $U$ the unit ball, $H_1 = H$ outside $U$ and $\lvert p \rvert^2 - 1$ inside, $H_2 = H$ inside $U$ and $1 - \lvert p \rvert^2$ outside, and $V$ with oscillation at least $1$. For $n = 0$ they are contradictory ($\partial U$ is empty while $H$ has a zero), which is harmless. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation {n : ℕ}
  {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  (hH_nn : ∀ (p : EuclideanSpace ℝ (Fin n)), 0 ≤ H p) (hH_min : ∃ p, H p = 0) (hU_open : IsOpen U)
  (hU_bdd : Bornology.IsBounded U) (hH_zero : {p | H p = 0} = frontier U)
  (hH_even : ∀ (p : EuclideanSpace ℝ (Fin n)), H (-p) = H p)
  (hH_max : ∀ (p : EuclideanSpace ℝ (Fin n)), H p = max (H₁ p) (H₂ p)) (hH₁_cont : Continuous H₁)
  (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
  (hH₁_even : ∀ (p : EuclideanSpace ℝ (Fin n)), H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
  (hH₁_in : ∀ p ∈ U, H₁ p < 0) (hH₂_cont : Continuous H₂)
  (hH₂_even : ∀ (p : EuclideanSpace ℝ (Fin n)), H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
  (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
  (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
  (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
  (hy₀ : ∀ (y : EuclideanSpace ℝ (Fin n)), V y₀ ≤ V y)
  (hy₁ : ∀ (y : EuclideanSpace ℝ (Fin n)), V y ≤ V y₁) (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
  (hHV : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => H p - V y)
  (hH₁V : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => H₁ p - V y)
  (p : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.effectiveHamiltonian hHV p =
    max (PDEBase.HamiltonJacobi.effectiveHamiltonian hH₁V p) (-V y₀)
```

**Proof record:** [[Effective-Hamiltonian-Large-Oscillation.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
