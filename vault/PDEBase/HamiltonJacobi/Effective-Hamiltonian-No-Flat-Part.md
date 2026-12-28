---
type: "theorem"
title: "No flat part along an unbounded curve of zeros of the potential (Theorem 4.26)"
summary: "For H(y, p) = |p|^2/2 - V(y) with V continuous, periodic and nonnegative, if V vanishes along a unit-speed C^1 curve xi on [0, infinity) with xi(tau_m)/tau_m converging to p_0 != 0, then Hbar(lambda p_0) > 0 for every lambda > 0 and the zero set of Hbar, its minimum level, has empty interior."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: ["Theorem 4.26 of Tran"]
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $V : \mathbb{R}^n \to \mathbb{R}$ be continuous and nonnegative, and suppose that $H(y, p) = \frac12\lVert p\rVert^2 - V(y)$ is a [[Periodic-Coercive-Hamiltonian]] (so $V$ is $\mathbb{Z}^n$-periodic). Let $\overline{H}$ be its [[Effective-Hamiltonian]]. Suppose that $\xi, \xi' : \mathbb{R} \to \mathbb{R}^n$ are such that on $[0, \infty)$

- $\xi$ has the one-sided derivative $\xi'(s)$ at every $s \ge 0$, within $[0, \infty)$, and $\xi'$ is continuous on $[0, \infty)$;
- $\lVert\xi'(s)\rVert = 1$ for every $s \ge 0$;
- $V(\xi(s)) = 0$ for every $s \ge 0$;

and that $\tau_m \to \infty$ and $p_0 \ne 0$ satisfy $\tau_m^{-1}\xi(\tau_m) \to p_0$ as $m \to \infty$. Then

1. $\overline{H}(\lambda p_0) > 0$ for every $\lambda > 0$;
2. the set $\{p : \overline{H}(p) = 0\}$ has empty interior.

## Why it matters

It gives a family of periodic potentials, those whose zero set is not trapped in a cell, for which $\overline{H}$ is strictly above its minimum along every ray through $p_0$, in contrast with the potentials whose zero set is trapped, for which $\overline{H}$ is flat at its minimum ([[Effective-Hamiltonian-Flat-Part]]). Since $\overline{H}$ has minimum value $0$ at $p = 0$ ([[Effective-Hamiltonian-Mechanical-Minimum]]), the second part says that $\overline{H}$ has no [[Flat-Part-At-Minimum]].

## Proof idea

Fix $\lambda > 0$, let $p = \lambda p_0$ and $\alpha = \lambda\lVert p_0\rVert^2$. The curve $\gamma(s) = \xi(\alpha s)$ runs at speed $\alpha$ inside $\{V = 0\}$, so its time average of $p \cdot \gamma' - \frac12\lVert\gamma'\rVert^2 - V(\gamma)$ over $[0, t]$ is $p \cdot (\gamma(t) - \gamma(0))/t - \frac12\alpha^2$. At $t = \tau_m/\alpha$ this tends to $\alpha^2 - \frac12\alpha^2 = \frac12\lambda^2\lVert p_0\rVert^4$. By the large-time average formula ([[Effective-Hamiltonian-Lagrangian-Average]]), $\overline{H}(p)$ is at least that, hence positive. For the second part, $\overline{H} \ge 0 = \overline{H}(0)$ and $\overline{H}$ is convex and even ([[Effective-Hamiltonian-Convex]]). If the zero set had an interior point $q$, then $-q$ would be one too, by evenness, and $0$, a convex combination of $q$ and $-q$, would be an interior point of the zero set; small multiples $\lambda p_0$ would then be zeros, contradicting part 1.

## Fidelity

1. Tran (2021), Theorem 4.26, label `thm: H bar has no flat part`, `chapter-periodic.tex`, statement lines 1370–1382, proof lines 1386–1406, with Definition 4.22 (lines 1238–1242) for "flat part" ([[Flat-Part-At-Minimum]]). The book credits Concordel.
2. Differences from the book:
   - **Conclusion.** The book concludes that "$\overline{H}$ does not have a flat part at its $0$ level-set". Its proof shows $\overline{H}(\lambda p_0) \ge \frac12\lambda^2\lVert p_0\rVert^4 > 0$ and stops; the step from this to the absence of a flat part (using that $\overline{H}$ is convex, even and nonnegative with $\overline{H}(0) = 0$, Theorems 4.14 and 4.18 and Lemma 4.21) is left to the reader. The Lean proves it, as the second conjunct, and states it as $\operatorname{interior}\{\overline{H} = 0\} = \emptyset$; with the minimum of $\overline{H}$ equal to $0$ ([[Effective-Hamiltonian-Mechanical-Minimum]]) this is the negation of Definition 4.22 for $\overline{H}$. The Lean does not use `HasFlatPartAtMin` in the statement, because the predicate was not yet on the main branch when the theorem was proved. The first conjunct is weaker than the book's displayed bound $\overline{H}(\lambda p_0) \ge \frac12\lambda^2\lVert p_0\rVert^4$: it says only that $\overline{H}(\lambda p_0) > 0$, which is all the conclusion needs.
   - **Hypothesis on $V$.** The book assumes $V \in C(\mathbb{T}^n)$ with $\min V = 0$. The Lean takes $V$ continuous on $\mathbb{R}^n$ with $V \ge 0$, periodic through the hypothesis [[Periodic-Coercive-Hamiltonian]] on $H$; the value $0$ is attained, since $V(\xi(0)) = 0$, so $\min V = 0$ is the same condition. Coercivity of $H$ holds automatically for $\frac12\lVert p\rVert^2 - V$ with $V$ bounded, and is part of the standing assumptions of Chapter 4.
   - **The curve is $C^1$ on $[0, \infty)$.** The book does not say what $C^1$ means at the endpoint $0$. The Lean uses one-sided derivatives $\xi'(s)$ within $[0, \infty)$ at each $s \ge 0$ and continuity of $\xi'$ on $[0, \infty)$, with $\xi'$ given as a second function so that $\xi$ need not be extended to the left of $0$. The statement does not depend on how $\xi$ is extended.
   - **The sequence.** The book writes $\{t_m\} \to \infty$ and $\xi(t_m)/t_m$; the Lean takes $\tau : \mathbb{N} \to \mathbb{R}$ with $\tau_m \to \infty$ and $\tau_m^{-1}\xi(\tau_m)$. The inverse is that of a real number, which is eventually positive, and the limit only sees the tail.
   - **Torus.** The statement lives on $\mathbb{R}^n$ with a $\mathbb{Z}^n$-periodic $V$, as in [[Effective-Hamiltonian-Lagrangian-Average]]. The curve $\xi$ is in $\mathbb{R}^n$ in the book as well.
3. Vacuity check: satisfiable. For $n = 2$ and $V(y) = \operatorname{dist}(y_2, \mathbb{Z})^2$ the zero set contains the line $\xi(s) = (s, 0)$, which has unit speed, $\xi(\tau)/\tau = e_1$ for all $\tau > 0$, and $V(\xi(s)) = 0$; $V$ is continuous, periodic and nonnegative, and $H$ is periodic and coercive. The hypothesis $\tau_m^{-1}\xi(\tau_m) \to p_0$ with $p_0 \ne 0$ is not implied by the others, since it fails for a curve that stays in a bounded set.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.26. Its proof's first display is correct as printed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart`

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianNoFlatPart`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part {n : ℕ}
  {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => 1 / 2 * ‖p‖ ^ 2 - V y)
  (hVnn : ∀ (y : EuclideanSpace ℝ (Fin n)), 0 ≤ V y) {ξ ξ' : ℝ → EuclideanSpace ℝ (Fin n)}
  (hξ : ∀ s ∈ Set.Ici 0, HasDerivWithinAt ξ (ξ' s) (Set.Ici 0) s)
  (hξ'_cont : ContinuousOn ξ' (Set.Ici 0)) (hξ'_norm : ∀ s ∈ Set.Ici 0, ‖ξ' s‖ = 1)
  (hξ_zero : ∀ s ∈ Set.Ici 0, V (ξ s) = 0) {τ : ℕ → ℝ}
  (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
  (hlim : Filter.Tendsto (fun m => (τ m)⁻¹ • ξ (τ m)) Filter.atTop (nhds p₀)) :
  (∀ (lam : ℝ), 0 < lam → 0 < PDEBase.HamiltonJacobi.effectiveHamiltonian hH (lam • p₀)) ∧
    interior {p | PDEBase.HamiltonJacobi.effectiveHamiltonian hH p = 0} = ∅
```

**Proof record:** [[Effective-Hamiltonian-No-Flat-Part.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
