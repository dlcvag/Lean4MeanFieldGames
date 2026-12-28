---
type: "theorem"
title: "The subsolution set of the discounted problem is convex"
summary: "For h > 0 and lambda > 0, the set F_lambda of pairs (phi, u), with u a continuous periodic viscosity subsolution of lambda u + H_phi(y, Du) = 0, is convex."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.convex_evalSet"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EvaluationCones"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $h > 0$ and $\lambda > 0$. Then the set $\mathcal{F}_\lambda$ of [[Evaluation-Cones]] is convex in the real vector space of pairs of functions $(\varphi, u)$: if $(\varphi_1, u_1), (\varphi_2, u_2) \in \mathcal{F}_\lambda$ and $a, b \ge 0$ with $a + b = 1$, then $(a\varphi_1 + b\varphi_2, \, a u_1 + b u_2) \in \mathcal{F}_\lambda$. The Hamiltonians are those of [[Periodic-Cost-Hamiltonian]].

## Why it matters

Convexity of $\mathcal{F}_\lambda$ gives convexity of the evaluation cone $\mathcal{G}_{z, \lambda}$ ([[Evaluation-Cone-Convex-Cone]]), which is what Sion's minimax theorem needs in the proof of the representation formula $\lambda v^\lambda(z) = \min \int L \, d\mu$ over probability measures in the dual cone (Theorem 6.3 of the book). It is a nonlinear fact: the subsolution condition is not linear in $(\varphi, u)$, and convexity comes from the convexity of $(\varphi, p) \mapsto H_\varphi(y, p)$.

## Proof idea

As in the book. Each $H_{\varphi_i}$ is convex and uniformly coercive, so each continuous periodic subsolution $u_i$ is Lipschitz (`staticViscositySubsolution_lipschitz_of_coercive_periodic`). For convex $H$, a Lipschitz function is a viscosity subsolution if and only if it is an almost-everywhere subsolution (Tran's Theorem 2.32, `isStaticViscositySubsolution_iff_ae_of_convex`). At almost every $y$ both $u_i$ are differentiable and satisfy the inequality, and joint convexity of $(\varphi, p) \mapsto H_\varphi(y, p)$, which holds because $H_\varphi$ is a supremum of functions affine in $(\varphi, p)$, gives
$$
\lambda(a u_1 + b u_2) + H_{a\varphi_1 + b\varphi_2}(y, a Du_1 + b Du_2) \le a\bigl(\lambda u_1 + H_{\varphi_1}(y, Du_1)\bigr) + b\bigl(\lambda u_2 + H_{\varphi_2}(y, Du_2)\bigr) \le 0.
$$
The convex combination is Lipschitz, so it is a viscosity subsolution by the same equivalence. Continuity and periodicity of the combination, and membership of $a\varphi_1 + b\varphi_2$ in the space of periodic costs, are linear.

## Fidelity

Tran (2021), Lemma 6.1 (`lem: F lam convex`), `chapter-convextorus.tex`, lines 116–118, proof lines 161–180. Differences:

- The setting is that of [[Evaluation-Cones]]: periodic lifts to $\mathbb{R}^n$ in place of functions on the torus, and costs that are free for $\lvert v \rvert > h$. The book proves convexity with weights $\tfrac12, \tfrac12$ and says that $\mathcal{F}_\lambda$ is convex; the Lean proves it for all weights $a, b \ge 0$ with $a + b = 1$ (Mathlib's `Convex`).
- The hypothesis $\lambda > 0$ is the book's. The Lean proof does not use it: the general lemma behind it holds for every real $\lambda$, and the case $\lambda = 0$ is [[Cell-Evaluation-Cone-Convex]].
- The book's standing assumption that $H$ has the form $H_L$ with $L$ continuous plays no role in this lemma, and is not assumed.

Vacuity check: the hypotheses are satisfiable ($h = \lambda = 1$), and $\mathcal{F}_\lambda$ is nonempty and not the whole space ([[Evaluation-Cones]]), so the statement is not trivial. Its only possible junk value is that of $H_\varphi$, which membership in $\mathcal{F}_\lambda$ and $h > 0$ exclude ([[Periodic-Cost-Hamiltonian]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones`

**Lean:** `PDEBase.HamiltonJacobi.convex_evalSet`, in `PDEBase.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.convex_evalSet {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam) :
  Convex ℝ (PDEBase.HamiltonJacobi.evalSet h lam)
```

**Proof record:** [[Evaluation-Set-Convex.proof]]

## Lean dependencies

- [[Evaluation-Cones]]
<!-- generated:end -->
