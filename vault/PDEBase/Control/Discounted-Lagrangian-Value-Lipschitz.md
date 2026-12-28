---
type: "theorem"
title: "The discounted Lagrangian value function is bounded and globally Lipschitz"
summary: "For lambda > 0 and a Hamiltonian H bounded and uniformly continuous on R^n x B(0, R), convex and uniformly superlinear in p, the discounted Lagrangian value function of its Legendre transform is bounded on R^n and globally Lipschitz."
tags: ["pde", "control", "hamilton-jacobi", "regularity", "project-lemma"]
aliases: []
lean: ["PDEBase.Control.exists_abs_le_discountedLagrangianValue", "PDEBase.Control.exists_lipschitzWith_discountedLagrangianValue"]
challenge: "Challenges.PDEBase.Control.DiscountedLagrangianValue"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $\lambda > 0$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. Let $L$ be the [[Lagrangian-Of-Hamiltonian|Legendre transform]] of $H$ and $u$ the discounted value function of $L$ ([[Discounted-Lagrangian-Value]]). Assume

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $p \mapsto H(x, p)$ is convex for every $x$;
3. for every $K \in \mathbb{R}$ there is $R$ with $K \Vert p \Vert \le H(x, p)$ for all $x$ and all $\Vert p \Vert \ge R$.

Then there is $C$ with $|u(x)| \le C$ for all $x \in \mathbb{R}^n$. If in addition

4. $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$,

then there is $K \ge 0$ such that $u$ is $K$-Lipschitz on $\mathbb{R}^n$.

## Why it matters

Uniform continuity of $u$ is the regularity that the book's notion of viscosity solution requires, and which [[Discounted-Lagrangian-Value-Viscosity-Solution]] leaves aside. It also puts $u$ in the class where the comparison principle for the static equation applies ([[Static-Viscosity-Comparison]]), which makes it the unique bounded uniformly continuous solution.

## Proof idea

The Legendre transform $L$ is bounded below ([[Lagrangian-Inherited-Properties]]) and $L(z, 0) = -\inf_p H(z, p)$ is bounded above, since $H(z, p) \ge 0$ for $\Vert p \Vert$ large, by superlinearity, and $H$ is bounded on the ball of that radius; this gives the bound on $u$ by [[Discounted-Lagrangian-Value-Bounds]]. For the Lipschitz bound, take $x \ne y$ and the segment velocity of unit speed from $x$ to $y$ in time $\Vert x - y \Vert$: the upper half of the dynamic programming principle ([[Discounted-Lagrangian-Value-DPP]]) gives $u(x) \le u(y) + C \Vert x - y \Vert$ with $C$ from the bound of $L$ on $\mathbb{R}^n \times B(0, 2)$ ([[Lagrangian-Inherited-Properties]]) and the bound of $u$; exchanging $x$ and $y$ gives the claim.

## Fidelity

1. Project analogue of Tran (2021), Theorem 2.9, `chapter2-HJ.tex`, lines 322–342 (regularity of the value function from the dynamic programming principle), for the control problem of Remark 2.19 (lines 670–685). The book does not state it for the Lagrangian problem; it is the regularity that the proof of Theorem 2.18 "follows the same lines" (line 667) as Theorem 2.11 needs. This is a project lemma (tag `project-lemma`).
2. Differences from the book: the hypotheses are those of Theorem 2.18 without $H \in C^2$, which this result does not use. The conclusions are an absolute bound and global Lipschitz continuity with existential constants. Theorem 2.9 is not this result: it bounds $u$ by $C/\lambda$ for every $\lambda > 0$, but its Hölder regularity depends on $\lambda$ and on $\lambda_0 = \Vert D_x b \Vert_{L^\infty}$. The value is Lipschitz if $\lambda > \lambda_0$, in $C^{0,\alpha}$ for every $\alpha < 1$ if $\lambda = \lambda_0$, and in $C^{0,\lambda/\lambda_0}$ if $0 < \lambda < \lambda_0$, and it need not be Lipschitz for compact controls in the last two cases (for a single control, $b(x) = \tanh x$, $f(x) = \min(|x|, 1)$ and $\lambda = 1/2$, one has $\lambda_0 = 1$, $u(0) = 0$ and $u(x) \ge (\sinh x / \sinh 1)^{1/2} / \lambda$ for $0 < x < 1$). In the Lagrangian dictionary of Remark 2.19, $b(x, v) = v$ does not depend on $x$, so $\lambda_0 = 0$ and the regime would be the first for every $\lambda > 0$; but the control set $\mathbb{R}^n$ is not compact and the running cost is unbounded, so Theorem 2.9 doesn't apply, and the Lipschitz bound here is proved from the superlinear growth of $H$ instead.
3. Vacuity check: satisfiable, for example $H(x, p) = \Vert p \Vert^2 / 2$, where $L(x, v) = \Vert v \Vert^2 / 2$ and $u = 0$. Junk values: $L$ is finite under the hypotheses, since $H$ is convex and superlinear (the supremum defining $L$ is attained), so Lean's value $0$ for an infinite supremum doesn't occur; $u$ is a genuine infimum by [[Discounted-Lagrangian-Value-Bounds]].
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.9.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedLagrangianValue`

**Lean:** `PDEBase.Control.exists_abs_le_discountedLagrangianValue`, in `PDEBase.Control.DiscountedLagrangianValue`

```lean
PDEBase.Control.exists_abs_le_discountedLagrangianValue {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
  ∃ C,
    ∀ (x : EuclideanSpace ℝ (Fin n)),
      |PDEBase.Control.discountedLagrangianValue (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H)
            lam x| ≤
        C
```

**Proof record:** [[Discounted-Lagrangian-Value-Lipschitz.proof]]

## Lean dependencies

- [[Discounted-Lagrangian-Value]]
- [[Lagrangian-Of-Hamiltonian]]
<!-- generated:end -->
