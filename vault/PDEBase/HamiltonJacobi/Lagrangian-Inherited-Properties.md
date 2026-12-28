---
type: "theorem"
title: "Properties of the Lagrangian inherited from the Hamiltonian"
summary: "If H is bounded and uniformly continuous on R^n x B(0, R) for each R, convex and uniformly superlinear in p, then so is its Legendre transform L in v, and the subgradients of L(x, .) at 0 are bounded uniformly in x."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_bounded_on_ball", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_uniformContinuousOn_ball", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_uniform_superlinear", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_tendsto_iInf_div_norm", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_subdifferential_zero_bounded", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_subgradient_zero_bounded"]
challenge: "Challenges.PDEBase.HamiltonJacobi.LagrangianOfHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $L$ be its [[Lagrangian-Of-Hamiltonian|Legendre transform]] in the second variable. Assume:

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $p \mapsto H(x, p)$ is convex on $\mathbb{R}^n$ for every $x$;
3. $H$ is uniformly superlinear in $p$: for every $K \in \mathbb{R}$ there is $R$ with $K \Vert p \Vert \le H(x, p)$ for all $x$ and all $\Vert p \Vert \ge R$.

Then:

- (bounded) for every $R > 0$ there is $M$ with $|L(x, v)| \le M$ for all $x$ and all $\Vert v \Vert < R$;
- (uniformly continuous) if moreover $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$, then $L$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$, where $B(0, R)$ is the open ball;
- (uniformly superlinear) for every $K \in \mathbb{R}$ there is $R$ with $K \Vert v \Vert \le L(x, v)$ for all $x$ and all $\Vert v \Vert \ge R$; equivalently, $\inf_x L(x, v) / \Vert v \Vert \to +\infty$ as $\Vert v \Vert \to \infty$;
- (subgradients at $0$) there is $C > 0$ such that for every $x$, every $\xi \in \mathbb{R}^n$ with $L(x, 0) + \xi \cdot v \le L(x, v)$ for all $v$ satisfies $\Vert \xi \Vert \le C$; and the same bound holds for every continuous linear functional in the [[Subdifferential]] of $L(x, \cdot)$ at $0$, with its operator norm.

Convexity of $v \mapsto L(x, v)$ is [[Legendre-Transform-Duality]].

## Why it matters

These are the properties of $L$ that the optimal-control formula for the Cauchy problem uses: boundedness below and on balls makes the value function finite and the dynamic programming principle applicable ([[Cauchy-Value-DPP]]), and uniform superlinearity controls the speed of nearly optimal paths in [[Cauchy-Value-Viscosity-Solution]].

## Proof idea

By uniform superlinearity the supremum defining $L(x, v)$ for $\Vert v \Vert < R$ is attained at some $p$ in a ball $B(0, R')$ with $R'$ independent of $x$, which gives boundedness and, with the uniform continuity of $H$ on $\mathbb{R}^n \times B(0, R')$, uniform continuity of $L$. Uniform superlinearity of $L$ comes from testing with $p = K v / \Vert v \Vert$ and the bound on $H$ on $B(0, K)$. For a subgradient $\xi$ at $0$, taking $\Vert v \Vert = 1$ in the subgradient inequality gives $\Vert \xi \Vert \le 2 \sup \{ |L(x, v)| \,:\, \Vert v \Vert \le 1 \}$.

## Fidelity

1. Tran (2021), Lemma 2.20, label `Properties of L`, `chapter2-HJ.tex`, lines 711–725; proof lines 728–740. The standing assumption `optimal control L` at lines 653–660.
2. Differences from the book:
   - The book assumes `optimal control L`: $H \in C^2$, $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for each $R$, convexity in $p$ and uniform superlinearity in the form $\inf_x H(x, p)/\Vert p \Vert \to \infty$. The Lean drops $C^2$, and splits $\mathrm{BUC}$ into boundedness (needed throughout) and uniform continuity (needed only for the uniform continuity of $L$). Its uniform superlinearity is the quantified form of the book's limit, equivalent to it given boundedness on balls.
   - The book's conclusion $L \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ is the first two items; convexity, also listed, is in [[Legendre-Transform-Duality]].
   - The book's $D^-_v L(x, 0)$ is the Fréchet subdifferential of the convex function $L(x, \cdot)$ at $0$, which for a convex function is the set of $\xi$ with $L(x, v) \ge L(x, 0) + \xi \cdot v$ for all $v$; the book's proof uses this inequality. The Lean bounds exactly these $\xi$, and also the elements of the convex subdifferential of $L(x, \cdot)$ viewed as an extended-real function on $\mathbb{R}^n$ with values in the dual space.
   This is the full statement of Lemma 2.20, under weaker hypotheses.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert^2$. Junk values: by [[Legendre-Transform-Duality]], under these hypotheses $L(x, v)$ is the genuine finite supremum for every $(x, v)$; the infimum over $x$ in the limit form is of a family bounded below for $\Vert v \Vert$ large, by the quantified form.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 2.20.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_bounded_on_ball`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

```lean
PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_bounded_on_ball {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) {R : ℝ}
  (hR : 0 < R) :
  ∃ M,
    ∀ (x v : EuclideanSpace ℝ (Fin n)),
      ‖v‖ < R → |PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H x v| ≤ M
```

**Proof record:** [[Lagrangian-Inherited-Properties.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Subdifferential]]
<!-- generated:end -->
