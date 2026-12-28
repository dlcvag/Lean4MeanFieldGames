---
type: "theorem"
title: "Bounded viscosity solutions of a coercive static equation are Lipschitz"
summary: "For a coercive static Hamiltonian, every bounded continuous viscosity solution of u + H(x, Du) = 0 is globally Lipschitz, with any constant that bounds the momenta in the sublevel set where H is at most the supremum of |H(y, 0)|."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_lipschitzWith_of_coercive", "PDEBase.HamiltonJacobi.staticViscosity_lipschitz_of_coercive"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]], and put $C_0 = \sup_{y} |H(y, 0)|$ (a finite number). Let $u : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, and a [[Static-Viscosity-Solution]] of $u + H(x, Du) = 0$ on $\mathbb{R}^n$.

1. If $C_1 \ge 0$ is a number such that for all $x, p \in \mathbb{R}^n$, $H(x, p) \le C_0$ implies $\|p\| \le C_1$, then $u$ is Lipschitz with constant $C_1$: $|u(x) - u(y)| \le C_1 \|x - y\|$ for all $x, y$.
2. There exists $C_1 \ge 0$ such that the implication of (1) holds and $u$ is Lipschitz with constant $C_1$.

## Why it matters

It shows that coercivity upgrades a merely bounded continuous solution to a Lipschitz one, with a constant that depends only on $H$ and not on $u$. This is how the Perron construction for the static problem obtains a Lipschitz solution, and the sup bound from [[Static-Viscosity-Sup-Bound]] is the first step.

## Proof idea

By [[Static-Viscosity-Sup-Bound]], $u \ge -C_0$, so at any point $x$ and any $p$ in the Fréchet superdifferential of $u$ at $x$ the subsolution inequality $u(x) + H(x, p) \le 0$ gives $H(x, p) \le C_0$, hence $\|p\| \le C_1$. Thus every supergradient of $u$ has norm at most $C_1$, and the Lipschitz bound with constant $C_1$ follows from the library's version of Tran's Lemma 1.33 (a continuous function all of whose supergradients are bounded by $C_1$ is $C_1$-Lipschitz). Part (2) follows by choosing $C_1$ from the coercivity: the set of $p$ where $\inf_x H(x, p) < C_0 + 1$ is bounded, so $H(x, p) \le C_0$ forces $p$ into a bounded set.

## Fidelity

1. Tran (2021), Lemma 1.32 (bounded solutions of the coercive static equation are Lipschitz), label `lemma upper gradient bound implies Lipschitz - u bounded`, `chapter1-HJ.tex`, lines 1602–1606, proof lines 1608–1629.
2. Differences from the book:
   - The book assumes $u \in \mathrm{BUC}(\mathbb{R}^n)$; the Lean assumes $u$ bounded and continuous, which is more general.
   - The book fixes $C_1 > 0$ by the implication "if $H(x, p) \le C_0 + 1$ for some $(x, p)$ then $|p| \le C_1$", with $C_0 + 1$. The Lean states the implication with threshold $C_0$ instead of $C_0 + 1$, a weaker requirement on $C_1$ (a smaller sublevel set), so the Lean constant in (1) may be smaller than the book's; any book constant satisfies the Lean's hypothesis. The conclusion of (1), Lipschitz with constant $C_1$, is the book's conclusion (the book says its proof gives constant at most $C_1$) with the Lean's $C_1$.
   - The book defines $C_1$ from $H$ alone before the lemma and then uses it for $u$. The Lean (2) asserts the existence of a suitable $C_1$ with the implication and the Lipschitz bound, with $H$ and $u$ both fixed; the formal statement does not itself say that $C_1$ is independent of $u$, although it is by (1), since any $C_1$ satisfying the implication works for every such $u$.
   - The book's constant is positive; the Lean's is a nonnegative real.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|^2$, $u = 0$, $C_0 = 0$, $C_1 = 0$ (since $H(x, p) \le 0$ forces $p = 0$). In the statement, $\sup_y |H(y, 0)|$ is a supremum of a nonempty set of reals bounded above by the boundedness of $H$ on $\mathbb{R}^n \times B(0, 1)$, so it is not Lean's junk value. The hypotheses on $C_1$ in (1) are not vacuous for the same reason: coercivity guarantees that such a $C_1$ exists, which is exactly (2). No derivative, integral or division with a junk value occurs; the differentials are inequality-defined sets.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.32.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_lipschitzWith_of_coercive`, in `PDEBase.HamiltonJacobi.StaticLipschitz`

```lean
PDEBase.HamiltonJacobi.staticViscosity_lipschitzWith_of_coercive {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H) {C₁ : NNReal}
  (hC₁ : ∀ (x p : EuclideanSpace ℝ (Fin n)), H x p ≤ ⨆ y, |H y 0| → ‖p‖ ≤ ↑C₁)
  {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_cont : Continuous u)
  (hu_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
  LipschitzWith C₁ u
```

**Proof record:** [[Static-Viscosity-Lipschitz-Coercive.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
