---
type: "theorem"
title: "The discounted Lagrangian value function is a viscosity solution of the static equation"
summary: "For lambda > 0 and a Hamiltonian H bounded and uniformly continuous on R^n x B(0, R), convex and uniformly superlinear in p, the value function u(x) = inf of the integral of exp(-lambda s) L(gamma, -gamma') over paths from x, with L the Legendre transform of H, is a viscosity solution of lambda u + H(x, Du) = 0 on R^n."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "control"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySolution", "PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySubsolution", "PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySupersolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $\lambda > 0$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$;
3. $p \mapsto H(x, p)$ is convex for every $x$;
4. for every $K \in \mathbb{R}$ there is $R$ with $K \Vert p \Vert \le H(x, p)$ for all $x$ and all $\Vert p \Vert \ge R$.

Let $L$ be the [[Lagrangian-Of-Hamiltonian|Legendre transform]] of $H$ and $u$ the [[Discounted-Lagrangian-Value|discounted Lagrangian value function]] of $L$ and $\lambda$,
$$
u(x) = \inf \Bigl\{ \int_0^\infty e^{-\lambda s} L\bigl(\gamma(s), -\gamma'(s)\bigr)\, ds \Bigr\},
$$
over the admissible paths from $x$. Then $u$ is a [[Static-Viscosity-Subsolution]] and a [[Static-Viscosity-Supersolution]], hence a [[Static-Viscosity-Solution]], of
$$
\lambda u + H(x, Du) = 0 \qquad \text{in } \mathbb{R}^n,
$$
that is, of $F(x, r, p) = \lambda r + H(x, p) = 0$ on $\mathbb{R}^n$.

## Why it matters

It is the representation of the solution of the static equation by the Lagrangian, not by controls: the control problem of [[Discounted-Value-Viscosity-Solution]] with the non-compact control set $\mathbb{R}^n$. With the Lipschitz continuity of $u$ ([[Discounted-Lagrangian-Value-Lipschitz]]) and the comparison principle ([[Static-Viscosity-Comparison]]) it identifies $u$ as the unique bounded uniformly continuous solution.

## Proof idea

The proof follows that of [[Discounted-Value-Viscosity-Solution]], with the dynamic programming principle in Lagrangian form ([[Discounted-Lagrangian-Value-DPP]]), which holds since $L$ is bounded below ([[Lagrangian-Inherited-Properties]]). Subsolution: for a $C^1$ function $\varphi$ touching $u$ from above at $x_0$ (so $\varphi(x_0) = u(x_0)$, after adding a constant) and a fixed $v$, compare along the straight path $\gamma(s) = x_0 - s v$, whose velocity is $\omega = -v$ and whose cost is $L(\gamma, v)$. The dynamic programming principle gives $\varphi(x_0) = u(x_0) \le \int_0^h e^{-\lambda s} L(\gamma(s), v)\, ds + e^{-\lambda h} \varphi(\gamma(h))$. Apply the fundamental theorem of calculus to $s \mapsto e^{-\lambda s} \varphi(\gamma(s))$, whose derivative is $e^{-\lambda s}(-\lambda \varphi(\gamma) - D\varphi(\gamma) \cdot v)$, divide by $h$ and let $h \to 0$: this gives $\lambda u(x_0) + D\varphi(x_0) \cdot v \le L(x_0, v)$. Taking the supremum over $v$ of $D\varphi(x_0) \cdot v - L(x_0, v)$ and using $H = L^*$ ([[Legendre-Transform-Duality]]) gives $\lambda u(x_0) + H(x_0, D\varphi(x_0)) \le 0$. (With the opposite sign, $D\varphi \cdot (-v) \le L(x_0, v) - \lambda u$, the supremum would give $H(x_0, -D\varphi(x_0))$; and it is false: for $H = (p - \cos x)^2/2 - \sin x$, $\lambda = 1$, one has $u = \sin$, and $\varphi = \sin$ at $x_0 = 0$ with $v = -1$ gives $1 \le -1/2$.) Supersolution: for $\varphi$ touching from below, take nearly optimal velocities over a short time; uniform superlinearity of $L$ keeps the paths near $x_0$, the chain rule along an absolutely continuous path (approximating the velocity in $L^1$ by continuous ones) and the Fenchel inequality give the opposite inequality in the limit.

## Fidelity

1. Tran (2021), Theorem 2.18, `chapter2-HJ.tex`, lines 647–665, with Remark 2.19 (lines 670–685). The book skips the proof ("it follows the same lines" as Theorem 2.11, line 667).
2. Differences from the book:
   - The book's hypothesis $H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)$ (line 653) is not assumed: the proof does not use it. The Lean statement is stronger. The other hypotheses are the book's `optimal control L` (lines 653–660): $\mathrm{BUC}$ on $\mathbb{R}^n \times B(0, R)$ is split into boundedness (1) and uniform continuity (2), and the limit $\lim_{|p| \to \infty} \inf_x H(x, p)/|p| = +\infty$ is its unwound form (4).
   - The book's viscosity solutions are continuous functions (Definition 1.9, `chapter1-HJ.tex`, lines 475–486), while the Lean's predicates keep continuity outside. Continuity of $u$ is not part of this result: it is [[Discounted-Lagrangian-Value-Lipschitz]], which gives the book's continuity.
   - The infimum is over admissible velocities in the sense of [[Discounted-Lagrangian-Value]], that is, locally absolutely continuous paths from $x$ with integrable discounted cost, which is the book's extended infimum under the hypotheses; see that note for the reading of "$\gamma' \in L^1([0, T])$" (row 87 of `paper_registry/misprints/Tran2021.md`).
   - The book's solution is stated for $\gamma' \in L^1$ "for any $T > 0$"; the Lean takes $T \ge 0$, which is the same.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert^2 / 2$, with $L(x, v) = \Vert v \Vert^2 / 2$, $u = 0$ and $\lambda u + H(x, Du) = 0$ at differentiability points. Junk values: $L$ is finite under the hypotheses (the supremum defining it is attained, by convexity and superlinearity), the actions are genuine integrals on admissible velocities, and $u$ is a genuine infimum ([[Discounted-Lagrangian-Value-Bounds]]).
4. Misprints: row 87 of `paper_registry/misprints/Tran2021.md`. Remark 2.19's dictionary $b(x, v) = v$, $f(x, v) = L(x, -v)$ was checked against the formula and has no misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`

**Lean:** `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`

```lean
PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p)
    (PDEBase.Control.discountedLagrangianValue (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H)
      lam)
```

**Proof record:** [[Discounted-Lagrangian-Value-Viscosity-Solution.proof]]

## Lean dependencies

- [[Discounted-Lagrangian-Value]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Static-Viscosity-Solution]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
