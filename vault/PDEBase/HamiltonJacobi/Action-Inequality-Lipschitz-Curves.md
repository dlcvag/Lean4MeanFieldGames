---
type: "theorem"
title: "Action inequality along Lipschitz curves for Lipschitz subsolutions of the cell problem"
summary: "If v is a Lipschitz viscosity subsolution of H(y, p + Dv) = c, with H convex and uniformly superlinear in p, then along every Lipschitz curve the action of L + c over [-T, 0] bounds p . (gamma(0) - gamma(-T)) + v(gamma(0)) - v(gamma(-T)) from above."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution", "PDEBase.HamiltonJacobi.intervalIntegrable_lagrangian_comp_lipschitz"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ActionInequality"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

- (bounded on slabs) for every $R > 0$ there is $M$ with $\lvert H(x, q) \rvert \le M$ whenever $\lvert q \rvert < R$;
- (uniformly continuous on slabs) for every $R > 0$, $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$, with $B(0, R)$ the open ball;
- (convex) $q \mapsto H(x, q)$ is convex for every $x$;
- (uniformly superlinear) for every $K \in \mathbb{R}$ there is $R$ with $K \lvert q \rvert \le H(x, q)$ whenever $\lvert q \rvert \ge R$, for all $x$.

Let $L$ be the [[Lagrangian-Of-Hamiltonian]], $L(x, w) = \sup_q (q \cdot w - H(x, q))$. Fix $p \in \mathbb{R}^n$ and $c \in \mathbb{R}$.

1. (Integrability.) For every $T > 0$ and every curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ that is Lipschitz on $[-T, 0]$, the function $t \mapsto L(\gamma(t), \gamma'(t)) + c$ is integrable on $[-T, 0]$. Here $\gamma'(t)$ is the derivative of $\gamma$ at $t$, which exists for almost every $t \in (-T, 0)$.
2. (Action inequality.) Let $v : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz and a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of
$$
H(y, p + Dv) - c = 0 .
$$
Then for every $T > 0$ and every curve $\gamma$ that is Lipschitz on $[-T, 0]$,
$$
p \cdot \bigl(\gamma(0) - \gamma(-T)\bigr) + v(\gamma(0)) - v(\gamma(-T)) \le \int_{-T}^0 \bigl( L(\gamma(t), \gamma'(t)) + c \bigr) \, dt .
$$

## Why it matters

The inequality says that $y \mapsto p \cdot y + v(y)$ is dominated by the action $L + c$: it is the defining property of a subsolution in weak KAM theory, and the step from which Tran derives the large-time behaviour of backward characteristics (Theorem 6.12 of the book) and the characterization of Lipschitz subsolutions ([[Lipschitz-Subsolution-Characterization]]). With $c = \overline{H}(p)$ and $v$ a corrector it is Lemma 6.14 of the book.

## Proof idea

As in the book, with the subsolution remark built in. By Tran's Theorem 2.32 (`isStaticViscositySubsolution_iff_ae_of_convex`), a Lipschitz viscosity subsolution of a convex equation satisfies $H(y, p + \nabla v(y)) \le c$ almost everywhere. Mollify: $v_k = \eta_{r_k} * v$ is smooth and Lipschitz with the same constant, and by Jensen's inequality (convexity of $H$ in $q$) and uniform continuity of $H$ in $x$ on the slab $\lvert q \rvert \le \mathrm{Lip}(v)$, $H(y, p + \nabla v_k(y)) \le c + \tfrac{1}{k+1}$ everywhere. Along $\gamma$, the Fenchel–Young inequality $w \cdot (p + \nabla v_k) \le L(y, w) + H(y, p + \nabla v_k)$ and the fundamental theorem of calculus for the Lipschitz function $t \mapsto p \cdot \gamma(t) + v_k(\gamma(t))$ give the inequality with $c + \tfrac{1}{k+1}$; let $k \to \infty$, using $v_k \to v$ uniformly. Part 1 follows from the bounds on $L$ on slabs inherited from $H$ (Tran's Lemma 2.20).

## Fidelity

Tran (2021), Lemma 6.14 (`lem: any Lip curve`), `chapter-convextorus.tex`, lines 741–749, with Remark 6.15 (`rem: any Lip curve`, lines 787–790), which says that a subsolution suffices; proof lines 761–784. Differences:

- **Weaker hypotheses on $H$.** The book assumes `eq: H Tonelli` (lines 630–635): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I \le D^2_{pp} H \le \theta^{-1} I$. The Lean assumes only boundedness and uniform continuity on slabs, convexity and uniform superlinearity, with no periodicity and no smoothness. A Hamiltonian satisfying the book's assumption, lifted to $\mathbb{R}^n$, satisfies these: it is periodic and continuous, hence bounded and uniformly continuous on slabs, and uniform convexity gives $H(y, q) \ge \tfrac{\theta}{2}\lvert q \rvert^2 - C$.
- **$\mathbb{R}^n$ in place of the torus.** The book's $v \in \mathrm{Lip}(\mathbb{T}^n)$ is, here, a Lipschitz function on $\mathbb{R}^n$, not necessarily periodic; a periodic Lipschitz function is a special case. The book's curve is $\gamma : (-\infty, 0] \to \mathbb{R}^n$ Lipschitz; the Lean asks only that $\gamma$ be Lipschitz on $[-T, 0]$ for the given $T$, which is weaker.
- **The constant $c$ replaces $\overline{H}(p)$.** The book has a solution of the cell problem $H(y, p + Dv) = \overline{H}(p)$; the Lean has a subsolution of $H(y, p + Dv) = c$ for any real $c$ (Remark 6.15 for the subsolution; nothing in the proof uses that $c$ is the effective Hamiltonian).
- $\gamma'(t)$ is Mathlib's `deriv γ t`, which is $0$ where $\gamma$ is not differentiable. Since $\gamma$ is Lipschitz on $[-T, 0]$ it is differentiable at almost every $t \in (-T, 0)$, so the integrand differs from the book's only on a null set, and part 1 shows that the integral is a true Lebesgue integral and not Lean's $0$ for a non-integrable function.

Vacuity check: the hypotheses are satisfiable, for example by $H(x, q) = \tfrac12 \lvert q \rvert^2$, $p = 0$, $c = 0$ and $v = 0$, and the conclusion is not trivial: for $H(x, q) = \tfrac12 \lvert q \rvert^2$ and $c = 0$ it fails for $v(y) = 2 y_1$, which is not a subsolution, and $\gamma(t) = t e_1$ on $[-1, 0]$, where the left side is $2$ and the right side is $\tfrac12$. The Lagrangian is the real-valued Legendre transform, finite here by superlinearity, so its junk value for infinite suprema does not arise.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ActionInequality`

**Lean:** `PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution`, in `PDEBase.HamiltonJacobi.ActionInequality`

```lean
PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution {n : ℕ} {K : NNReal}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |H x q| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (L : ℝ), ∃ R, ∀ (x q : EuclideanSpace ℝ (Fin n)), R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
  (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v)
  (hsub :
    PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun y x q => H y (p + q) - c) v)
  {T : ℝ} (hT : 0 < T) {M : NNReal} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
  (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
  inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
    ∫ (t : ℝ) in -T..0, PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H (γ t) (deriv γ t) + c
```

**Proof record:** [[Action-Inequality-Lipschitz-Curves.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
<!-- generated:end -->
