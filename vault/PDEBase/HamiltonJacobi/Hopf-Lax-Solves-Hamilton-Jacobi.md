---
type: "theorem"
title: "The Hopf–Lax formula solves the Hamilton–Jacobi equation"
summary: "At every positive-time point where the Hopf–Lax function is Fréchet differentiable, it satisfies the Hamilton–Jacobi equation."
tags: ["pde", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxSolution"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \to \mathbb{R}$ be convex on $\mathbb{R}^n$ and [[Superlinear-Growth|superlinear]] in the sense that $H(w) / \Vert w \Vert \to +\infty$ as $\Vert w \Vert \to \infty$, and let $g : \mathbb{R}^n \to \mathbb{R}$ be $K$-Lipschitz for some $K \ge 0$. Define the real-valued Lagrangian $L : \mathbb{R}^n \to \mathbb{R}$ as the real part of the [[Fenchel-Conjugate|Fenchel conjugate]] of $H$:
$$
L(q) = \sup_{w \in \mathbb{R}^n} \bigl(\langle q, w \rangle - H(w)\bigr)
\qquad (q \in \mathbb{R}^n),
$$
and define the [[Hopf-Lax-Function|Hopf–Lax function]] $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ by
$$
u(x, t) = \inf_{y \in \mathbb{R}^n} \left\{ t L\!\left(\frac{x - y}{t}\right) + g(y) \right\} \quad (t > 0),
\qquad u(x, t) = g(x) \quad (t \le 0).
$$
Let $x, p \in \mathbb{R}^n$ and $t, u_t \in \mathbb{R}$ with $t > 0$. If $u$ is Fréchet differentiable at $(x, t)$ with derivative $(v, \tau) \mapsto \langle p, v \rangle + u_t \tau$, then
$$
u_t + H(p) = 0.
$$

## Why it matters

This pointwise PDE identity is the core link between the variational Hopf–Lax formula and the first-order Hamilton–Jacobi equation $u_t + H(Du) = 0$. Combined with Lipschitz continuity and Rademacher's theorem, it yields [[Hopf-Lax-Ae-Solution]].

## Proof idea

Convexity and superlinearity of $H$ imply that $L = H^*$ is everywhere finite, convex, and superlinear, and that $L^* = H$ by Fenchel–Moreau biconjugation. For fixed $v \in \mathbb{R}^n$ and small $h > 0$, the Hopf–Lax semigroup identity gives $u(x + hv, t + h) - u(x, t) \le h L(v)$; dividing by $h$ and letting $h \to 0^+$ yields $\langle p, v \rangle + u_t \le L(v)$, so $L^*(p) \le -u_t$. In the opposite direction, superlinearity of $L$ and Lipschitz continuity of $g$ ensure that the Hopf–Lax infimum at $(x, t)$ is attained at some $z \in \mathbb{R}^n$. Setting $q = (x - z) / t$ and evaluating the Hopf–Lax infimum at $(x - hq, t - h)$ with the same competitor $z$ for $0 < h < t$ gives $u(x - hq, t - h) - u(x, t) \le -h L(q)$; dividing by $h$ and letting $h \to 0^+$ yields $-\langle p, q \rangle - u_t \le -L(q)$, hence $-u_t \le \langle p, q \rangle - L(q) \le L^*(p)$. Thus $L^*(p) = -u_t$, and biconjugation gives $u_t + H(p) = 0$.

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §3.3.2, Theorem 5 (Solving the Hamilton–Jacobi equation), printed p. 127.

Differences from the source:
- Evans carries over a standing smoothness assumption on $H$ from §3.3.1 (p. 123), though the proof of Theorem 5 uses only convexity and superlinearity. Lean omits smoothness, so the theorem applies to general convex superlinear Hamiltonians.
- Evans works in $\mathbb{R}^n$ with $n \ge 1$. Lean quantifies over `{n : ℕ}`, allowing $n = 0$; when $n = 0$ the superlinearity filter `comap norm atTop` is `⊥` (so `Superlinear H` holds vacuously), $L(0) = -H(0)$, and $u(0, t) = g(0) - t H(0)$ still genuinely satisfies $u_t + H(0) = 0$.
- `hopfLax` extends $u$ to $\mathbb{R}^n \times \mathbb{R}$ by setting $u(x, t) = g(x)$ for $t \le 0$. Since $t > 0$ lies in the open upper half-space, Fréchet differentiability at $(x, t)$ depends only on values with $t > 0$ and is unaffected by the $t \le 0$ extension.
- Differentiability at $(x, t)$ is stated using Mathlib's `HasFDerivAt` with derivative `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` instead of bare `fderiv` or `deriv`.

Vacuity checks:
- `L q` is written `(conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal`. Under `ConvexOn ℝ univ H` and `Superlinear H`, `conjugate_coe_toReal_of_superlinear` proves the extended-real conjugate is finite everywhere (attained by a global maximizer), so `.toReal` never produces the junk value `0`.
- Inside `hopfLax`, the `ciInf` is evaluated only for `0 < t`, where `L` is convex and superlinear and `g` is Lipschitz; `hopfLaxInf_attained` shows the infimum is bounded below and attained, so `ciInf` never produces the junk value `0`.
- Division by `t` in `t⁻¹ • (x - y)` occurs only in the `0 < t` branch; division by `‖q‖` in `Superlinear H` is taken along `comap norm atTop`, where `‖q‖` is arbitrarily large and nonzero.
- `HasFDerivAt` rules out bare-`fderiv` vacuity, and the hypotheses are satisfiable (for instance $H(p) = \tfrac{1}{2}\Vert p \Vert^2$, $g = 0$, $u = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxSolution`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi`, in `PDEBase.HamiltonJacobi.HopfLaxSolution`

```lean
PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi {n : ℕ} {H g : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : NNReal} (hH : ConvexOn ℝ Set.univ H) (hs : PDEBase.HamiltonJacobi.Superlinear H)
  (hg : LipschitzWith K g) {x p : EuclideanSpace ℝ (Fin n)} {t ut : ℝ} (ht : 0 < t)
  (hdiff :
    HasFDerivAt
      (fun z =>
        PDEBase.HamiltonJacobi.hopfLax
          (fun q => (AnalysisBase.Convex.conjugate (fun w => ↑(H w)) ((innerSL ℝ) q)).toReal) g z.1
          z.2)
      (((innerSL ℝ) p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t)) :
  ut + H p = 0
```

**Proof record:** [[Hopf-Lax-Solves-Hamilton-Jacobi.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
<!-- generated:end -->
