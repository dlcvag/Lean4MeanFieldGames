---
type: "theorem"
title: "The Hopf–Lax formula as an almost-everywhere solution"
summary: "The Hopf–Lax function is Lipschitz on the closed upper half-space, solves the Hamilton–Jacobi equation almost everywhere for positive time, and equals the initial datum at time zero."
tags: ["pde", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_ae_solution"]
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
Then all three of the following hold:
- there exists $C \ge 0$ such that $u$ is $C$-Lipschitz on $\mathbb{R}^n \times [0, \infty)$;
- for Lebesgue-almost-every $(x, t) \in \mathbb{R}^n \times \mathbb{R}$ with $t > 0$, there exist $p \in \mathbb{R}^n$ and $u_t \in \mathbb{R}$ such that $u$ is Fréchet differentiable at $(x, t)$ with derivative $(v, \tau) \mapsto \langle p, v \rangle + u_t \tau$ and $u_t + H(p) = 0$;
- $u(x, 0) = g(x)$ for every $x \in \mathbb{R}^n$.

## Why it matters

This theorem establishes existence of a globally Lipschitz, almost-everywhere solution to the Cauchy problem for first-order Hamilton–Jacobi equations with convex superlinear Hamiltonian and Lipschitz initial data, providing the canonical example motivating viscosity solutions.

## Proof idea

By convex duality, $L = H^*$ is convex and superlinear, so the Hopf–Lax Lipschitz estimate gives a constant $C$ for which $u$ is $C$-Lipschitz on $\mathbb{R}^n \times [0, \infty)$, and by definition $u(x, 0) = g(x)$. Rademacher's theorem (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`) yields differentiability within $\mathbb{R}^n \times [0, \infty)$ at Lebesgue-almost-every point of $\mathbb{R}^n \times [0, \infty)$. At every such point with $t > 0$, the closed upper half-space is a neighborhood of $(x, t)$, so $u$ is Fréchet differentiable at $(x, t)$ with some spatial gradient $p$ and time derivative $u_t$. Applying [[Hopf-Lax-Solves-Hamilton-Jacobi]] gives $u_t + H(p) = 0$.

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §3.3.2, Theorem 6 (Hopf–Lax formula as solution), printed p. 128.

Differences from the source:
- As in Theorem 5, smoothness of $H$ (from §3.3.1, p. 123) is omitted because only convexity and superlinearity are used.
- Evans works in $\mathbb{R}^n$ with $n \ge 1$; Lean quantifies over `{n : ℕ}`, allowing $n = 0$ (where `Superlinear H` holds vacuously and the conclusion still holds for $u(0, t) = g(0) - t H(0)$).
- Lipschitz continuity is stated on the closed upper half-space `{z | 0 ≤ z.2}` with the product metric on `EuclideanSpace ℝ (Fin n) × ℝ` (bi-Lipschitz equivalent to the Euclidean metric on $\mathbb{R}^{n+1}$). Together with `∀ x, hopfLax L g x 0 = g x`, this captures continuous attainment of the initial datum on $\mathbb{R}^n \times \{0\}$.
- Almost-everywhere differentiability and the PDE are stated jointly for `∀ᵐ z ∂volume, 0 < z.2 → ...` via `HasFDerivAt` with `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)`, avoiding bare `fderiv` or `deriv`.

Vacuity checks:
- Under `ConvexOn ℝ univ H` and `Superlinear H`, `conjugate_coe_toReal_of_superlinear` ensures `L q` is everywhere finite, so `EReal.toReal` never returns its junk value `0`.
- For `t > 0`, `hopfLaxInf_attained` ensures the infimum in `hopfLax` is bounded below and attained, so `ciInf` never returns its junk value `0`.
- `volume` on `EuclideanSpace ℝ (Fin n) × ℝ` is the product Lebesgue measure (`IsAddHaarMeasure`), and `{z | 0 < z.2}` is open with positive (infinite) measure, so the `∀ᵐ z ∂volume, 0 < z.2 → ...` quantification is non-vacuous and equivalent to almost everywhere with respect to `volume.restrict {z | 0 < z.2}`.
- `HasFDerivAt` rules out bare-`fderiv` vacuity, and the hypotheses are satisfiable (for instance $H(p) = \tfrac{1}{2}\Vert p \Vert^2$ and $g = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxSolution`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_ae_solution`, in `PDEBase.HamiltonJacobi.HopfLaxSolution`

```lean
PDEBase.HamiltonJacobi.hopfLax_ae_solution {n : ℕ} {H g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
  (hH : ConvexOn ℝ Set.univ H) (hs : PDEBase.HamiltonJacobi.Superlinear H)
  (hg : LipschitzWith K g) :
  have L := fun q => (AnalysisBase.Convex.conjugate (fun w => ↑(H w)) ((innerSL ℝ) q)).toReal;
  (∃ C, LipschitzOnWith C (fun z => PDEBase.HamiltonJacobi.hopfLax L g z.1 z.2) {z | 0 ≤ z.2}) ∧
    (∀ᵐ (z : EuclideanSpace ℝ (Fin n) × ℝ),
        0 < z.2 →
          ∃ p ut,
            HasFDerivAt (fun y => PDEBase.HamiltonJacobi.hopfLax L g y.1 y.2)
                (((innerSL ℝ) p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) z ∧
              ut + H p = 0) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)), PDEBase.HamiltonJacobi.hopfLax L g x 0 = g x
```

**Proof record:** [[Hopf-Lax-Ae-Solution.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
<!-- generated:end -->
