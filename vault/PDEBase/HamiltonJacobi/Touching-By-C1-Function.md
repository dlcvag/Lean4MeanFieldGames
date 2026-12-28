---
type: "theorem"
title: "Touching a differentiable function by a C¹ function"
summary: "If u : ℝ^n → ℝ is continuous and differentiable at x₀, there exist C¹ functions v touching u from above (strict local max of u - v) and from below (strict local min of u - v) at x₀."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "calculus"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above", "PDEBase.HamiltonJacobi.exists_contDiff_one_touching_below"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityBasics"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous, and suppose $u$ is Fréchet differentiable at $x_0 \in \mathbb{R}^n$.
1. There exists $v \in C^1(\mathbb{R}^n)$ such that $u(x_0) = v(x_0)$ and $u(x) - v(x) < u(x_0) - v(x_0)$ for all $x \ne x_0$ in a neighborhood of $x_0$.
2. There exists $v \in C^1(\mathbb{R}^n)$ such that $u(x_0) = v(x_0)$ and $u(x_0) - v(x_0) < u(x) - v(x)$ for all $x \ne x_0$ in a neighborhood of $x_0$.

## Why it matters

This is the key calculus lemma underlying [[Viscosity-Solution-Consistency]]: whenever a continuous viscosity solution happens to be differentiable at a point, it can be touched strictly from above and below by $C^1$ test functions, forcing both viscosity inequalities to hold at that point.

## Proof idea

By translating and subtracting the affine tangent approximation $u(x_0) + Du(x_0)(x - x_0)$, reduce to the case $x_0 = 0$, $u(0) = 0$, and $Du(0) = 0$. Define the radial modulus $\rho(r) = \sup_{0 < \lVert x \rVert \le r} \lvert u(x) \rvert / \lVert x \rVert$ for $r > 0$ (with $\rho(0) = 0$), the supremum of the pointwise quotient, which is continuous, nondecreasing, and vanishes at $0$ since $u(x) = o(\lVert x \rVert)$, as in Evans. Integrating $\rho$ over $[\lVert x \rVert, 2\lVert x \rVert]$ gives a radial $C^1$ function $v_0(x) = \int_{\lVert x \rVert}^{2\lVert x \rVert} \rho(s)\,ds + \lVert x \rVert^2$ satisfying $v_0(0) = 0$, $Dv_0(0) = 0$, and $u(x) < v_0(x)$ for all $x \ne 0$, since $\lvert u(x) \rvert \le \rho(\lVert x \rVert)\lVert x \rVert \le \int_{\lVert x \rVert}^{2\lVert x \rVert} \rho(s)\,ds$ by monotonicity. Restoring the affine part yields part 1; applying part 1 to $-u$ yields part 2.

## Fidelity

This formalizes Evans (2010), §10.1.2, Lemma (*Touching by a $C^1$ function*), printed p. 584, together with its downward counterpart (applied to $-u$ in Step 3 of Theorem 1 on printed p. 586). The Lean statement matches Evans's Lemma verbatim on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), expressing the strict local extremum in filter form `∀ᶠ x in 𝓝[≠] x₀`.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $u \equiv 0$, $x_0 = 0$). No `fderiv`, integrals, or divisions appear in the theorem signatures, and there are no project-defined terms in the signatures requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityBasics`

**Lean:** `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

```lean
PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : Continuous u) {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u x₀) :
  ∃ v,
    ContDiff ℝ 1 v ∧
      u x₀ = v x₀ ∧
        ∀ᶠ (x : EuclideanSpace ℝ (Fin n)) in nhdsWithin x₀ {x₀}ᶜ, u x - v x < u x₀ - v x₀
```

**Proof record:** [[Touching-By-C1-Function.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
