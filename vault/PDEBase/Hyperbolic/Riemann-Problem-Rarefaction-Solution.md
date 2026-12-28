---
type: "theorem"
title: "Rarefaction wave solution of Riemann's problem"
summary: "For uniformly convex C² flux F and u_l < u_r, the centered rarefaction wave is a continuous entropy integral solution of Riemann's problem satisfying the explicit Oleinik estimate with constant 1 / θ."
tags: ["pde", "hyperbolic", "conservation-laws", "riemann-problem"]
aliases: []
lean: ["PDEBase.Hyperbolic.riemann_problem_rarefaction"]
challenge: "Challenges.PDEBase.Hyperbolic.RiemannProblem"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $F : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable on $\mathbb{R}$, suppose there exists $\theta > 0$ such that $F''(z) \ge \theta$ for all $z \in \mathbb{R}$, and let $u_l, u_r \in \mathbb{R}$ satisfy $u_l < u_r$. Then the [[Riemann-Problem-Rarefaction-Wave|Riemann rarefaction wave]] $u$ for $(F, u_l, u_r)$:
1. is an [[Scalar-Conservation-Law-Integral-Solution|integral solution]] of $u_t + F(u)_x = 0$ with [[Riemann-Problem-Initial-Data|Riemann initial datum]] for $(u_l, u_r)$;
2. satisfies the [[Scalar-Conservation-Law-Entropy-Condition|entropy condition]];
3. is continuous on the open upper half-plane $\mathbb{R} \times (0, \infty)$; and
4. satisfies the explicit Oleinik estimate
   $$
   u(x + z, t) - u(x, t) \le \frac{1 / \theta}{t}\,z
   $$
   for all $x \in \mathbb{R}$, all $t > 0$, and all $z > 0$.

## Why it matters

This resolves the expansive ($u_l < u_r$) case of Riemann's problem for uniformly convex scalar conservation laws, showing that an initial jump discontinuity instantaneously regularizes into a continuous self-similar rarefaction fan obeying Oleinik's one-sided Lipschitz bound with explicit constant $1 / \theta$.

## Proof idea

Write $u(x, t) = \tilde{u}(x / t)$ where $\tilde{u}$ clamps $G = (F')^{-1}$ to $[u_l, u_r]$ outside $[F'(u_l), F'(u_r)]$. By [[Flux-Derivative-Inverse-Spec]], $\tilde{u}$ is continuous, bounded between $u_l$ and $u_r$, and $(1 / \theta)$-Lipschitz on $\mathbb{R}$, which immediately yields continuity of $u$ on $\mathbb{R} \times (0, \infty)$ and the Oleinik estimate with $C = 1 / \theta$ (hence the entropy condition). To verify the integral-solution identity against a compactly supported $C^1$ test function $v$ on $\mathbb{R} \times [0, \infty)$, integrate by parts on $\mathbb{R} \times [\varepsilon, \infty)$ using the self-similar PDE $u_t + F(u)_x = 0$ (which holds classically in each of the three sectors, with boundary fluxes canceling across the two continuous rays $x = F'(u_l) t$ and $x = F'(u_r) t$), and let $\varepsilon \to 0^+$ via dominated convergence.

## Fidelity

This formalizes Evans (2010), §3.4.4, Theorem 4 (ii) (*Solution of Riemann's problem*), printed pp. 154–155, together with continuity on $\mathbb{R} \times (0, \infty)$ and the explicit Oleinik constant $C = 1 / \theta$ from Step 2 on p. 155. Differences from Evans:
- **Uniqueness omitted:** As in [[Riemann-Problem-Shock-Solution]], Evans's uniqueness claim relies on §3.4.3 Theorem 3 ($L^1$-contraction / uniqueness of entropy solutions), which is not yet in the library, so uniqueness is omitted here.
- Evans assumes $F \in C^\infty(\mathbb{R})$, whereas Lean requires only $F \in C^2(\mathbb{R})$.

Vacuity check: the hypotheses are satisfiable (e.g., $F(z) = z^2 / 2$, $\theta = 1$, $u_l = 0$, $u_r = 1$). `ContDiff ℝ 2 F` ensures `deriv (deriv F)` is classical everywhere, and the Oleinik bound divides only by $\theta > 0$ and $t > 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.RiemannProblem`

**Lean:** `PDEBase.Hyperbolic.riemann_problem_rarefaction`, in `PDEBase.Hyperbolic.RiemannProblem`

```lean
PDEBase.Hyperbolic.riemann_problem_rarefaction {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
  (hθ : 0 < θ) (hF'' : ∀ (z : ℝ), θ ≤ deriv (deriv F) z) {u_l u_r : ℝ} (hu : u_l < u_r) :
  PDEBase.Hyperbolic.IsIntegralSolution F (PDEBase.Hyperbolic.riemannInit u_l u_r)
      (PDEBase.Hyperbolic.riemannRarefaction F u_l u_r) ∧
    PDEBase.Hyperbolic.SatisfiesEntropyCondition (PDEBase.Hyperbolic.riemannRarefaction F u_l u_r) ∧
      ContinuousOn (fun p => PDEBase.Hyperbolic.riemannRarefaction F u_l u_r p.1 p.2)
          {p | 0 < p.2} ∧
        ∀ (x t z : ℝ),
          0 < t →
            0 < z →
              PDEBase.Hyperbolic.riemannRarefaction F u_l u_r (x + z) t -
                  PDEBase.Hyperbolic.riemannRarefaction F u_l u_r x t ≤
                1 / θ / t * z
```

**Proof record:** [[Riemann-Problem-Rarefaction-Solution.proof]]

## Lean dependencies

- [[Riemann-Problem-Initial-Data]]
- [[Riemann-Problem-Rarefaction-Wave]]
- [[Scalar-Conservation-Law-Entropy-Condition]]
- [[Scalar-Conservation-Law-Integral-Solution]]
<!-- generated:end -->
