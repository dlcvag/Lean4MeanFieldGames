---
type: "theorem"
title: "Shock wave solution of Riemann's problem"
summary: "For uniformly convex C² flux F and u_l > u_r, the Riemann shock wave is an entropy integral solution of Riemann's problem satisfying Lax's shock inequalities."
tags: ["pde", "hyperbolic", "conservation-laws", "riemann-problem"]
aliases: []
lean: ["PDEBase.Hyperbolic.riemann_problem_shock"]
challenge: "Challenges.PDEBase.Hyperbolic.RiemannProblem"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $F : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable on $\mathbb{R}$, suppose there exists $\theta > 0$ such that $F''(z) \ge \theta$ for all $z \in \mathbb{R}$, and let $u_l, u_r \in \mathbb{R}$ satisfy $u_r < u_l$. Then the [[Riemann-Problem-Shock-Wave|Riemann shock wave]] $u$ for $(F, u_l, u_r)$:
1. is an [[Scalar-Conservation-Law-Integral-Solution|integral solution]] of $u_t + F(u)_x = 0$ with [[Riemann-Problem-Initial-Data|Riemann initial datum]] for $(u_l, u_r)$;
2. satisfies the [[Scalar-Conservation-Law-Entropy-Condition|entropy condition]]; and
3. satisfies Lax's shock inequalities
   $$
   F'(u_r) < \frac{F(u_l) - F(u_r)}{u_l - u_r} < F'(u_l).
   $$

## Why it matters

This resolves the compressive ($u_l > u_r$) case of Riemann's problem for uniformly convex scalar conservation laws, showing that the discontinuous traveling wave with Rankine–Hugoniot speed is both a weak integral solution and physically admissible under Oleinik's and Lax's entropy conditions.

## Proof idea

Apply [[Rankine-Hugoniot-Piecewise-Constant]] with $x_0 = 0$ and $\sigma = (F(u_l) - F(u_r)) / (u_l - u_r)$, noting that $F(u_l) - F(u_r) = \sigma (u_l - u_r)$ holds identically since $u_l \ne u_r$. Because $u_r < u_l$, the step function $x \mapsto u(x, t)$ is nonincreasing for each $t > 0$, so $u(x + z, t) - u(x, t) \le 0$ for all $t > 0$ and $z > 0$, verifying the entropy condition with $C = 0$. Finally, by the mean value theorem there exists $c \in (u_r, u_l)$ with $F'(c) = \sigma$, and strict monotonicity of $F'$ gives $F'(u_r) < \sigma < F'(u_l)$.

## Fidelity

This formalizes Evans (2010), §3.4.4, Theorem 4 (i) (*Solution of Riemann's problem*), printed pp. 153–154, together with Lax's shock inequalities (§3.4.1, equation (17), p. 142, verified in Step 1 of Theorem 4 on p. 154). Differences from Evans:
- **Uniqueness omitted:** Evans states that the shock wave is the *unique* entropy solution, citing §3.4.3 Theorem 3 ($L^1$-contraction / uniqueness of entropy solutions, pp. 149–153), which is not yet in the library; uniqueness is therefore omitted from the Lean theorem.
- Evans assumes $F \in C^\infty(\mathbb{R})$, whereas Lean requires only $F \in C^2(\mathbb{R})$.

Vacuity check: the hypotheses are satisfiable (e.g., $F(z) = z^2 / 2$, $\theta = 1$, $u_l = 1$, $u_r = 0$). `ContDiff ℝ 2 F` ensures `deriv F` and `deriv (deriv F)` are classical everywhere, and $u_r < u_l$ ensures $u_l - u_r \ne 0$ so the division in the shock speed $\sigma$ is non-degenerate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.RiemannProblem`

**Lean:** `PDEBase.Hyperbolic.riemann_problem_shock`, in `PDEBase.Hyperbolic.RiemannProblem`

```lean
PDEBase.Hyperbolic.riemann_problem_shock {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
  (hF'' : ∀ (z : ℝ), θ ≤ deriv (deriv F) z) {u_l u_r : ℝ} (hu : u_r < u_l) :
  PDEBase.Hyperbolic.IsIntegralSolution F (PDEBase.Hyperbolic.riemannInit u_l u_r)
      (PDEBase.Hyperbolic.riemannShock F u_l u_r) ∧
    PDEBase.Hyperbolic.SatisfiesEntropyCondition (PDEBase.Hyperbolic.riemannShock F u_l u_r) ∧
      deriv F u_r < (F u_l - F u_r) / (u_l - u_r) ∧ (F u_l - F u_r) / (u_l - u_r) < deriv F u_l
```

**Proof record:** [[Riemann-Problem-Shock-Solution.proof]]

## Lean dependencies

- [[Riemann-Problem-Initial-Data]]
- [[Riemann-Problem-Shock-Wave]]
- [[Scalar-Conservation-Law-Entropy-Condition]]
- [[Scalar-Conservation-Law-Integral-Solution]]
<!-- generated:end -->
