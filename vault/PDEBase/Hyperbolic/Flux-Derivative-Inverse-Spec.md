---
type: "theorem"
title: "Regularity and Lipschitz bound for the inverse flux derivative"
summary: "If F ∈ C²(ℝ) satisfies F'' ≥ θ > 0, then G = (F')⁻¹ is a strictly increasing C¹ global two-sided inverse of F' with G(y₂) - G(y₁) ≤ (y₂ - y₁) / θ for y₁ ≤ y₂."
tags: ["pde", "hyperbolic", "conservation-laws"]
aliases: []
lean: ["PDEBase.Hyperbolic.fluxDerivInv_spec"]
challenge: "Challenges.PDEBase.Hyperbolic.RiemannProblem"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $F : \mathbb{R} \to \mathbb{R}$ be twice continuously differentiable on $\mathbb{R}$, and suppose there exists $\theta > 0$ such that $F''(z) \ge \theta$ for all $z \in \mathbb{R}$. Then the [[Flux-Derivative-Inverse|inverse flux derivative]] $G$ of $F$ satisfies:
1. $G(F'(z)) = z$ for all $z \in \mathbb{R}$ and $F'(G(y)) = y$ for all $y \in \mathbb{R}$;
2. $G$ is strictly increasing on $\mathbb{R}$;
3. $G \in C^1(\mathbb{R})$; and
4. $G(y_2) - G(y_1) \le (y_2 - y_1) / \theta$ for all $y_1, y_2 \in \mathbb{R}$ with $y_1 \le y_2$.

## Why it matters

This justifies using $G = (F')^{-1}$ to build the self-similar fan profile in [[Riemann-Problem-Rarefaction-Wave]] and directly supplies the $1 / \theta$ slope bound that produces Oleinik's entropy estimate in [[Riemann-Problem-Rarefaction-Solution]].

## Proof idea

Because $F'' \ge \theta > 0$, the function $z \mapsto F'(z) - \theta z$ is nondecreasing, giving $F'(b) - F'(a) \ge \theta (b - a)$ for $a \le b$. This implies that $F'$ is strictly increasing (hence injective) and unbounded above and below (hence surjective by the intermediate value theorem). Thus `Function.invFun (deriv F)` is a global two-sided inverse of $F'$, strictly increasing, and $(1/\theta)$-Lipschitz (hence continuous). Applying the one-dimensional inverse function theorem yields $G'(y) = 1 / F''(G(y))$, which is continuous because $F'' \ge \theta > 0$ is continuous, so $G \in C^1(\mathbb{R})$.

## Fidelity

This formalizes the properties of $G := (F')^{-1}$ used in Evans (2010), §3.4.2, equation (28), printed p. 144, and §3.4.4, printed p. 153 and Step 2 of Theorem 4 on p. 155. Evans assumes $F \in C^\infty(\mathbb{R})$ with $F'' \ge \theta > 0$ throughout §3.4.2–§3.4.4; Lean weakens the regularity hypothesis to $F \in C^2(\mathbb{R})$, which is sharp for $G \in C^1(\mathbb{R})$.

Vacuity check: the hypotheses are satisfiable (e.g., $F(z) = z^2 / 2$ with $\theta = 1$). Because `ContDiff ℝ 2 F` holds on all of $\mathbb{R}$, both `deriv F` and `deriv (deriv F)` are genuine classical derivatives everywhere. Division by $\theta$ occurs under $0 < \theta$, so no division by zero occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Hyperbolic.RiemannProblem`

**Lean:** `PDEBase.Hyperbolic.fluxDerivInv_spec`, in `PDEBase.Hyperbolic.RiemannProblem`

```lean
PDEBase.Hyperbolic.fluxDerivInv_spec {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
  (hF'' : ∀ (z : ℝ), θ ≤ deriv (deriv F) z) :
  Function.LeftInverse (PDEBase.Hyperbolic.fluxDerivInv F) (deriv F) ∧
    Function.RightInverse (PDEBase.Hyperbolic.fluxDerivInv F) (deriv F) ∧
      StrictMono (PDEBase.Hyperbolic.fluxDerivInv F) ∧
        ContDiff ℝ 1 (PDEBase.Hyperbolic.fluxDerivInv F) ∧
          ∀ (y₁ y₂ : ℝ),
            y₁ ≤ y₂ →
              PDEBase.Hyperbolic.fluxDerivInv F y₂ - PDEBase.Hyperbolic.fluxDerivInv F y₁ ≤
                (y₂ - y₁) / θ
```

**Proof record:** [[Flux-Derivative-Inverse-Spec.proof]]

## Lean dependencies

- [[Flux-Derivative-Inverse]]
<!-- generated:end -->
