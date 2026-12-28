---
type: "definition"
title: "Coercivity of ½H² + D_xH·p"
summary: "Φ(x, p) = ½ H(x, p)² + D_xH(x, p)·p, and the coercivity Φ(x, p) → ∞ as |p| → ∞ uniformly in x, the condition under which Bernstein's method bounds the gradient of solutions of the viscous Hamilton–Jacobi equation."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.hjPhi", "PDEBase.Parabolic.IsCoercivePhi"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ and $\hat H$ the same function on $\mathbb{R}^n \times \mathbb{R}^n$ ([[Bounded-Hamiltonian]]). For $x, p \in \mathbb{R}^n$,
$$
\Phi(x, p) = \tfrac12 H(x, p)^2 + D\hat H(x, p)\,(p, 0)
$$
where $D\hat H(x, p)$ is the Fréchet derivative of $\hat H$ at $(x, p)$, so $D\hat H(x, p)(p, 0) = D_xH(x, p) \cdot p$ when $\hat H$ is differentiable at $(x, p)$.

The Hamiltonian is **coercive in the sense of Bernstein** if for every $N \in \mathbb{R}$ there is $R \ge 0$ with
$$
N \le \Phi(x, p) \qquad \text{for all } x \in \mathbb{R}^n \text{ and all } p \text{ with } \lvert p \rvert \ge R,
$$
that is, $\lim_{\lvert p \rvert \to \infty} \inf_{x} \Phi(x, p) = +\infty$.

## Why it matters

It is the third line of the book's hypotheses on $H$ for the viscous equations. In Bernstein's method it makes the maximum of $\tfrac12\lvert Du \rvert^2$ bounded independently of $\varepsilon$: [[Viscous-HJ-Bernstein-Gradient-Bound]] (Theorem 1.25), [[Static-Vanishing-Viscosity]] (Corollary 1.28), [[Static-Viscous-Rate]] (Theorem 1.42).

## Behaviour

For $H$ independent of $x$ and differentiable, $\Phi = \tfrac12 H(p)^2$ (`hjPhi_pdep`), and the coercivity is $\lvert H(p) \rvert \to \infty$ as $\lvert p \rvert \to \infty$ (`isCoercivePhi_pdep`); so $H(p) = \lvert p \rvert^2$ is coercive and $H = 0$ is not. Where $\hat H$ is not differentiable, Mathlib's derivative is $0$ and $\Phi = \tfrac12 H^2$, a junk value; every statement that uses the definition also assumes [[Bounded-Hamiltonian]] with $k = 3$, so $\hat H$ is $C^3$ and the derivative is the true one.

## Fidelity

In Lean, $\Phi$ is `hjPhi H x p` and the coercivity is `IsCoercivePhi H`. Tran (2021), the third line of `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290) and of `con:H-static` (line 1427): $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} \bigl(\tfrac12 H(x, p)^2 + D_xH(x, p) \cdot p\bigr) = +\infty$. The Lean writes the limit with quantifiers, as above, which is equivalent; $D_xH(x, p) \cdot p$ is the derivative of $\hat H$ in the direction $(p, 0)$. Both definitions were moved unchanged, `hjPhi` from `PDEBase.Parabolic.ViscousHJBernsteinInequality` and `IsCoercivePhi` from `PDEBase.Parabolic.ViscousHJBernstein`, to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.hjPhi`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.hjPhi {n : ℕ} (H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ)
  (x p : PDEBase.Parabolic.Eucl n) : ℝ
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
<!-- generated:end -->
