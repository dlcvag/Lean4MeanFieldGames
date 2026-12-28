---
type: "theorem"
title: "Touching a differentiable continuous function by C1 functions on an open set"
summary: "If u is continuous on an open set and differentiable at a point, there are C1 functions touching u strictly from above and strictly from below at that point, and their gradients there equal the gradient of u."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above_of_isOpen", "PDEBase.HamiltonJacobi.exists_contDiff_one_touching_strict_of_isOpen"]
challenge: "Challenges.PDEBase.HamiltonJacobi.TouchingOpen"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^n$ be open, let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous on $\Omega$, and let $x_0 \in \Omega$ be a point where $u$ is differentiable. Then there are $C^1$ functions $\varphi, \psi : \mathbb{R}^n \to \mathbb{R}$ with $\varphi(x_0) = u(x_0) = \psi(x_0)$, with $\varphi < u < \psi$ on a punctured neighbourhood of $x_0$, and with $\nabla\varphi(x_0) = \nabla u(x_0) = \nabla\psi(x_0)$.

## Why it matters

It is the touching lemma behind consistency of viscosity solutions at points of differentiability ([[Viscosity-Solution-Consistency]]); the whole-space version is [[Touching-By-C1-Function]].

## Proof idea

Since $u$ is differentiable at $x_0$, $\nabla u(x_0)$ lies in the Fréchet superdifferential of $u$ at $x_0$, so by [[Frechet-Differentials-Touching]] there is a $C^1$ function $\varphi_0$ with $\nabla\varphi_0(x_0) = \nabla u(x_0)$ such that $u - \varphi_0$ has a local maximum at $x_0$. Put $\psi(x) = \varphi_0(x) + (u(x_0) - \varphi_0(x_0)) + \|x - x_0\|^2$: it is $C^1$, agrees with $u$ at $x_0$, has the same gradient there (the quadratic has zero derivative at $x_0$), and the quadratic makes the local maximum of $u - \psi$ strict. Applying this to $-u$ gives the function below.

## Fidelity

1. Tran (2021), Lemma 1.15, `chapter1-HJ.tex`, lines 736–741.
2. Differences from the book:
   - The book takes $\varphi, \psi \in C^1(\Omega)$; the Lean produces $C^1$ functions on all of $\mathbb{R}^n$, which restrict to $C^1(\Omega)$, so the statement is stronger. The function $u$ is a total function $\mathbb{R}^n \to \mathbb{R}$ of which only its restriction to $\Omega$ matters (continuity is assumed on $\Omega$ only).
   - The book says "hence $Du(x_0) = D\varphi(x_0) = D\psi(x_0)$"; the Lean states it as an equality of gradients (`gradient`), the library's identification of the derivative with a vector.
   - The book's statement writes $v$ where $u$ is meant (misprint 2 of `paper_registry/misprints/Tran2021.md`); the reading used is $u$.
   - The strictness is "on a punctured neighbourhood", `∀ᶠ x in 𝓝[≠] x₀`, which is the book's "in a punctured ball".
3. Vacuity check: satisfiable, for example $u(x) = |x|^2$ at $x_0 = 0$ with $\varphi = 0$ and $\psi = 2|x|^2$. `gradient` is the true gradient since $u$ is differentiable at $x_0$ by hypothesis. No division or integral occurs.
4. Misprints: misprint 2 (`v` for `u`), already recorded.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.TouchingOpen`

**Lean:** `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above_of_isOpen`, in `PDEBase.HamiltonJacobi.TouchingOpen`

```lean
PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above_of_isOpen {n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : ContinuousOn u Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
  (hd : DifferentiableAt ℝ u x₀) :
  ∃ ψ,
    ContDiff ℝ 1 ψ ∧
      ψ x₀ = u x₀ ∧
        gradient ψ x₀ = gradient u x₀ ∧
          ∀ᶠ (x : EuclideanSpace ℝ (Fin n)) in nhdsWithin x₀ {x₀}ᶜ, u x < ψ x
```

**Proof record:** [[Touching-By-C1-Function-Open.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
