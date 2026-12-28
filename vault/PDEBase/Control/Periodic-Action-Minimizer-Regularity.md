---
type: "theorem"
title: "Regularity of minimizing paths"
summary: "A minimizer with a periodic initial cost is an action minimizer, and an action minimizer of a periodic Tonelli Lagrangian is C^2, solves the Euler-Lagrange equation and Hamilton's system, and conserves energy."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.minimizer_regularity", "PDEBase.Control.isActionMinimizer_of_initialCost"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]], $T > 0$, $x_0, x_1 \in \mathbb{R}^n$, let $g : \mathbb{R}^n \to \mathbb{R}$ be $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]), and let $\omega \in L^2(0, T)$ have path $\gamma$ from $x_0$ ([[Velocity-Path]]) with $\gamma(T) = x_1$. If $\omega$ minimizes $A_T(x, \omega') + g(x)$ among all $x$ and all $\omega' \in L^2(0, T)$ whose path from $x$ ends at $x_1$ ([[Periodic-Lagrangian-Action]]), then $\omega$ is an [[Action-Minimizer]] from $x_0$.

Let now $\omega$ be any [[Action-Minimizer]] from $x_0$ with path $\gamma$. Let $H$ be the Hamiltonian of [[Tonelli-Legendre-Hamiltonian]] and $D_x$, $D_v$ the gradients of [[Lagrangian-Gradients]]. Then there is $P : \mathbb{R} \to \mathbb{R}^n$ such that:

1. $\gamma$ is $C^2$ on $[0, T]$, and $\omega = \gamma'$ almost everywhere on $(0, T]$;
2. $P$ is $C^1$ on $[0, T]$, and $P(t) = D_v L(\gamma(t), \gamma'(t))$ for $t \in [0, T]$;
3. the Euler–Lagrange equation $P'(t) = D_x L(\gamma(t), \gamma'(t))$ holds for $t \in [0, T]$;
4. Hamilton's system $\gamma'(t) = D_p H(\gamma(t), P(t))$, $P'(t) = -D_x H(\gamma(t), P(t))$ holds for $t \in [0, T]$;
5. the energy $H(\gamma(t), P(t))$ is the same for all $t \in [0, T]$.

Derivatives at $0$ and $T$ are one-sided, within $[0, T]$.

## Why it matters

Minimizing paths are classical solutions of the Euler–Lagrange and Hamilton equations, the characteristics of the Hamilton–Jacobi equation. Conservation of energy bounds their speed, which Chapter 7 uses (Lemma 7.2).

## Proof idea

For the first part, a competitor $\omega'$ from $x_0$ whose path ends at $x_1 + k$, $k \in \mathbb{Z}^n$, has a path from $x_0 - k$ ending at $x_1$, with the same action, since $L$ is periodic in $y$, and $g(x_0 - k) = g(x_0)$; so the minimality with initial cost compares $\omega$ with it. The action integrand of $\omega$ is integrable, since $L$ grows at most quadratically. For the second, an inner variation (a reparametrization of time) shows that $D_v L(\gamma, \omega) \cdot \omega - L(\gamma, \omega)$ is almost everywhere constant, so $\omega$ is essentially bounded. Then the outer variation $\omega + \varepsilon \phi'$ and the du Bois-Reymond lemma give a continuous momentum $P$ with $D_v L(\gamma, \omega) = P$ almost everywhere and $P(t) = P(t_0) + \int_{t_0}^t D_x L(\gamma, \omega)$. The Tonelli condition makes $D_v L(y, \cdot)$ invertible with $C^1$ inverse, so $\omega$ agrees a.e. with a continuous function; bootstrapping gives $\gamma \in C^1$, $P \in C^1$, then $\gamma \in C^2$. Hamilton's equations follow from $D_p H = v$ and $D_x H = -D_x L$, and the energy is constant since its derivative vanishes.

## Fidelity

Tran (2021), Theorem D.6, `appendix-minimizers.tex`, lines 210–214 (label `thm: regularity of minimizing paths`), with the sketch of proof at lines 217–241; also `chapter-weakkam.tex`, lines 121–142.

Differences:

- The book's theorem is for minimizers of the problem with initial cost of Theorem D.1, with $g$ on the torus. The Lean proves it for every minimizer in the sense of Definition 7.1 ([[Action-Minimizer]]: compared with every path ending at the same point of the torus), which is stronger, and the first part shows that a minimizer with a periodic initial cost is one. The first part assumes what the book assumes throughout Appendix D: $L$ is a periodic Tonelli Lagrangian, $T > 0$ and $g$ is periodic. The book gives only a sketch; the Lean proves it in full.
- The book's conclusion is $\gamma \in C^2([0, T])$, with the Euler–Lagrange equation, Hamilton's system and conservation of energy in the sketch; the Lean states all of them.
- Paths are in $\mathbb{R}^n$, lifts of the torus paths, with $L^2$ velocities (see [[Velocity-Path]]). $H$ is defined through the inverse of $D_v L$; under the Tonelli condition it is the Legendre transform of $L$ in $v$ ([[Tonelli-Legendre-Hamiltonian]]). $D_p H$ is written $D_v H$ in the Lean, the gradient in the second variable.
- The derivatives of $\gamma$ and $P$ are Mathlib's `derivWithin` on $[0, T]$; they are true one-sided derivatives at the endpoints, since part 1 and 2 give the differentiability.

Vacuity check: satisfiable ($L = \frac12|v|^2$, $\omega$ constant, $P = \omega$, $H(y, p) = \frac12|p|^2$). The gradients are of $C^1$ functions, and the derivatives within $[0, T]$ are of $C^1$ functions on an interval with $T > 0$, so no junk value arises.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.minimizer_regularity`, in `PDEBase.Control.MinimizerRegularity`

```lean
PDEBase.Control.minimizer_regularity {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin n)}
  {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hmin : PDEBase.Control.IsActionMinimizer L T x₀ ω) :
  have γ := PDEBase.Control.path x₀ 0 ω;
  have H := PDEBase.Control.hamOfTonelli L;
  ∃ P,
    ContDiffOn ℝ 2 γ (Set.Icc 0 T) ∧
      (∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioc 0 T),
          ω t = derivWithin γ (Set.Icc 0 T) t) ∧
        ContDiffOn ℝ 1 P (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Icc 0 T, P t = PDEBase.Control.DvL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
            (∀ t ∈ Set.Icc 0 T,
                derivWithin P (Set.Icc 0 T) t =
                  PDEBase.Control.DxL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
              (∀ t ∈ Set.Icc 0 T,
                  derivWithin γ (Set.Icc 0 T) t = PDEBase.Control.DvL H (γ t) (P t) ∧
                    derivWithin P (Set.Icc 0 T) t = -PDEBase.Control.DxL H (γ t) (P t)) ∧
                ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, H (γ t₁) (P t₁) = H (γ t₂) (P t₂)
```

**Proof record:** [[Periodic-Action-Minimizer-Regularity.proof]]

## Lean dependencies

- [[Action-Minimizer]]
- [[Lagrangian-Gradients]]
- [[Periodic-Lagrangian-Action]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Velocity-Path]]
<!-- generated:end -->
