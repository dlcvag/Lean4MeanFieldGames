---
type: "theorem"
title: "Euler–Lagrange equations"
summary: "A twice continuously differentiable minimizer of a C² action functional with fixed endpoints satisfies the Euler–Lagrange system on the open interval."
tags: ["pde", "control", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.Control.euler_lagrange_equations"]
challenge: "Challenges.PDEBase.Control.EulerLagrange"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ and let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, written $L(v, q)$, be twice continuously differentiable. Let $t > 0$, and let $x : \mathbb{R} \to \mathbb{R}^n$ be twice continuously differentiable on $[0, t]$. Suppose $x$ minimizes the action functional
$$
I[w] = \int_0^t L(\dot{w}(s), w(s))\,ds
$$
among all curves $w : \mathbb{R} \to \mathbb{R}^n$ that are twice continuously differentiable on $[0, t]$ with $w(0) = x(0)$ and $w(t) = x(t)$, where $\dot{w}$ denotes the derivative of $w$ within $[0, t]$. Then for every $s \in (0, t)$, the momentum map $r \mapsto D_v L(\dot{x}(r), x(r))$ is differentiable at $s$ and satisfies the Euler–Lagrange system
$$
-\frac{d}{ds}\bigl(D_v L(\dot{x}(s), x(s))\bigr) + D_q L(\dot{x}(s), x(s)) = 0.
$$

## Why it matters

The Euler–Lagrange system is the first-order necessary condition for minimizers of classical action functionals. It links variational calculus to Hamiltonian dynamics via [[Hamiltons-ODE]] and underpins the optimal-control and characteristics theory for Hamilton–Jacobi equations and first-order mean-field games.

## Proof idea

Perturb $x$ by $x + r y$ for any $C^2$ test curve $y : \mathbb{R} \to \mathbb{R}^n$ vanishing at $0$ and $t$. Differentiating $r \mapsto I[x + r y]$ at $r = 0$ under the integral sign gives the vanishing first variation. Testing with $y(s) = g(s) v_0$ for smooth compactly supported $g$ on $(0, t)$ and $v_0 \in \mathbb{R}^n$, integrating the velocity term by parts, and applying the fundamental lemma of the calculus of variations yields the pointwise Euler–Lagrange equation on $(0, t)$.

## Fidelity

This corresponds to Evans, *Partial Differential Equations*, second edition, Section 3.3.1, Theorem 1, printed p. 116.

Differences from the source:
- Evans assumes $L$ is smooth ($C^\infty$) on $\mathbb{R}^n \times \mathbb{R}^n$; Lean weakens this to `ContDiff ℝ 2 L`, which is strictly more general and gives the $C^1$ regularity of the partial gradients needed for the proof.
- Evans writes the conclusion for $0 \le s \le t$; Lean states it for $s \in (0, t)$ (`Set.Ioo 0 t`), because Mathlib's `deriv` is the two-sided derivative on $\mathbb{R}$ and `x` is only assumed `ContDiffOn ℝ 2` on $[0, t]$.
- Evans works in $\mathbb{R}^n$ with $n \ge 1$ implicitly; Lean quantifies over `n : ℕ`, allowing $n = 0$ (where the conclusion holds trivially).
- Evans fixes endpoints $w(0) = y$, $w(t) = x_1$ and assumes $x$ belongs to the admissible class; Lean equivalently writes $w(0) = x(0)$ and $w(t) = x(t)$.

Vacuity check:
- The hypotheses are satisfiable (for example, $L(v, q) = \tfrac{1}{2}\Vert v\Vert^2$, $t = 1$, $x \equiv 0$).
- Because `ht : 0 < t` and `ContDiffOn ℝ 2 w (Set.Icc 0 t)`, `Set.Icc 0 t` has unique derivatives, `derivWithin w (Set.Icc 0 t)` is a genuine continuous derivative on $[0, t]$, and `s ↦ L (derivWithin w (Set.Icc 0 t) s, w s)` is continuous on $[0, t]$, so neither action integral is a default value for a non-integrable function.
- Because `L` is `ContDiff ℝ 2`, both partial gradients `gradient (fun v => L (v, q))` and `gradient (fun q => L (v, q))` are genuine everywhere.
- On `(0, t)`, `Set.Icc 0 t` is a neighborhood of each `s`, so `deriv x s` is genuine, and the conclusion explicitly asserts `DifferentiableAt ℝ (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s`, so the outer `deriv` is never a default value.
- No project definitions appear in the Lean signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrange`

**Lean:** `PDEBase.Control.euler_lagrange_equations`, in `PDEBase.Control.EulerLagrange`

```lean
PDEBase.Control.euler_lagrange_equations {n : ℕ}
  {L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hL : ContDiff ℝ 2 L) {t : ℝ}
  (ht : 0 < t) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
  (hx_min :
    ∀ (w : ℝ → EuclideanSpace ℝ (Fin n)),
      ContDiffOn ℝ 2 w (Set.Icc 0 t) →
        w 0 = x 0 →
          w t = x t →
            ∫ (s : ℝ) in 0..t, L (derivWithin x (Set.Icc 0 t) s, x s) ≤
              ∫ (s : ℝ) in 0..t, L (derivWithin w (Set.Icc 0 t) s, w s))
  (s : ℝ) :
  s ∈ Set.Ioo 0 t →
    DifferentiableAt ℝ (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s ∧
      -deriv (fun r => gradient (fun v => L (v, x r)) (deriv x r)) s +
          gradient (fun q => L (deriv x s, q)) (x s) =
        0
```

**Proof record:** [[Euler-Lagrange-Equations.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
