---
type: "theorem"
title: "Pointwise Hopf–Cole equivalence for quadratic Hamilton–Jacobi equations"
summary: "Under u = -log w, a quadratic Hamilton–Jacobi equation with drift and zeroth-order term is pointwise equivalent to a linear parabolic equation for w."
tags: ["pde", "hamilton-jacobi", "hopf-cole"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopf_cole_iff"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfCole"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $w : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, let $x, b \in \mathbb{R}^d$, and let $t, w_t, c \in \mathbb{R}$. Assume that $w(x, t) > 0$, that the spatial slice $y \mapsto w(y, t)$ is twice continuously differentiable at $x$, and that the time slice $s \mapsto w(x, s)$ has derivative $w_t$ at $t$. Set $u(y, s) := -\ln w(y, s)$. Then the time slice $s \mapsto u(x, s)$ has derivative $u_t := -w_t / w(x, t)$ at $t$, and the quadratic Hamilton–Jacobi equation at $(x, t)$,
$$
u_t + \lVert \nabla_x u(x, t) \rVert^2 + \langle b, \nabla_x u(x, t) \rangle + c = \Delta_x u(x, t),
$$
holds if and only if the linear parabolic equation at $(x, t)$,
$$
w_t + \langle b, \nabla_x w(x, t) \rangle - c \, w(x, t) = \Delta_x w(x, t),
$$
holds.

## Why it matters

The Hopf–Cole transformation linearizes viscous Hamilton–Jacobi equations with quadratic Hamiltonian into linear heat or advection–diffusion equations. This pointwise equivalence is the general algebraic bridge used to deduce [[Hopf-Cole-Fokker-Planck-Equivalence]] and to transfer maximum-principle and regularity estimates between linear parabolic and quadratic Hamilton–Jacobi equations.

## Proof idea

By the one-dimensional chain rule and $w(x, t) > 0$, $s \mapsto -\ln w(x, s)$ has derivative $-w_t / w(x, t)$ at $t$. By [[Laplacian-Neg-Log]] applied to the spatial slice $y \mapsto w(y, t)$, $\nabla_x u(x, t) = -w(x, t)^{-1} \nabla_x w(x, t)$ and $\Delta_x u(x, t) = -\Delta_x w(x, t) / w(x, t) + \lVert \nabla_x u(x, t) \rVert^2$. Substituting these into the Hamilton–Jacobi equation cancels $\lVert \nabla_x u(x, t) \rVert^2$, and multiplying through by $-w(x, t) \neq 0$ yields the equivalent linear equation.

## Fidelity

This formalizes the general pointwise Hopf–Cole equivalence underlying Theorem 5.14 in Gomes, Pimentel, and Voskanyan (2016), Section 5.5, printed p. 58. In the source, Theorem 5.14 establishes a priori bounds for positive solutions of the Fokker–Planck equation on $\mathbb{T}^d \times [0, T]$ by applying the transformation $w = -\ln m$ with time reversal; here `hopf_cole_iff` isolates the direct pointwise equivalence at $(x, t) \in \mathbb{R}^d \times \mathbb{R}$ for arbitrary fixed parameters $b \in \mathbb{R}^d$ and $c \in \mathbb{R}$ (with $b = 0, c = 0$ giving $u_t + \lVert \nabla_x u \rVert^2 = \Delta_x u \iff w_t = \Delta_x w$). Regularity is assumed separately on the spatial slice at fixed $t$ (`ContDiffAt ℝ 2`) and on the temporal slice at fixed $x$ (`HasDerivAt`), which is weaker than joint spacetime smoothness while remaining sufficient for a pointwise identity.

Vacuity check: `0 < w (x, t)` prevents division by zero in $-w_t / w(x, t)$ and ensures $w$ is positive near $x$ (at fixed $t$, by continuity from `hw_x`) and near $t$ (at fixed $x$, by continuity from `hw_t`). Therefore `gradient` and `Δ` of both $y \mapsto w(y, t)$ and $y \mapsto -\ln w(y, t)$ at $x$ are genuine derivatives, and the first conjunct proves `HasDerivAt` for the time derivative of $u$. The hypotheses are satisfiable (e.g., $w \equiv 1$, $w_t = 0$). No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfCole`

**Lean:** `PDEBase.HamiltonJacobi.hopf_cole_iff`, in `PDEBase.HamiltonJacobi.HopfCole`

```lean
PDEBase.HamiltonJacobi.hopf_cole_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {x : EuclideanSpace ℝ (Fin d)} {t wt : ℝ} {b : EuclideanSpace ℝ (Fin d)} {c : ℝ}
  (hpos : 0 < w (x, t)) (hw_x : ContDiffAt ℝ 2 (fun y => w (y, t)) x)
  (hw_t : HasDerivAt (fun s => w (x, s)) wt t) :
  HasDerivAt (fun s => -Real.log (w (x, s))) (-wt / w (x, t)) t ∧
    (-wt / w (x, t) + ‖gradient (fun y => -Real.log (w (y, t))) x‖ ^ 2 +
            inner ℝ b (gradient (fun y => -Real.log (w (y, t))) x) +
          c =
        Laplacian.laplacian (fun y => -Real.log (w (y, t))) x ↔
      wt + inner ℝ b (gradient (fun y => w (y, t)) x) - c * w (x, t) =
        Laplacian.laplacian (fun y => w (y, t)) x)
```

**Proof record:** [[Hopf-Cole-Pointwise-Equivalence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
