---
type: "theorem"
title: "Hamilton's ordinary differential equations"
summary: "Under a C¹ Legendre inversion, any C² solution of the Euler–Lagrange equations solves Hamilton's ODE system and conserves the Hamiltonian on the open interval."
tags: ["pde", "control", "hamiltonian-systems"]
aliases: []
lean: ["PDEBase.Control.hamiltons_ode"]
challenge: "Challenges.PDEBase.Control.EulerLagrange"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $L, H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $\mathbf{v} : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$. Assume that $L$ is twice continuously differentiable, $\mathbf{v}$ is continuously differentiable, and for all $p_0, q_0, w \in \mathbb{R}^n$,
$$
p_0 = D_v L(w, q_0) \iff w = \mathbf{v}(p_0, q_0),
$$
and
$$
H(p_0, q_0) = \langle p_0, \mathbf{v}(p_0, q_0) \rangle - L(\mathbf{v}(p_0, q_0), q_0).
$$
Let $t > 0$, and let $x, p : \mathbb{R} \to \mathbb{R}^n$ be such that $x$ is twice continuously differentiable on $[0, t]$ and, for every $s \in (0, t)$, $x$ satisfies the Euler–Lagrange system
$$
-\frac{d}{ds}\bigl(D_v L(\dot{x}(s), x(s))\bigr) + D_q L(\dot{x}(s), x(s)) = 0
$$
and $p(s) = D_v L(\dot{x}(s), x(s))$. Then for every $s \in (0, t)$, the curve $p$ is differentiable at $s$, the partial maps $p' \mapsto H(p', x(s))$ and $q \mapsto H(p(s), q)$ are differentiable at $p(s)$ and $x(s)$ respectively, $(x, p)$ solves Hamilton's ordinary differential equations
$$
\dot{x}(s) = D_p H(p(s), x(s)), \qquad \dot{p}(s) = -D_q H(p(s), x(s)),
$$
and the function $r \mapsto H(p(r), x(r))$ has derivative $0$ at $s$. Moreover, $H(p(s_1), x(s_1)) = H(p(s_2), x(s_2))$ for all $s_1, s_2 \in (0, t)$.

## Why it matters

Hamilton's equations convert the second-order Euler–Lagrange system of [[Euler-Lagrange-Equations]] into a first-order canonical system with conserved energy $H$. They form the characteristic ODEs for first-order Hamilton–Jacobi equations and the trajectory-adjoint equations of deterministic mean-field games.

## Proof idea

Differentiate the Legendre definition $H(p_0, q_0) = \langle p_0, \mathbf{v}(p_0, q_0) \rangle - L(\mathbf{v}(p_0, q_0), q_0)$ using the chain rule and the inversion identity $p_0 = D_v L(\mathbf{v}(p_0, q_0), q_0)$, which cancels the terms involving $D\mathbf{v}$. This gives $D_p H(p_0, q_0) = \mathbf{v}(p_0, q_0)$ and $D_q H(p_0, q_0) = -D_q L(\mathbf{v}(p_0, q_0), q_0)$. Substituting $(p(s), x(s))$ with $\dot{x}(s) = \mathbf{v}(p(s), x(s))$ and the Euler–Lagrange equation gives Hamilton's ODEs; differentiating $r \mapsto H(p(r), x(r))$ then gives $0$, so the fundamental theorem of calculus implies constancy on $(0, t)$.

## Fidelity

This corresponds to Evans, *Partial Differential Equations*, second edition, Section 3.3.1, Theorem 2, printed p. 119 (with the generalized momentum and Legendre inversion defined in equations (8)–(9), p. 118).

Differences from the source:
- Evans assumes $L$ and $\mathbf{v}$ are smooth ($C^\infty$); Lean weakens these to `ContDiff ℝ 2 L` and `ContDiff ℝ 1 v`, which is strictly more general and suffices for the proof.
- Evans states Theorem 2 for $0 \le s \le t$; Lean states the Euler–Lagrange hypothesis, the momentum definition `hp_def`, Hamilton's ODEs, the zero-derivative assertion, and constancy of $s \mapsto H(p(s), x(s))$ on the open interval `(0, t)` (`Set.Ioo 0 t`), because `deriv` is two-sided and `p` is not constrained at the endpoints $0$ and $t$.
- Evans works in $\mathbb{R}^n$ with $n \ge 1$ implicitly; Lean quantifies over `n : ℕ`, allowing $n = 0$ (where the conclusion holds trivially).
- Lean explicitly includes differentiability of `p` and both partial maps of `H` at $(p(s), x(s))$, together with `HasDerivAt (fun r => H (p r, x r)) 0 s` in addition to constancy on `(0, t)`.

Vacuity check:
- The hypotheses are satisfiable (for example, $L(v, q) = \tfrac{1}{2}\Vert v\Vert^2$, $\mathbf{v}(p_0, q_0) = p_0$, $H(p_0, q_0) = \tfrac{1}{2}\Vert p_0\Vert^2$, $t = 1$, $x \equiv 0$, $p \equiv 0$).
- Because `hL : ContDiff ℝ 2 L`, both partial gradients of `L` in `h_inv`, `hx_el`, and `hp_def` are genuine everywhere.
- Because `hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t)` and `s ∈ Set.Ioo 0 t`, `x` is $C^2$ in a neighborhood of `s`, so `deriv x s` and the outer `deriv` in `hx_el` are genuine derivatives.
- The conclusion explicitly certifies `DifferentiableAt ℝ p s`, `DifferentiableAt ℝ (fun p' => H (p', x s)) (p s)`, `DifferentiableAt ℝ (fun q => H (p s, q)) (x s)`, and `HasDerivAt (fun r => H (p r, x r)) 0 s`, ensuring no derivative or gradient in the conclusion is a default value.
- No project definitions appear in the Lean signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrange`

**Lean:** `PDEBase.Control.hamiltons_ode`, in `PDEBase.Control.EulerLagrange`

```lean
PDEBase.Control.hamiltons_ode {n : ℕ}
  {L H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
  {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hL : ContDiff ℝ 2 L) (hv : ContDiff ℝ 1 v)
  (h_inv :
    ∀ (p₀ q₀ w : EuclideanSpace ℝ (Fin n)), p₀ = gradient (fun u => L (u, q₀)) w ↔ w = v (p₀, q₀))
  (hH_def :
    ∀ (p₀ q₀ : EuclideanSpace ℝ (Fin n)), H (p₀, q₀) = inner ℝ p₀ (v (p₀, q₀)) - L (v (p₀, q₀), q₀))
  {t : ℝ} (ht : 0 < t) {x p : ℝ → EuclideanSpace ℝ (Fin n)}
  (hx_reg : ContDiffOn ℝ 2 x (Set.Icc 0 t))
  (hx_el :
    ∀ s ∈ Set.Ioo 0 t,
      -deriv (fun r => gradient (fun w => L (w, x r)) (deriv x r)) s +
          gradient (fun q => L (deriv x s, q)) (x s) =
        0)
  (hp_def : ∀ s ∈ Set.Ioo 0 t, p s = gradient (fun w => L (w, x s)) (deriv x s)) :
  (∀ s ∈ Set.Ioo 0 t,
      DifferentiableAt ℝ p s ∧
        DifferentiableAt ℝ (fun p' => H (p', x s)) (p s) ∧
          DifferentiableAt ℝ (fun q => H (p s, q)) (x s) ∧
            deriv x s = gradient (fun p' => H (p', x s)) (p s) ∧
              deriv p s = -gradient (fun q => H (p s, q)) (x s) ∧
                HasDerivAt (fun r => H (p r, x r)) 0 s) ∧
    ∀ s₁ ∈ Set.Ioo 0 t, ∀ s₂ ∈ Set.Ioo 0 t, H (p s₁, x s₁) = H (p s₂, x s₂)
```

**Proof record:** [[Hamiltons-ODE.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
