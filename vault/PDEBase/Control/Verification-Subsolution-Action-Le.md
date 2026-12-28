---
type: "theorem"
title: "Subsolution lower bound in the verification theorem"
summary: "A classical subsolution of the backward Hamilton–Jacobi equation bounds the Bolza action functional from below along every C¹ trajectory with continuous control."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.verification_subsolution_action_le"]
challenge: "Challenges.PDEBase.Control.Verification"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $t_0, T \in \mathbb{R}$ with $t_0 < T$. Let
$L, H : \mathbb{R}^d \to \mathbb{R}^d \to \mathbb{R} \to \mathbb{R}$,
$u_T : \mathbb{R}^d \to \mathbb{R}$, and $u : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$.
Assume that $(x, v, s) \mapsto L(x, v, s)$ is continuous on
$\mathbb{R}^d \times \mathbb{R}^d \times [t_0, T]$, and that
$$
-\langle p, v \rangle - L(x, v, s) \le H(x, p, s)
\qquad (x, p, v \in \mathbb{R}^d,\ s \in [t_0, T]).
$$
Assume further that $u$ is continuously differentiable on $\mathbb{R}^d \times [t_0, T]$,
satisfies the backward Hamilton–Jacobi subsolution inequality
$$
-\partial_t u(x, s) + H\bigl(x, \nabla_x u(x, s), s\bigr) \le 0
\qquad (x \in \mathbb{R}^d,\ s \in [t_0, T]),
$$
where $\partial_t u(x, s)$ denotes the derivative of $r \mapsto u(x, r)$ within $[t_0, T]$,
and satisfies the terminal inequality $u(x, T) \le u_T(x)$ for all $x \in \mathbb{R}^d$.

Then for every $x_0 \in \mathbb{R}^d$, every $t \in [t_0, T]$, and all functions
$x, v : \mathbb{R} \to \mathbb{R}^d$ such that $x(t) = x_0$, $v$ is continuous on $[t, T]$, and
$x$ has derivative $v(s)$ within $[t, T]$ at every $s \in [t, T]$,
$$
u(x_0, t) \le \int_t^T L(x(s), v(s), s)\,ds + u_T(x(T)).
$$

## Why it matters

This is the lower-bound half of [[Verification-Theorem]], isolated in classical subsolution form so that it requires neither attainment in the Legendre transform nor differentiability of $H$ in the momentum variable. It shows that any classical subsolution of the Hamilton–Jacobi equation lies below the optimal control value function.

## Proof idea

By the chain rule on $\mathbb{R}^d \times [t_0, T]$ along $s \mapsto (x(s), s)$, the composite $r \mapsto u(x(r), r)$ has continuous derivative $\langle \nabla_x u(x(s), s), v(s) \rangle + \partial_t u(x(s), s)$ on $[t, T]$. Combining the Fenchel–Young upper bound with the Hamilton–Jacobi subsolution inequality gives $-L(x(s), v(s), s) \le \langle \nabla_x u(x(s), s), v(s) \rangle + \partial_t u(x(s), s)$ pointwise on $[t, T]$. Integrating from $t$ to $T$ by monotonicity of the interval integral and applying the fundamental theorem of calculus together with $x(t) = x_0$ and $u(x(T), T) \le u_T(x(T))$ yields the inequality.

## Fidelity

This isolates the lower-bound step in the proof of Theorem 1.1 in Gomes, Pimentel, and Voskanyan (2016), Section 1.1.1, equations (1.13)–(1.14), printed p. 11. In the source, the inequality is proved inside Theorem 1.1 for an exact solution of the Hamilton–Jacobi equation and for $L^\infty$ controls (introduced heuristically on p. 10), while applying the classical chain rule and fundamental theorem of calculus pointwise along the trajectory. Here the inequality is stated as a standalone result for classical subsolutions (`≤ 0` and $u(x, T) \le u_T(x)$), with explicit $t_0 < T$, joint continuity of $L$ on $\mathbb{R}^d \times \mathbb{R}^d \times [t_0, T]$, and admissible controls restricted to continuous functions $v$ on $[t, T]$ with $C^1$ trajectories $x$ on $[t, T]$.

Vacuity check: $t_0 < T$ gives `UniqueDiffOn ℝ (Set.Icc t₀ T)`, so together with `ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T)` both the within-derivative `derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s` and the spatial gradient `gradient (fun y => u (y, s)) x` are genuine derivatives everywhere on $\mathbb{R}^d \times [t_0, T]$. Continuity of $x$ (from `HasDerivWithinAt`), continuity of $v$, and joint continuity of $L$ guarantee that $s \mapsto L(x(s), v(s), s)$ is continuous on $[t, T]$ and genuinely `IntervalIntegrable`, so the integral cannot degenerate to a junk zero. When $t = T$, `[t, T]` is a singleton so `HasDerivWithinAt` is vacuous, which is harmless because the integral is $0$ and the conclusion reduces to $u(x_0, T) \le u_T(x_0)$. The hypotheses are satisfiable (for example, $L = H = u = u_T = 0$, $t_0 = 0$, $T = 1$, $x(s) = x_0$, $v(s) = 0$). No project definitions appear in the Lean signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.Verification`

**Lean:** `PDEBase.Control.verification_subsolution_action_le`, in `PDEBase.Control.Verification`

```lean
PDEBase.Control.verification_subsolution_action_le {d : ℕ}
  {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {uT : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {t₀ T : ℝ}
  (ht₀T : t₀ < T)
  (hL_cont : ContinuousOn (fun q => L q.1 q.2.1 q.2.2) (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
  (hH_le :
    ∀ (x p v : EuclideanSpace ℝ (Fin d)), ∀ s ∈ Set.Icc t₀ T, -inner ℝ p v - L x v s ≤ H x p s)
  (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
  (hu_sub :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ s ∈ Set.Icc t₀ T,
        -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s + H x (gradient (fun y => u (y, s)) x) s ≤
          0)
  (hu_term : ∀ (x : EuclideanSpace ℝ (Fin d)), u (x, T) ≤ uT x) {x₀ : EuclideanSpace ℝ (Fin d)}
  {t : ℝ} (ht : t ∈ Set.Icc t₀ T) {x v : ℝ → EuclideanSpace ℝ (Fin d)} (hx_init : x t = x₀)
  (hv_cont : ContinuousOn v (Set.Icc t T))
  (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
  u (x₀, t) ≤ (∫ (s : ℝ) in t..T, L (x s) (v s) s) + uT (x T)
```

**Proof record:** [[Verification-Subsolution-Action-Le.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
