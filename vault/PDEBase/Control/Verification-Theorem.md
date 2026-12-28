---
type: "theorem"
title: "Classical verification theorem for deterministic optimal control"
summary: "A C¹ solution of the backward Hamilton–Jacobi equation equals the value function, and any C¹ trajectory satisfying the feedback law is optimal."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.verification_theorem"]
challenge: "Challenges.PDEBase.Control.Verification"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $t_0, T \in \mathbb{R}$ with $t_0 < T$. Let
$L, H : \mathbb{R}^d \to \mathbb{R}^d \to \mathbb{R} \to \mathbb{R}$,
$u_T : \mathbb{R}^d \to \mathbb{R}$, and $u : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$.
Assume that $(x, v, s) \mapsto L(x, v, s)$ is continuous on
$\mathbb{R}^d \times \mathbb{R}^d \times [t_0, T]$, and that for all $x, p \in \mathbb{R}^d$
and all $s \in [t_0, T]$, the inequality
$-\langle p, v \rangle - L(x, v, s) \le H(x, p, s)$ holds for every $v \in \mathbb{R}^d$,
there exists $v \in \mathbb{R}^d$ attaining $-\langle p, v \rangle - L(x, v, s) = H(x, p, s)$,
and the map $q \mapsto H(x, q, s)$ is differentiable at $p$.
Assume further that $u$ is continuously differentiable on $\mathbb{R}^d \times [t_0, T]$,
solves the backward Hamilton–Jacobi equation
$$
-\partial_t u(x, s) + H\bigl(x, \nabla_x u(x, s), s\bigr) = 0
\qquad (x \in \mathbb{R}^d,\ s \in [t_0, T]),
$$
where $\partial_t u(x, s)$ denotes the derivative of $r \mapsto u(x, r)$ within $[t_0, T]$,
and satisfies the terminal condition $u(x, T) = u_T(x)$ for all $x \in \mathbb{R}^d$.

Let $x_0 \in \mathbb{R}^d$ and $t \in [t_0, T]$, and let $x^*, v^* : \mathbb{R} \to \mathbb{R}^d$
satisfy $x^*(t) = x_0$, $v^*$ is continuous on $[t, T]$, $x^*$ has derivative $v^*(s)$ within
$[t, T]$ at every $s \in [t, T]$, and
$$
v^*(s) = -\nabla_p H\bigl(x^*(s), \nabla_x u(x^*(s), s), s\bigr)
\qquad (s \in [t, T]).
$$
Write $\mathcal{J}(x_0, t)$ for the set of all real numbers
$$
J = \int_t^T L(x(s), v(s), s)\,ds + u_T(x(T))
$$
as $(x, v)$ ranges over pairs of functions $\mathbb{R} \to \mathbb{R}^d$ with $x(t) = x_0$,
$v$ continuous on $[t, T]$, and $x$ having derivative $v(s)$ within $[t, T]$ at every
$s \in [t, T]$. Then:
- $u(x_0, t) = \int_t^T L(x^*(s), v^*(s), s)\,ds + u_T(x^*(T))$;
- for every admissible pair $(x, v)$ as above, $\int_t^T L(x^*(s), v^*(s), s)\,ds + u_T(x^*(T)) \le \int_t^T L(x(s), v(s), s)\,ds + u_T(x(T))$;
- $u(x_0, t)$ is the least element of $\mathcal{J}(x_0, t)$;
- $u(x_0, t) = \inf \mathcal{J}(x_0, t)$.

## Why it matters

The verification theorem is the foundational link between first-order Hamilton–Jacobi PDEs and deterministic optimal control: it certifies that a smooth solution of the backward Hamilton–Jacobi equation is the optimal value function and that the gradient feedback law produces an optimal control. In mean-field games, it characterizes each agent's best response to the population distribution.

## Proof idea

Along the feedback pair $(x^*, v^*)$, [[Legendre-Maximizer-Eq-Neg-Gradient]] applied pointwise at $p = \nabla_x u(x^*(s), s)$ turns the feedback law into $L(x^*(s), v^*(s), s) = \langle \nabla_x u(x^*(s), s), -v^*(s) \rangle - H(x^*(s), \nabla_x u(x^*(s), s), s)$. Substituting the Hamilton–Jacobi equation gives $\langle \nabla_x u(x^*(s), s), v^*(s) \rangle + \partial_t u(x^*(s), s) = -L(x^*(s), v^*(s), s)$ on $[t, T]$. Integrating from $t$ to $T$ via the chain rule and fundamental theorem of calculus together with $x^*(t) = x_0$ and $u(x^*(T), T) = u_T(x^*(T))$ proves equality of $u(x_0, t)$ with the cost of $(x^*, v^*)$. Combining this equality with [[Verification-Subsolution-Action-Le]] proves optimality of $(x^*, v^*)$, that $u(x_0, t)$ is the least element of $\mathcal{J}(x_0, t)$, and hence that $u(x_0, t) = \inf \mathcal{J}(x_0, t)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Section 1.1.1, Theorem 1.1 (*Verification Theorem*), printed p. 11. In the source, the optimal control problem is formulated on p. 10 over $L^\infty$ controls while the proof on p. 11 uses the classical chain rule and fundamental theorem of calculus pointwise along trajectories (eq. (1.13)). Here the admissible class is taken to be continuous controls $v$ on $[t, T]$ with $C^1$ trajectories $x$ on $[t, T]$, with explicit $t_0 < T$, joint continuity of $L$ on $\mathbb{R}^d \times \mathbb{R}^d \times [t_0, T]$, and the Legendre relation expressed via pointwise upper bound, attainment, and momentum differentiability of $H$ rather than `sSup`. As in the source, existence of a solution $(x^*, v^*)$ to the feedback ODE is assumed rather than proved. The conclusion states all four forms together: equality with the feedback cost, optimality of $(x^*, v^*)$, `IsLeast`, and the `sInf` identity.

Vacuity check: `ht₀T : t₀ < T`, `hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T)`, and `hH_diff` ensure that `derivWithin`, the spatial gradient of $u$, and the momentum gradient of $H$ are all genuine derivatives rather than junk zeros. Joint continuity of $L$ with continuity of $x, v$ (and $x^*, v^*$) ensures every interval integral is genuinely `IntervalIntegrable`. Proving `IsLeast` alongside `u (x₀, t) = sInf ...` guarantees that the admissible cost set is nonempty (witnessed by $(x^*, v^*)$) and bounded below (by $u(x_0, t)$), so `sInf` cannot return a default zero. The hypotheses are satisfiable (for instance, $L(x, v, s) = \tfrac{1}{2}\Vert v \Vert^2$, $H(x, p, s) = \tfrac{1}{2}\Vert p \Vert^2$, $u = 0$, $u_T = 0$, $x^*(s) = x_0$, $v^*(s) = 0$). No project definitions appear in the Lean signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.Verification`

**Lean:** `PDEBase.Control.verification_theorem`, in `PDEBase.Control.Verification`

```lean
PDEBase.Control.verification_theorem {d : ℕ}
  {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {uT : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {t₀ T : ℝ}
  (ht₀T : t₀ < T)
  (hL_cont : ContinuousOn (fun q => L q.1 q.2.1 q.2.2) (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
  (hH_le :
    ∀ (x p v : EuclideanSpace ℝ (Fin d)), ∀ s ∈ Set.Icc t₀ T, -inner ℝ p v - L x v s ≤ H x p s)
  (hH_att :
    ∀ (x p : EuclideanSpace ℝ (Fin d)), ∀ s ∈ Set.Icc t₀ T, ∃ v, -inner ℝ p v - L x v s = H x p s)
  (hH_diff :
    ∀ (x p : EuclideanSpace ℝ (Fin d)), ∀ s ∈ Set.Icc t₀ T, DifferentiableAt ℝ (fun q => H x q s) p)
  (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
  (hu_hj :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      ∀ s ∈ Set.Icc t₀ T,
        -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s + H x (gradient (fun y => u (y, s)) x) s =
          0)
  (hu_term : ∀ (x : EuclideanSpace ℝ (Fin d)), u (x, T) = uT x) {x₀ : EuclideanSpace ℝ (Fin d)}
  {t : ℝ} (ht : t ∈ Set.Icc t₀ T) {xStar vStar : ℝ → EuclideanSpace ℝ (Fin d)}
  (hxStar_init : xStar t = x₀) (hvStar_cont : ContinuousOn vStar (Set.Icc t T))
  (hxStar_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt xStar (vStar s) (Set.Icc t T) s)
  (hvStar_fb :
    ∀ s ∈ Set.Icc t T,
      vStar s = -gradient (fun q => H (xStar s) q s) (gradient (fun y => u (y, s)) (xStar s))) :
  u (x₀, t) = (∫ (s : ℝ) in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ∧
    (∀ (x v : ℝ → EuclideanSpace ℝ (Fin d)),
        x t = x₀ →
          ContinuousOn v (Set.Icc t T) →
            (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) →
              (∫ (s : ℝ) in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ≤
                (∫ (s : ℝ) in t..T, L (x s) (v s) s) + uT (x T)) ∧
      IsLeast
          {J |
            ∃ x v,
              x t = x₀ ∧
                ContinuousOn v (Set.Icc t T) ∧
                  (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
                    J = (∫ (s : ℝ) in t..T, L (x s) (v s) s) + uT (x T)}
          (u (x₀, t)) ∧
        u (x₀, t) =
          sInf
            {J |
              ∃ x v,
                x t = x₀ ∧
                  ContinuousOn v (Set.Icc t T) ∧
                    (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
                      J = (∫ (s : ℝ) in t..T, L (x s) (v s) s) + uT (x T)}
```

**Proof record:** [[Verification-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
