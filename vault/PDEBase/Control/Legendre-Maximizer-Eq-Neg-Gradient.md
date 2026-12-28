---
type: "theorem"
title: "Maximizer of the signed Legendre transform"
summary: "If a function majorizes the signed Legendre pairing with a Lagrangian and attains equality at a point where it is differentiable, the maximizer equals minus its gradient."
tags: ["pde", "control", "convex-analysis"]
aliases: []
lean: ["PDEBase.Control.legendre_maximizer_eq_neg_gradient"]
challenge: "Challenges.PDEBase.Control.Verification"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $L, H : \mathbb{R}^d \to \mathbb{R}$ satisfy
$$
-\langle q, v \rangle - L(v) \le H(q)
\qquad (q, v \in \mathbb{R}^d).
$$
Suppose that $p, v^* \in \mathbb{R}^d$ satisfy
$$
-\langle p, v^* \rangle - L(v^*) = H(p)
$$
and that $H$ is differentiable at $p$. Then
$$
v^* = -\nabla H(p)
\qquad\text{and}\qquad
L(-\nabla H(p)) = \langle p, \nabla H(p) \rangle - H(p).
$$

## Why it matters

This identity identifies the optimal feedback velocity in deterministic optimal control and links the Hamiltonian gradient to the Lagrangian along optimal trajectories. It is used directly in the proof of [[Verification-Theorem]].

## Proof idea

Define $\varphi(q) = H(q) + \langle v^*, q \rangle + L(v^*)$. By the Fenchel–Young upper bound and attainment at $(p, v^*)$, $\varphi$ attains a global (hence local) minimum of $0$ at $p$. Since $H$ is differentiable at $p$, $\varphi$ is Fréchet differentiable at $p$ with gradient $\nabla H(p) + v^*$. Fermat's theorem gives $\nabla H(p) + v^* = 0$, so $v^* = -\nabla H(p)$; substituting this into the attainment equality yields $L(-\nabla H(p)) = \langle p, \nabla H(p) \rangle - H(p)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Section 1.1.1, equations (1.7)–(1.8), printed p. 10. In the source, the signed Legendre transform is written with state and time parameters as $\tilde{H}(x, p, t) = \sup_{v \in \mathbb{R}^d} [-p \cdot v - \tilde{L}(x, v, t)]$ (eq. (1.7)), and its unique maximizer is identified as $v^* = -D_p \tilde{H}(x, p, t)$ (eq. (1.8)). Here the $(x, t)$ parameters are suppressed, and the supremum is expressed through the pointwise upper bound $-\langle q, v \rangle - L(v) \le H(q)$ together with attainment at $(p, v^*)$, avoiding conditional `sSup` conventions on $\mathbb{R}$ and not requiring $H$ to equal the supremum at points $q \ne p$. The second identity $L(-\nabla H(p)) = \langle p, \nabla H(p) \rangle - H(p)$ is recorded alongside $v^* = -\nabla H(p)$ for direct use in verification.

Vacuity check: `DifferentiableAt ℝ H p` is explicitly assumed, so `gradient H p` is the genuine Fréchet gradient rather than a junk zero. The hypotheses are satisfiable (for instance, $L(v) = \tfrac{1}{2}\Vert v \Vert^2$, $H(q) = \tfrac{1}{2}\Vert q \Vert^2$, $v^* = -p$), and $d \in \mathbb{N}$ includes $d = 0$. No project definitions appear in the Lean signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.Verification`

**Lean:** `PDEBase.Control.legendre_maximizer_eq_neg_gradient`, in `PDEBase.Control.Verification`

```lean
PDEBase.Control.legendre_maximizer_eq_neg_gradient {d : ℕ} {L H : EuclideanSpace ℝ (Fin d) → ℝ}
  {p vStar : EuclideanSpace ℝ (Fin d)}
  (hH_le : ∀ (q v : EuclideanSpace ℝ (Fin d)), -inner ℝ q v - L v ≤ H q)
  (hH_att : -inner ℝ p vStar - L vStar = H p) (hH_diff : DifferentiableAt ℝ H p) :
  vStar = -gradient H p ∧ L (-gradient H p) = inner ℝ p (gradient H p) - H p
```

**Proof record:** [[Legendre-Maximizer-Eq-Neg-Gradient.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
