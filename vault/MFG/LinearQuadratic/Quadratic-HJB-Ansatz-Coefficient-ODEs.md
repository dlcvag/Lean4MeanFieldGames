---
type: "theorem"
title: "The quadratic ansatz solves the isotropic linear-quadratic HJB equation iff its coefficients solve three ODEs"
summary: "V = ½P‖x‖² + β·x + γ solves -V_t - νΔV + ½|∇V|² - ∇V·v - (c₂|x|² + c₁·x + c₀) = 0 exactly when P' = P² - 2c₂, β' = Pβ - Pv - c₁, γ' = ½|β|² - β·v - νdP - c₀."
tags: ["mfg", "linear-quadratic", "hamilton-jacobi", "project-lemma"]
aliases: ["Quadratic ansatz for the LQ HJB equation"]
lean: ["MFG.LinearQuadratic.quadratic_hjb_iff", "MFG.LinearQuadratic.quadratic_value_terminal_iff"]
challenge: "Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz"
task: "LQ-ISOTROPIC-QUADRATIC-HJB"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$, $t_0,T,\nu\in\mathbb R$, let $P,\gamma,c_0,c_2:\mathbb R\to\mathbb R$ and $\beta,v,c_1:\mathbb R\to\mathbb R^d$ (Euclidean space), with $P,\beta,\gamma$ differentiable at every $t\in[t_0,T]$. Put
$$
V(t,x)=\tfrac12P(t)\|x\|^2+\langle\beta(t),x\rangle+\gamma(t),
$$
and let the Laplacian $\Delta V(t,\cdot)$ be the trace of the derivative of the gradient. Then
$$
-\partial_tV-\nu\Delta V+\tfrac12\|\nabla_xV\|^2-\langle\nabla_xV,v(t)\rangle-\bigl(c_2(t)\|x\|^2+\langle c_1(t),x\rangle+c_0(t)\bigr)=0
$$
for all $t\in[t_0,T]$ and $x\in\mathbb R^d$ if and only if, for all $t\in[t_0,T]$,
$$
\dot P=P^2-2c_2,\qquad\dot\beta=P\beta-Pv-c_1,\qquad\dot\gamma=\tfrac12\|\beta\|^2-\langle\beta,v\rangle-\nu dP-c_0
$$
Moreover, for $d\ge1$, $V(T,\cdot)\equiv0$ if and only if $P(T)=0$, $\beta(T)=0$ and $\gamma(T)=0$.

## Why it matters

This is the exact reduction of the Hamilton-Jacobi-Bellman equation of a linear-quadratic control problem with isotropic noise, a drift $v$ and quadratic cost to ordinary differential equations. With $c_2=\theta/2$ the first equation is the scalar Riccati equation of [[Scalar-Riccati-Exists-Unique]], with terminal value $P(T)=0$; the other two are linear and solved by quadrature. A verification argument with the Itô formula then identifies $V$ with the value function; that stochastic step is not part of this note.

## Proof idea

Compute the three terms for the ansatz: $\partial_tV=\tfrac12\dot P\|x\|^2+\langle\dot\beta,x\rangle+\dot\gamma$, $\nabla_xV=Px+\beta$, $\Delta V=dP$. The left-hand side is then $a\|x\|^2+\langle B,x\rangle+c$ with $a=\tfrac12(P^2-\dot P)-c_2$, $B=P\beta-Pv-c_1-\dot\beta$ and $c=\tfrac12\|\beta\|^2-\langle\beta,v\rangle-\nu dP-c_0-\dot\gamma$. A polynomial of this form vanishes identically exactly when $a=0$, $B=0$, $c=0$: evaluate at $x=0$, at $\pm e$ for a unit vector $e$, and at $x=B$.

## Fidelity

No printed source states it in this form: it is a project lemma, the general coefficient-matching of the quadratic ansatz. Differentiability of $P,\beta,\gamma$ is assumed at each $t\in[t_0,T]$ (two-sided), since `deriv` is $0$ where a function is not differentiable. The hypothesis $d\ge1$ is needed for the direction from the equation to the ODEs: on $\mathbb R^0$ the term $\|x\|^2$ vanishes and the equation for $P$ is not forced; the converse holds for every $d$. The time derivative is taken at fixed $x$, the gradient and Laplacian in $x$ at fixed $t$, with the Laplacian written as the trace of the derivative of the gradient, so no term is silently zero for a non-differentiable function: $V(t,\cdot)$ is a polynomial.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz`

**Lean:** `MFG.LinearQuadratic.quadratic_hjb_iff`, in `MFG.LinearQuadratic.QuadraticHJBAnsatz`

```lean
MFG.LinearQuadratic.quadratic_hjb_iff {d : ℕ} (hd : 0 < d) {t₀ T ν : ℝ}
  {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
  (hP : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ P t)
  (hβ : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ β t)
  (hγ : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ γ t) :
  have V := fun t x => 1 / 2 * P t * ‖x‖ ^ 2 + inner ℝ (β t) x + γ t;
  (∀ t ∈ Set.Icc t₀ T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => V s x) t -
                  ν *
                    (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient (V t)) x) +
                1 / 2 * ‖gradient (V t) x‖ ^ 2 -
              inner ℝ (gradient (V t) x) (v t) -
            (c₂ t * ‖x‖ ^ 2 + inner ℝ (c₁ t) x + c₀ t) =
          0) ↔
    ∀ t ∈ Set.Icc t₀ T,
      deriv P t = P t ^ 2 - 2 * c₂ t ∧
        deriv β t = P t • β t - P t • v t - c₁ t ∧
          deriv γ t = 1 / 2 * ‖β t‖ ^ 2 - inner ℝ (β t) (v t) - ν * ↑d * P t - c₀ t
```

**Proof record:** [[Quadratic-HJB-Ansatz-Coefficient-ODEs.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
