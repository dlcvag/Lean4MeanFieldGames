---
type: "theorem"
title: "Hessian bound for a regularized power of the norm"
summary: "For h(w) = (|w|^2 + eps)^(beta/2)/beta with beta > 0, ((beta-1)/beta)(Dh(p) xi)^2 <= h(p) D^2h(p)(xi, xi)."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.rpow_norm_eps_hessian_bound"]
challenge: "Challenges.AnalysisBase.Convex.TraceSquareInequalities"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, $\varepsilon\ge0$, $\beta>0$, and $h(w)=\dfrac{(\|w\|^2+\varepsilon)^{\beta/2}}{\beta}$. Let $p\in E$ with $\|p\|^2+\varepsilon>0$. Then for every $\xi\in E$,
$$\frac{\beta-1}{\beta}\,\bigl(Dh(p)\xi\bigr)^2\le h(p)\,D^2h(p)(\xi,\xi),$$
where $D$ and $D^2$ are the first and second Fréchet derivatives.

## Why it matters

For $\beta\ge1$, the inequality $h\,D^2h\ge\frac{\beta-1}{\beta}(Dh)^2$ is the criterion that makes powers of $h$ convex in the sense of [[Power-Convexity-Criterion]], and it is the pointwise ingredient for congestion Hamiltonians $(|p|^2+\varepsilon)^{\beta/2}/\beta$.

## Proof idea

With $R(w)=\|w\|^2+\varepsilon$ one computes $Dh(w)=R^{\beta/2-1}\langle w,\cdot\rangle$ and $D^2h(p)(\xi,\xi)=R^{\beta/2-1}\|\xi\|^2+(\beta-2)R^{\beta/2-2}\langle p,\xi\rangle^2$. Then $h\,D^2h-\frac{\beta-1}{\beta}(Dh)^2=\frac{R^{\beta-2}}{\beta}\bigl(R\|\xi\|^2-\langle p,\xi\rangle^2\bigr)\ge0$ by Cauchy-Schwarz and $R\ge\|p\|^2$.

## Fidelity

A project lemma: no printed source states it in this form. It is stated on an arbitrary real inner product space with the Fréchet derivative, in place of the coordinate gradient and Hessian matrix of the formalization it comes from. Every $\beta>0$ is covered. For $0<\beta<1$ the coefficient $(\beta-1)/\beta$ is negative, and the inequality still holds by the identity in the proof; at $\beta=1$ it says that $D^2h(p)$ is positive semidefinite. The value $\beta=0$ is excluded because $h$ divides by $\beta$, and for $\beta<0$ the identity in the proof has the factor $1/\beta<0$, so the inequality reverses: with $E=\mathbb R$, $\varepsilon=1$, $\beta=-1$, $p=0$, $\xi=1$ one has $Dh(0)=0$ and $h(0)D^2h(0)(1,1)=-1<0$. The hypothesis $\|p\|^2+\varepsilon>0$ is needed for the real power to be differentiable at $p$. The statement is not vacuous: $\varepsilon=1$, $\beta=2$ gives $h=(\|w\|^2+1)/2$ and the inequality reads $\frac12\langle p,\xi\rangle^2\le\frac12(\|p\|^2+1)\|\xi\|^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.TraceSquareInequalities`

**Lean:** `AnalysisBase.Convex.rpow_norm_eps_hessian_bound`, in `AnalysisBase.Convex.TraceSquareInequalities`

```lean
AnalysisBase.Convex.rpow_norm_eps_hessian_bound.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) {p : E} (hp : 0 < ‖p‖ ^ 2 + ε)
  (ξ : E) :
  have h := fun w => (‖w‖ ^ 2 + ε) ^ (β / 2) / β;
  (β - 1) / β * (fderiv ℝ h p) ξ ^ 2 ≤ h p * ((fderiv ℝ (fderiv ℝ h) p) ξ) ξ
```

**Proof record:** [[Regularized-Norm-Power-Hessian-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
