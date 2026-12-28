---
type: "theorem"
title: "Material derivative of the divergence"
summary: "For a C^2 vector field, D_t(div v) = div(D_t v) - tr((Dv)^2)."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.matDeriv_divVec"]
challenge: "Challenges.AnalysisBase.Domains.TorusVectorCalculus"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open and $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^2$ on $I\times\mathbb R^d$. Then for $t\in I$ and $x\in\mathbb R^d$
$$D_t(\operatorname{div}v)(t,x)=\operatorname{div}\big(D_tv\big)(t,x)-\operatorname{tr}\big((Dv(t,x))^2\big),$$
where $D_t$ is the material derivative along $v$, $\operatorname{div}$ the divergence, $D_tv$ the vector material derivative and $Dv=(\partial_jv_i)_{ij}$ the Jacobian matrix, all of [[Torus-Eulerian-Calculus]].

## Why it matters

This is the evolution law of the divergence $\theta=\operatorname{div}v$ along the flow, the Raychaudhuri-type identity behind the second derivative of $\int U(m)$ in displacement convexity: with $a=D_tv$ it reads $D_t\theta=\operatorname{div}a-\operatorname{tr}S^2$ for $S=Dv$.

## Proof idea

Differentiate $\operatorname{div}v=\sum_i\partial_iv_i$ in time and commute $\partial_t$ with $\partial_i$ ($C^2$ regularity). Expand $\operatorname{div}(D_tv)=\sum_i\partial_i(\partial_tv_i+\sum_jv_j\partial_jv_i)$ with the product rule, which produces $\sum_{ij}\partial_iv_j\,\partial_jv_i=\operatorname{tr}(Dv)^2$ and the second-order terms $\sum_{ij}v_j\partial_i\partial_jv_i$, which agree with those of $v\cdot D\operatorname{div}v$ by symmetry of mixed partials.

## Fidelity

No printed source states this in the present form; it is a project lemma (a standard computation). The Lean assumes $C^2$ regularity of $v$ on $I\times\mathbb R^d$ with $I$ open and nothing else; no periodicity, because the identity is pointwise. `partialDeriv` is $0$ where not differentiable, and $C^2$ rules that out. Vacuity check: the hypotheses hold for every smooth $v$, for instance $v(t,x)=(\sin 2\pi x_1,0,\dots)$, and the two sides are generally nonzero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.TorusVectorCalculus`

**Lean:** `AnalysisBase.Domains.matDeriv_divVec`, in `AnalysisBase.Domains.TorusVectorCalculus`

```lean
AnalysisBase.Domains.matDeriv_divVec {d : ℕ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
  (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I)
  (x : EuclideanSpace ℝ (Fin d)) :
  AnalysisBase.Domains.matDeriv (fun τ y => AnalysisBase.Domains.divVec (v τ) y) v t x =
    AnalysisBase.Domains.divVec (AnalysisBase.Domains.matDerivVec v v t) x -
      (AnalysisBase.Domains.jac v t x * AnalysisBase.Domains.jac v t x).trace
```

**Proof record:** [[Material-Derivative-Divergence-Commutator.proof]]

## Lean dependencies

- [[Torus-Eulerian-Calculus]]
<!-- generated:end -->
