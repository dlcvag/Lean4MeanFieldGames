---
type: "theorem"
title: "Derivative of a cell integral along a flow"
summary: "For C^1 periodic f and v, the time derivative of the cell integral of f is the cell integral of D_t f + f div v."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.deriv_integral_cell_eq_matDeriv_add_div", "AnalysisBase.Domains.integral_divVec_eq_zero"]
challenge: "Challenges.AnalysisBase.Domains.TorusVectorCalculus"
task: "TORUS-VECTOR-CALCULUS-PIOLA"
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open, and let $f:\mathbb R\times\mathbb R^d\to\mathbb R$ and $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^1$ on $I\times\mathbb R^d$, with $f(t,\cdot)$ and $v(t,\cdot)$ $\mathbb Z^d$-periodic for every $t\in I$. Then for $t\in I$
$$\frac{d}{dt}\int_{(0,1]^d} f(t,x)\,dx=\int_{(0,1]^d}\big(D_t f(t,x)+f(t,x)\operatorname{div}v(t,x)\big)\,dx,$$
where $D_t f=\partial_t f+v\cdot Df$, $\operatorname{div}$ and $\partial_t$ are those of [[Torus-Eulerian-Calculus]], the cell is that of [[Torus-Measure]] and periodicity and $\partial_i$ are those of [[Smooth-Periodic-Function]].

The same note carries the divergence theorem on the cell used in the proof: for $F:\mathbb R^d\to\mathbb R^d$ of class $C^1$ and $\mathbb Z^d$-periodic, $\int_{(0,1]^d}\operatorname{div}F\,dx=0$.

## Why it matters

This is the first Eulerian transport rule: if $f$ is a quantity carried by the flow of $v$ on the torus, its total amount changes only through the material derivative and the compression $\operatorname{div}v$. It gives the first derivative of $\int U(m)$ along a continuity equation, the first step of displacement convexity ([[Torus-Cell-Density-Transport-Rule]]).

## Proof idea

Differentiate under the integral sign, using Mathlib's dominated-convergence theorem with a bound from compactness of the closed cell and continuity of $\partial_tf$. Then $f\operatorname{div}v+v\cdot Df=\operatorname{div}(fv)$ by the product rule, and $\int\operatorname{div}(fv)=0$ by periodic integration by parts, summing $\int\partial_i(fv_i)=0$ coordinate by coordinate.

## Fidelity

No printed source states this in the present form; it is a project lemma, the standard transport (Reynolds) identity on the torus. The Lean assumes exactly $C^1$ regularity on $I\times\mathbb R^d$ for both $f$ and $v$, $I$ open, and spatial periodicity of $f(t,\cdot)$ and $v(t,\cdot)$ for $t\in I$; no continuity equation is assumed. The cell $(0,1]^d$ has volume $1$, so the integral is the average over the torus. Vacuity check: the hypotheses are satisfied, for instance, by smooth periodic $f$ and $v$ on $\mathbb R\times\mathbb R^d$ with $I=\mathbb R$, and the right-hand integrand is continuous, so neither integral is the junk value $0$ of a non-integrable function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.TorusVectorCalculus`

**Lean:** `AnalysisBase.Domains.deriv_integral_cell_eq_matDeriv_add_div`, in `AnalysisBase.Domains.TorusVectorCalculus`

```lean
AnalysisBase.Domains.deriv_integral_cell_eq_matDeriv_add_div {d : ℕ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
  (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ Set.univ))
  (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Set.univ))
  (hf_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (f t))
  (hv_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (v t)) {t : ℝ} (ht : t ∈ I) :
  deriv (fun τ => ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, f τ x)
      t =
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.matDeriv f v t x + f t x * AnalysisBase.Domains.divVec (v t) x
```

**Proof record:** [[Torus-Cell-Transport-Rule.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]
- [[Torus-Measure]]
<!-- generated:end -->
