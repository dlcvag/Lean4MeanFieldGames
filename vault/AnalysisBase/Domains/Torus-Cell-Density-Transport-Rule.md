---
type: "theorem"
title: "Derivative of a density-weighted cell integral"
summary: "Along the continuity equation, the time derivative of the cell integral of m f is the cell integral of m D_t f."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.deriv_integral_cell_mul_matDeriv"]
challenge: "Challenges.AnalysisBase.Domains.TorusVectorCalculus"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open and $m,f:\mathbb R\times\mathbb R^d\to\mathbb R$, $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^1$ on $I\times\mathbb R^d$, with $m(t,\cdot)$, $f(t,\cdot)$, $v(t,\cdot)$ $\mathbb Z^d$-periodic for $t\in I$. Assume the continuity equation $\partial_t m+\operatorname{div}(m v)=0$ holds at every point of $I\times\mathbb R^d$. Then for $t\in I$
$$\frac{d}{dt}\int_{(0,1]^d} m f\,dx=\int_{(0,1]^d} m\,D_t f\,dx,$$
with $\partial_t$, $\operatorname{div}$ and $D_t$ of [[Torus-Eulerian-Calculus]], the cell of [[Torus-Measure]], periodicity of [[Smooth-Periodic-Function]] and the derivative rule of [[Torus-Cell-Transport-Rule]].

## Why it matters

This is the second Eulerian transport rule: the weighted average of $f$ against a density that is transported by $v$ changes only through the material derivative of $f$. With $f=U'(m)$ or $f=\operatorname{div}v$ it gives the first and second derivatives of the density functionals $\int U(m)$ in the displacement-convexity argument.

## Proof idea

Apply [[Torus-Cell-Transport-Rule]] to $mf$, expand $D_t(mf)=f\,D_tm+m\,D_tf$ with the product rule, and use $D_tm=-m\operatorname{div}v$, which is the continuity equation written with the product rule for $\operatorname{div}(mv)$. The terms $f\,D_tm+mf\operatorname{div}v$ cancel.

## Fidelity

No printed source states this in the present form; it is a project lemma. The Lean assumes exactly the hypotheses above, and the continuity equation is the pointwise identity `dtVec m t x + divVec (m t • v t) x = 0` on $I\times\mathbb R^d$. Positivity and unit mass of $m$ are not needed. Vacuity check: $m=0$ satisfies the equation but then both sides are $0$; for a smooth positive periodic density transported by a smooth periodic field the hypotheses hold and both sides are generally nonzero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.TorusVectorCalculus`

**Lean:** `AnalysisBase.Domains.deriv_integral_cell_mul_matDeriv`, in `AnalysisBase.Domains.TorusVectorCalculus`

```lean
AnalysisBase.Domains.deriv_integral_cell_mul_matDeriv {d : ℕ}
  {m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hI : IsOpen I)
  (hm : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ Set.univ))
  (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ Set.univ))
  (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Set.univ))
  (hm_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (m t))
  (hf_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (f t))
  (hv_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (v t))
  (hCE :
    ∀ t ∈ I,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        AnalysisBase.Domains.dtVec m t x + AnalysisBase.Domains.divVec (fun y => m t y • v t y) x =
          0)
  {t : ℝ} (ht : t ∈ I) :
  deriv
      (fun τ =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m τ x * f τ x)
      t =
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      m t x * AnalysisBase.Domains.matDeriv f v t x
```

**Proof record:** [[Torus-Cell-Density-Transport-Rule.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]
- [[Torus-Measure]]
<!-- generated:end -->
