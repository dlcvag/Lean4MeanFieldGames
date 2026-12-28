---
type: "theorem"
title: "Intermediate $L^q$ convergence from $L^p$ convergence and $L^r$ difference bound"
summary: "If $f_n \\to g$ in $L^p(\\mu)$ and $\\Vert f_n - g \\Vert_{L^r(\\mu)} \\le C < \\infty$, then $f_n \\to g$ in $L^q(\\mu)$ for every $1 \\le p \\le q < r \\le \\infty$."
tags: ["analysis", "lp-spaces", "interpolation", "convergence", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le"]
challenge: "Challenges.AnalysisBase.Lp.IntermediateConvergence"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $E$ be a normed abelian group, let $1 \le p \le q < r \le \infty$, and let $C \in [0, \infty)$. Suppose $f_n, g : \alpha \to E$ satisfy $\Vert f_n - g \Vert_{L^p(\mu)} \to 0$ as $n \to \infty$ and $\Vert f_n - g \Vert_{L^r(\mu)} \le C$ for all $n \in \mathbb{N}$. Then
$$
\Vert f_n - g \Vert_{L^q(\mu)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

Upgrading strong $L^1$ or $L^p$ convergence (e.g. from Rellich–Kondrachov compactness) to strong $L^q$ convergence using a uniform higher-integrability bound is a standard step in passing to the limit in nonlinear PDEs and mean-field games.

## Proof idea

When $p = q$ the conclusion is immediate. For $p < q < r$, choose $\theta \in (0, 1)$ with $1 / q = \theta / p + (1 - \theta) / r$ and apply Lyapunov's / Hölder's $L^p$ interpolation inequality (`AnalysisBase.Lp.Lyapunov`) to bound $\Vert f_n - g \Vert_{L^q} \le \Vert f_n - g \Vert_{L^p}^\theta C^{1 - \theta} \to 0$.

## Fidelity

A project lemma behind Brezis (2011), Chapter 4, Exercise 4.5, part 3, printed p. 119 (the note previously cited Exercise 4.16, which is about weak convergence). It is the case of that exercise where the limit is $0$, applied to $f_n - g$ with the bound taken on $f_n - g$ itself, so it has no hypothesis on $g$ alone. Brezis's exponents are $p < r < q$, so his $q$ is this note's $r$ and his $r$ is this note's $q$. It is formulated for arbitrary measure spaces $(\alpha, \mu)$ and normed abelian group targets $E$, including the endpoint $r = \infty$.

Vacuity check: because $1 \le p \le q < r \le \infty$ and $C \ne \top$, `eLpNorm (f n - g) r μ ≤ C` automatically implies `AEStronglyMeasurable (f n - g) μ` (`aestronglyMeasurable_of_eLpNorm_ne_top`), so all `eLpNorm` terms are genuine $L^p$/$L^q$/$L^r$ seminorms without needing separate measurability hypotheses.

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.5, part 3, p. 119] variant: Brezis assumes $f_n \to f$ in $L^p$ and $\Vert f_n \Vert_q \le C$, and asks to prove that $f \in L^r$ and $f_n \to f$ in $L^r$ for every $r$ between $p$ and $q$ with $r \ne q$. Here the bound is on $f_n - g$ rather than on $f_n$, there is no hypothesis on $g$ alone, and only the convergence is concluded; the exponents are renamed (his $r$ is this $q$, his $q$ this $r$) and ordered, $p \le q < r$, where Brezis also allows his $q$ below $p$. The measure need not be $\sigma$-finite, and the values are in a normed abelian group rather than the reals. Anchor: "for every r between p and q".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.IntermediateConvergence`

**Lean:** `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le`, in `AnalysisBase.Lp.IntermediateConvergence`

```lean
AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_sub_le.{u_1, u_2} {α : Type u_1}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E]
  {p q r C : ENNReal} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q < r) (hC : C ≠ ⊤) {f : ℕ → α → E}
  {g : α → E}
  (hconv : Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - g) p μ) Filter.atTop (nhds 0))
  (hbdd : ∀ (n : ℕ), MeasureTheory.eLpNorm (f n - g) r μ ≤ C) :
  Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - g) q μ) Filter.atTop (nhds 0)
```

**Written proof:** [[Lp-Intermediate-Convergence-Sub.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
