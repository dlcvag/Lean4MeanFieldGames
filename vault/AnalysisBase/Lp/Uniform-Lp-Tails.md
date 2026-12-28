---
type: "definition"
title: "Uniform $L^p$ tails"
summary: "The Lp norms of a family, taken outside a large ball, are uniformly small."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.HasUniformLpTails"]
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number, let $E$ be a normed commutative additive group, and let $0 \le p \le \infty$. For a measure $\nu$ on $\mathbb{R}^d$ and a function $g : \mathbb{R}^d \to E$, define $\Vert g \Vert_{L^p(\nu)} \in [0, \infty]$ as follows. If $g$ is not almost everywhere strongly measurable for $\nu$, it is $\infty$, for every $p$. Otherwise it is $0$ if $p = 0$, it is $\left(\int \Vert g \Vert^p \, d\nu\right)^{1/p}$ if $0 < p < \infty$, and it is the essential supremum of $\Vert g \Vert$ if $p = \infty$.

A family $(f_i)_{i \in I}$ of functions from $\mathbb{R}^d$ to $E$ has *uniform $L^p$ tails* if for every real $\varepsilon > 0$ there is a real $R > 0$ such that, writing $\nu_R$ for Lebesgue measure restricted to $\{x : |x| > R\}$,
$$
\Vert f_i \Vert_{L^p(\nu_R)} < \varepsilon \quad \text{for every } i \in I.
$$

So at $p = 0$ the condition says only that there is one $R > 0$ such that every $f_i$ is almost everywhere strongly measurable on $\{x : |x| > R\}$.

## Why it matters

This is the tightness condition in the Kolmogorov–Riesz compactness theorem on $\mathbb{R}^d$. It controls mass escaping to infinity, which translation equicontinuity can't see.

## Behaviour

`lean/AnalysisBase/Lp/TailsExamples.lean` proves three things:

- The zero family has uniform tails for every $p$.
- The constant function $1$ doesn't, for $0 < p < \infty$ in positive dimension, so the condition isn't vacuous.
- At $p = 0$, the condition is exactly the measurability statement above. This characterization was found by the Codex audit of this note's first version.

## Fidelity

This definition doesn't assume the functions are measurable or in $L^p$, and allows every $p$, because those are separate hypotheses of the theorems that use it. The norm is Mathlib's `eLpNorm`, whose value for a function that isn't almost everywhere strongly measurable is $\infty$ at every exponent. The set outside the ball is the complement of the closed ball about the origin, so it is exactly $\{x : |x| > R\}$.

The citation is to Brezis (2011), Corollary 4.27, condition (27), printed p. 113, as checked by the Codex audit against the text. There, the condition is stated for a bounded family in $L^p$, with $1 \le p < \infty$, using a bounded measurable set rather than a ball. Every bounded set lies in a ball, and tails shrink as $R$ grows, so the two forms are equivalent in that range. The extensions to other exponents and to general targets aren't attributed to Brezis.

## References

- [@brezisFunctionalAnalysisSobolev2010, Corollary 4.27, condition (27), p. 113] variant: Brezis states the tail condition as a hypothesis on a bounded set $F \subset L^p(\mathbb{R}^N)$, $1 \le p < \infty$, using the complement of some bounded measurable set depending on $\varepsilon$; here it is a definition, for any family of functions into a normed group and any $p \in [0, \infty]$, using the complement of a ball, which is equivalent in his range. Anchor: "Let F be a bounded set in".

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.HasUniformLpTails`, in `AnalysisBase.Spec.Lp.Tails`

```lean
AnalysisBase.Lp.HasUniformLpTails.{u_1, u_2} {d : ℕ} {ι : Type u_1} {E : Type u_2}
  [NormedAddCommGroup E] (p : ENNReal) (f : ι → EuclideanSpace ℝ (Fin d) → E) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
