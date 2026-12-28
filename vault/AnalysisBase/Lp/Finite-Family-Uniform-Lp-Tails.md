---
type: "theorem"
title: "Finite families have uniform $L^p$ tails"
summary: "Any finite family of Lp functions on Euclidean space has uniform tails, for p below infinity."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.hasUniformLpTails_of_finite"]
challenge: "Challenges.AnalysisBase.Lp.Tails"
task: "LP-TAILS-FINITE"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number, let $E$ be a normed vector space over $\mathbb{R}$, and let $0 \le p < \infty$. Let $(f_i)_{i \in I}$ be a finite family of functions from $\mathbb{R}^d$ to $E$, each almost everywhere strongly measurable with finite $L^p$ quantity for Lebesgue measure. Then the family has [[Uniform-Lp-Tails|uniform $L^p$ tails]].

## Why it matters

This is the first step of the forward direction of Kolmogorov–Riesz, where a totally bounded family is approximated by a finite net.

## Proof idea

For one function, Mathlib approximates $f$ in $L^p$ by a continuous compactly supported $g$. Outside a ball containing the support of $g$, the functions $f$ and $f - g$ agree, so the tail of $f$ is at most the norm of $f - g$. For a finite family, take the largest radius, since tails shrink as the radius grows.

## Fidelity

No source's exact statement is being transcribed: this is a standard fact, proved directly. The target agreed for this example was $1 \le p < \infty$. The Lean statement assumes only $p \ne \infty$, because the proof doesn't use $1 \le p$, so it's stronger and implies the agreed target. It also includes $0 < p < 1$, and $p = 0$, where the conclusion is trivial. Functions take values in any real normed space rather than only in $\mathbb{R}$, which is what the Mathlib approximation theorem needs. The result fails at $p = \infty$ for $d \ge 1$ (compare Brezis 2011, §4.5, Remark 20, printed p. 113): the singleton family consisting of the constant function $f(x) = 1$ belongs to $L^\infty(\mathbb{R}^d)$, but $\Vert f\Vert_{L^\infty(\mathbb{R}^d \setminus \overline{B(0, R)})} = 1$ for every $R > 0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Tails`

**Lean:** `AnalysisBase.Lp.hasUniformLpTails_of_finite`, in `AnalysisBase.Lp.Tails`

```lean
AnalysisBase.Lp.hasUniformLpTails_of_finite.{u_1, u_2} {d : ℕ} {ι : Type u_1} {E : Type u_2}
  [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ENNReal} (hp : p ≠ ⊤)
  {f : ι → EuclideanSpace ℝ (Fin d) → E}
  (hf : ∀ (i : ι), MeasureTheory.MemLp (f i) p MeasureTheory.volume) :
  AnalysisBase.Lp.HasUniformLpTails p f
```

**Proof record:** [[Finite-Family-Uniform-Lp-Tails.proof]]

## Lean dependencies

- [[Uniform-Lp-Tails]]
<!-- generated:end -->
