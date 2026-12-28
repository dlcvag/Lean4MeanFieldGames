---
type: "theorem"
title: "Egorov's theorem"
summary: "Almost everywhere convergence on a finite measure space is uniform outside a set of arbitrarily small measure."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.egorov_theorem"]
challenge: "Challenges.AnalysisBase.Lp.Vitali"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansgariepy2015", "Bog07"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,\mathcal{A},\mu)$ be a finite measure space, and let $f_n,g:X\to\mathbb{R}$
be strongly measurable functions for every $n\in\mathbb{N}$. Suppose that
$f_n(x)\to g(x)$ for $\mu$-almost every $x$. Then for every real $\varepsilon>0$
there is a measurable set $T\subseteq X$ such that $\mu(T)\le\varepsilon$ and
$f_n\to g$ uniformly on $X\setminus T$. Explicitly, for every real $\eta>0$ there
is $N\in\mathbb{N}$ such that
$$
\lvert f_n(x)-g(x)\rvert<\eta
\qquad\text{for every }n\ge N\text{ and every }x\in X\setminus T.
$$

## Why it matters

It turns almost everywhere convergence into uniform estimates away from a small set.
Together with control of integrals on small sets, this is a route to
[[Vitali-Convergence-Theorem]].

## Proof idea

For each positive integer $m$, consider the points where some term after index $N$
differs from the limit by at least $1/m$. As $N$ increases these sets decrease to
a null set. Finiteness of the measure lets one choose $N_m$ so that the corresponding
set has measure at most $\varepsilon/2^m$. Their union is the exceptional set;
outside it each error threshold holds uniformly from its chosen index onward.
The Lean proof applies Mathlib's `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'`.

## Fidelity

Brezis (2011), Theorem 4.29, printed p. 115, also Exercise 4.14(3), printed
p. 122; Bogachev (2007), Vol. I, Theorem 2.2.1, printed p. 110; and
Evans–Gariepy (2015), revised edition, Theorem 1.16, printed p. 23.
The proposal and proof docstring give incorrect locators for the last two:
Bogachev's theorem is not on p. 112, and Evans–Gariepy's Theorem 1.13 is a
continuous-extension theorem, not Egorov's theorem.

Brezis and Bogachev require an almost everywhere finite limit without a
separate measurability hypothesis on it. Lean takes everywhere real-valued
functions and explicitly assumes that $g$ is strongly measurable; this extra
hypothesis is unused by the proof. For real-valued functions, strong
measurability agrees with ordinary measurability. Bogachev's convention permits
measurability in the completion and functions undefined or infinite on null
sets, whereas this declaration uses measurable functions defined on all of $X$.
Evans–Gariepy treats vector-valued functions on $\mathbb{R}^n$ and restricts to
a measurable finite-measure subset; Lean uses scalar values and an arbitrary
finite measure space. Brezis's standing sigma-finiteness assumption is automatic
here. No completeness of the measure is assumed.

All three sources use an exceptional set of measure strictly less than
$\varepsilon$; Lean records $\mu(T)\le\varepsilon$. Quantification over every
positive $\varepsilon$ makes these versions equivalent by first using a smaller
tolerance. Uniform convergence holds at every point of $X\setminus T$, not just
almost everywhere on that complement. No project-specific definitions occur.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.29, p. 115] restricted: both statements are on an arbitrary finite measure space, so the Chapter 4 sigma-finiteness assumption adds no restriction. Ours uses everywhere real-valued measurable f_n and explicitly assumes g measurable, whereas Brezis assumes only an a.e. finite limit. The exceptional set is measured by $\mu(T)\le\varepsilon$ rather than $<\varepsilon$, an equivalent formulation because every positive tolerance is allowed. Anchor: "measure space with finite measure".
- [@Bog07, Vol. I, Theorem 2.2.1, p. 110] restricted: Bogachev allows completion-measurable functions with an a.e. finite limit on an arbitrary finite measure space, without assuming completeness, and obtains $X_\varepsilon$ in the original sigma-algebra. Ours assumes everywhere real-valued functions measurable for that original sigma-algebra, including the limit. Replacing $\mu(X\setminus X_\varepsilon)<\varepsilon$ by $\mu(T)\le\varepsilon$ is equivalent. Anchor: "with a finite nonnegative measure".
- [@evansgariepy2015, Theorem 1.16, p. 23] variant: Evans–Gariepy treat R^m-valued measure-measurable f_k on R^n, convergence to f on a measure-measurable subset A of finite measure, and a good subset B with $\mu(A\setminus B)<\varepsilon$. Ours broadens the base to any finite measure space but restricts values to R, assumes f_n and g measurable for the given sigma-algebra, and obtains a measurable exceptional set with measure at most epsilon; the tolerance change is equivalent. Anchor: "Egoroff".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Vitali`

**Lean:** `AnalysisBase.Lp.egorov_theorem`, in `AnalysisBase.Lp.Vitali`

```lean
AnalysisBase.Lp.egorov_theorem.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.StronglyMeasurable (f n)) (hg : MeasureTheory.StronglyMeasurable g)
  (hfg : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) {ε : ℝ}
  (hε : 0 < ε) :
  ∃ t, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g Filter.atTop tᶜ
```

**Proof record:** [[Egorov-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
