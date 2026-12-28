---
type: "definition"
title: "Uniform absolute continuity of Lp seminorms"
summary: "Equi-smallness of Lp seminorms over sets of small measure."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.UnifIntegrable"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\beta$ be a normed additive commutative group, let $p \in [0, \infty]$, and let $(f_i)_{i \in \iota}$ be an indexed family of functions $f_i : \alpha \to \beta$. The family $(f_i)_{i \in \iota}$ is uniformly integrable in the measure-theoretic sense (*MeasureTheory.UnifIntegrable* $f\; p\; \mu$) if
$$
\lim_{\varepsilon \to 0^+} \sup_{i \in \iota}\, \sup_{\substack{s \subseteq \alpha \\ \mu(s) \le \varepsilon}} \mathrm{eLpNorm}(f_i, p, \mu|_s) = 0
$$
in $[0, \infty]$; equivalently, for every $\varepsilon > 0$ there exists $\delta > 0$ such that for every $i \in \iota$ and every subset $s \subseteq \alpha$ with $\mu(s) \le \delta$, the restricted [[Mathlib-E-Lp-Norm|$L^p$ seminorm]] satisfies $\mathrm{eLpNorm}(f_i, p, \mu|_s) \le \varepsilon$.

## Why it matters

Used in [[Dunford-Pettis]] and as the equi-integrability component of [[Mathlib-Uniform-Integrable|`UniformIntegrable`]] in [[Vallee-Poussin]] and [[Vallee-Poussin-Converse]].

## Behaviour

- Only requires smallness on sets of small measure ($\mu(s) \le \delta$); on an infinite measure space, it does not by itself bound the $L^p$ norms on the whole space or on complements of finite-measure sets.
- At $p = 0$, $\mathrm{eLpNorm}(f_i, 0, \mu|_s) = 0$ for strongly measurable $f_i$, so `UnifIntegrable f 0 μ` holds trivially for any family of almost-everywhere strongly measurable functions.
- At $p = \infty$, $\mathrm{eLpNorm}(f_i, \infty, \mu|_s)$ is the essential supremum of $\|f_i\|$ on $s$ when $f_i$ is $\mu|_s$-almost-everywhere strongly measurable, and $\infty$ otherwise. On a σ-finite measure space without atoms, `UnifIntegrable f ∞ μ` holds only when every $f_i$ is $0$ $\mu$-a.e., since there a set of positive measure on which $\|f_i\| \ge c > 0$ has subsets of arbitrarily small positive measure. Without σ-finiteness this can fail: on an uncountable set, with $\mu(A) = 0$ for countable $A$ and $\mu(A) = \infty$ otherwise, there are no atoms, every set of finite measure is null, and the constant function $1$ satisfies `UnifIntegrable` at $p = \infty$. With atoms it can hold for nonzero functions: on $\{1, 2, \dots\}$ with $\mu(\{n\}) = 2^{-n}$, the single function $f(n) = 1/n$ satisfies it, because a set of measure at most $2^{-N-1}$ contains no $n \le N$.

## Fidelity

For almost-everywhere strongly measurable $f_i$, corresponds to uniform absolute continuity of the integrals $\int_s \|f_i\|^p\, d\mu$ (equi-integrability when $p = 1$). In general it is stronger, since $\mathrm{eLpNorm}$ is $\infty$ on a set where $f_i$ is not almost-everywhere strongly measurable: on $[0, 1]$ with the completed Lebesgue measure, the function equal to $1$ on a non-measurable set and $-1$ off it has norm $1$, so the integrals of its norm over small sets are small, but it is not `UnifIntegrable` at $p = 1$. Unlike [[Mathlib-Uniform-Integrable|`UniformIntegrable`]], `UnifIntegrable` does not include uniform boundedness of $\|f_i\|_{L^p(\mu)}$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.UnifIntegrable`, in `Mathlib.MeasureTheory.Function.UniformIntegrable`

```lean
MeasureTheory.UnifIntegrable.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3}
  [NormedAddCommGroup β] {x✝ : MeasurableSpace α} (f : ι → α → β) (p : ENNReal)
  (μ : MeasureTheory.Measure α) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
