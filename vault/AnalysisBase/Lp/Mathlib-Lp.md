---
type: "definition"
title: "Lp space"
summary: "Space of almost-everywhere equivalence classes of functions with finite Lp seminorm."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.Lp"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $E$ be a normed additive commutative group, and let $p \in [0, \infty]$. The space $L^p(\alpha, \mu; E)$ (*MeasureTheory.Lp* $E\; p\; \mu$) is the additive subgroup of the space $\alpha \to_{\mu} E$ of [[Mathlib-AE-Eq-Fun|almost-everywhere equivalence classes]] consisting of classes $f$ with finite [[Mathlib-E-Lp-Norm|$L^p$ seminorm]]:
$$
L^p(\alpha, \mu; E) = \bigl\{ f \in \alpha \to_{\mu} E \;\big|\; \mathrm{eLpNorm}(f, p, \mu) < \infty \bigr\}.
$$
When $p \in [1, \infty]$ (supplied via a typeclass hypothesis $1 \le p$), $L^p(\alpha, \mu; E)$ is equipped with the norm $\|f\|_{L^p} = (\mathrm{eLpNorm}(f, p, \mu))_{\mathbb{R}}$, making it a normed additive group, complete when $E$ is complete. When $E$ is moreover a normed space over a normed field $\mathbb{K}$ (for example $\mathbb{R}$ or $\mathbb{C}$), $L^p(\alpha, \mu; E)$ is a normed $\mathbb{K}$-space, and so a Banach space when $E$ is complete.

## Why it matters

Central to the $L^p$ chapter, appearing in [[Clarkson-First-Inequality]], [[Clarkson-Second-Inequality]], [[Lp-Uniformly-Convex]], [[Lp-Uniformly-Convex-Two]], [[Lp-Duality-Finite-Measure]], [[Lp-Duality-Sigma-Finite]], [[Lp-Reflexive]], [[Lp-Reflexive-Sigma-Finite]], [[Lp-Weak-Sequential-Compactness]], [[Lp-Dual-Separable]], [[Linfty-Weak-Star-Compactness]], [[Kolmogorov-Riesz]], [[Nemytskii-Continuous]], and [[Norm-Inner-LpPairing-Le]].

## Behaviour

- At $p = 0$, $\mathrm{eLpNorm}(f, 0, \mu) = 0 < \infty$ for every $f \in \alpha \to_{\mu} E$, so $L^0(\alpha, \mu; E)$ equals all of $\alpha \to_{\mu} E$ with the zero norm.
- For $0 < p < 1$, `Lp E p μ` is an additive subgroup and an additive commutative group carrying a norm, a distance and an extended distance, but Mathlib gives it no topology: the normed-group and normed-space instances, and with them its topology, require `[Fact (1 ≤ p)]`.

## Fidelity

Matches the standard Bochner–Lebesgue space $L^p(\alpha, \mu; E)$ of $\mu$-a.e. equivalence classes of strongly measurable $E$-valued functions for $1 \le p \le \infty$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.Lp`, in `Mathlib.MeasureTheory.Function.LpSpace.Basic`

```lean
MeasureTheory.Lp.{u_6, u_7} {α : Type u_7} (E : Type u_6) {m : MeasurableSpace α}
  [NormedAddCommGroup E] (p : ENNReal) (μ : MeasureTheory.Measure α := by volume_tac) :
  AddSubgroup (α →ₘ[μ] E)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
