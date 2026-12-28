---
type: "theorem"
title: "The maximum graph norm on the torus Sobolev space"
summary: "The torus Sobolev norm is the maximum of the Lp norm of the function and the largest Lp norm of a coordinate weak derivative, so each is bounded by it."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.norm_value_le", "AnalysisBase.Sobolev.Torus.norm_gradient_le", "AnalysisBase.Sobolev.Torus.norm_eq"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-GRAPH-NORM"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$, $1\le p\le\infty$ and $u$ in the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ over
[[Torus-Measure|normalized Haar measure]],
$$
\|u\|=\max\Bigl(\|u\|_{L^p},\ \max_i\|D_iu\|_{L^p}\Bigr),
$$
where the maximum over an empty family of coordinates is $0$. In particular
$\|u\|_{L^p}\le\|u\|$ and $\|D_iu\|_{L^p}\le\|u\|$ for every coordinate $i$.

## Why it matters

These identities fix the norm convention of [[Torus-Sobolev-Space]], which every
quantitative estimate on the torus must respect.

## Proof idea

The space inherits the product norm, which on a product and on a finite family is a
maximum. The two inequalities are the two halves of that maximum.

## Fidelity

Local maximum-product norm convention. Brezis, §9.1, pp. 263–264, uses an equivalent sum
or power-sum norm. No equality with that norm, or with the Hilbert norm at $p=2$, is
claimed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.norm_value_le`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.norm_value_le {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) : ‖AnalysisBase.Sobolev.Torus.value u‖ ≤ ‖u‖
```

**Proof record:** [[Torus-Sobolev-Graph-Norm.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
