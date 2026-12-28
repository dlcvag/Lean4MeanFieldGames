---
type: "theorem"
title: "Graph characterization of the torus Sobolev space"
summary: "A pair of Lp classes lies in the torus weak-gradient graph exactly when each component is the corresponding weak derivative of the first, and the function class determines the Sobolev element."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.mem_weakGradientGraph_iff", "AnalysisBase.Sobolev.Torus.hasWeakDeriv", "AnalysisBase.Sobolev.Torus.value_injective"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-GRAPH-CHARACTERIZATION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$ and $1\le p\le\infty$, and let
$(f,g)\in L^p(\mathbb T^d)\times L^p(\mathbb T^d)^d$, with normalized Haar measure from [[Torus-Measure]]. Then $(f,g)$ lies in
the weak-gradient graph of [[Torus-Sobolev-Space]] if and only if, for every coordinate $i$,
$g_i$ is the $i$th [[Torus-Weak-Derivative|weak derivative]] of $f$.

Consequently every $u\in W^{1,p}(\mathbb T^d)$ satisfies 
$D_i(\operatorname{value}u)=\operatorname{gradient}_i u$ weakly for each $i$, and two Sobolev elements with the same
function class are equal.

## Why it matters

The space is defined as an intersection of kernels of continuous test functionals. This
result identifies that abstract definition with the weak-derivative relation that analysis
actually uses, and shows that a Sobolev element carries no information beyond its function
class.

## Proof idea

Each test functional pairs $g_i$ with a periodic test and $f$ with its derivative. Its
kernel is the weak equation for that test, after transporting Haar integrals to the unit cell.
Both classes are integrable because $p\ge 1$ and the measure is finite. Injectivity follows
from uniqueness of weak derivatives.

## Fidelity

Periodic graph formulation of Brezis, §9.1, definition p. 263, and Proposition 9.1,
p. 264. The characterization and the injectivity of the value map are local representation
results, not separately numbered textbook theorems. The exponent includes $p=\infty$ and
$d=0$. Native `Lp` elements are almost-everywhere classes, and the weak relation includes
integrability of both representatives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.mem_weakGradientGraph_iff`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.mem_weakGradientGraph_iff {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : AnalysisBase.Sobolev.Torus.Ambient d p) :
  u ∈ AnalysisBase.Sobolev.Torus.weakGradientGraph d p ↔
    ∀ (i : Fin d), AnalysisBase.Domains.HasWeakDeriv i ↑↑u.1 ↑↑(u.2 i)
```

**Proof record:** [[Torus-Sobolev-Graph-Characterization.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->
