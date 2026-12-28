---
type: "theorem"
title: "Reflexivity of the torus Sobolev space"
summary: "For 1 < p < ∞ the torus Sobolev space is reflexive: its canonical map into its bidual is surjective."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.reflexive"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-REFLEXIVITY"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

For every $d\ge 0$ and $1 < p < \infty$, the canonical map of the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$
over [[Torus-Measure|normalized Haar measure]] into
its continuous bidual is surjective.

## Why it matters

Reflexivity gives weak compactness of bounded sets, the basic tool of the direct
method. See [[Torus-Sobolev-Weak-Subsequence]].

## Proof idea

$L^p$ is reflexive ([[Lp-Reflexive]]), and so is the finite product
$L^p\times(L^p)^d$ ([[Reflexive-Product]], [[Reflexive-Finite-Product]]). The Sobolev space
is a closed subspace of it ([[Torus-Sobolev-Completeness]]), and a closed subspace of a
reflexive space is reflexive ([[Reflexive-Closed-Subspace]]).

## Fidelity

Periodic analogue of Brezis, Proposition 9.1, p. 264; the closed-subspace mechanism is
Proposition 3.20, p. 70. The statement uses Mathlib's `NormedSpace.inclusionInDoubleDual`,
and the exponent restriction $1 < p < \infty$ is explicit. At $p = \infty$ the theorem fails for $d \ge 1$ (compare Brezis 2011, Proposition 9.1, printed p. 264, and Proposition 3.20, printed p. 70): the closed subspace of zero-mean functions in $W^{1,\infty}(\mathbb T^d)$ depending only on the first coordinate is isomorphic via $D_1$ to the closed hyperplane of zero-mean functions in $L^\infty(\mathbb T^1)$, which is not reflexive.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.reflexive`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.reflexive {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p)
  (hp_top : p ≠ ⊤) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(AnalysisBase.Sobolev.Torus.W1p d p))
```

**Proof record:** [[Torus-Sobolev-Reflexivity.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
