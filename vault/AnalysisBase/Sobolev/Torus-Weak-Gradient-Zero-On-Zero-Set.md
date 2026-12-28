---
type: "theorem"
title: "Torus weak derivatives vanish on the zero set"
summary: "For u in the torus Sobolev space with 1 ≤ p ≤ ∞, every coordinate weak derivative vanishes almost everywhere on {u = 0}."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLattice"
task: "TORUS-WEAK-GRADIENT-ZERO-ON-ZERO-SET"
sources: ["evansgariepy2015"]
authored_by: ["codex", "claude"]
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$ and $u$ in the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ over [[Torus-Measure|normalized Haar measure]]. Then for every
coordinate $i$, $D_iu=0$ almost everywhere on $\{u=0\}$.

## Why it matters

Locality of the weak gradient on level sets is used in truncation arguments and in
energy estimates for obstacle and free-boundary problems.

## Proof idea

Write $u=u^+-(-u)^+$ and apply [[Torus-Positive-Part]] to both terms. On $\{u=0\}$ both
derivatives vanish.

## Fidelity

Evans–Gariepy (revised edition, 2015), §4.2.2, Theorem 4.4(iv), p. 153 (proof p. 155):
periodic analogue for the zero level set only, of the case $1\le p<\infty$, extended here to
$p=\infty$ through the inclusion $W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$. Locality
on other level sets or on arbitrary measurable sets is not asserted. The statement concerns
the chosen representatives of the `Lp` classes, which is meaningful because it holds almost
everywhere.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`

**Lean:** `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero`, in `AnalysisBase.Sobolev.TorusLattice`

```lean
AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (i : Fin d) :
  ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
    ↑↑(AnalysisBase.Sobolev.Torus.value u) x = 0 →
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x = 0
```

**Proof record:** [[Torus-Weak-Gradient-Zero-On-Zero-Set.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
