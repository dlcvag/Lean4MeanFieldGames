---
type: "theorem"
title: "Weak derivative of the positive part on the torus"
summary: "For u in the torus Sobolev space with 1 ≤ p ≤ ∞, max(u,0) has weak derivative Dᵢu on {u > 0} and 0 elsewhere."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusLattice"
task: "TORUS-POSITIVE-PART"
sources: ["evansgariepy2015"]
authored_by: ["codex", "claude"]
review: "agent"
---

## Statement

Let $d\ge 0$, $1\le p\le\infty$ and $u$ in the [[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$ over [[Torus-Measure|normalized Haar measure]]. Then for every
coordinate $i$,
$$
D_i\bigl(\max(u,0)\bigr)=\begin{cases}D_iu,&u>0,\\0,&u\le 0,\end{cases}
$$
in the sense of [[Torus-Weak-Derivative]].

## Why it matters

Positive parts give truncation, comparison and maximum principles for weak solutions.
They also yield [[Torus-Weak-Gradient-Zero-On-Zero-Set]].

## Proof idea

Approximate $t\mapsto\max(t,0)$ by smooth functions with uniformly bounded derivatives
converging pointwise to the indicator of $t>0$. Apply [[Torus-Smooth-Chain-Rule]] and pass
to the limit by dominated convergence.

## Fidelity

Evans–Gariepy (revised edition, 2015), §4.2.2, Theorem 4.4(iii), p. 153, with proof
pp. 154–155: periodic analogue of the case $1\le p<\infty$, extended here to $p=\infty$ through
the inclusion $W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$ on the finite-measure torus. The derivative is $0$ on
$\{u=0\}$ by the stated convention.

The proposal also groups `value_posPart`, `gradient_posPart` and `posPart_sub_neg_posPart`.
They are not stated here, because their signatures use
`AnalysisBase.Sobolev.TorusLattice.posPart`, which is not in a `Spec/` module.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`

**Lean:** `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart`, in `AnalysisBase.Sobolev.TorusLattice`

```lean
AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (i : Fin d) :
  AnalysisBase.Domains.HasWeakDeriv i (fun x => max (↑↑(AnalysisBase.Sobolev.Torus.value u) x) 0)
    fun x =>
    if 0 < ↑↑(AnalysisBase.Sobolev.Torus.value u) x then
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x
    else 0
```

**Proof record:** [[Torus-Positive-Part.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]
<!-- generated:end -->
