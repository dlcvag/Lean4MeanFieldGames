---
type: "theorem"
title: "Strongly convergent subsequences on the cylinder"
summary: "For 1 <= p <= infinity, every bounded cylinder Sobolev sequence has a subsequence whose values converge strongly in Lp."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_rellich_subsequence"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderRellich"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ with $T>0$, and $1\le p\le\infty$.
On $Q=(0,T)\times\mathbb T^d$, use the measure
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d}
$$
from [[Cylinder-Measure]], where $m_{\mathbb T^d}$ is Haar probability measure.
Let $G=W^{1,p}(Q)$ be the real [[Cylinder-Sobolev-Space|cylinder Sobolev graph]],
with its inherited finite-product maximum norm, and let
$V:G\to L^p(Q,\mu_{d,T})$ be its value projection.

For every sequence $(u_n)_{n\in\mathbb N}$ in $G$ whose range is bounded in the graph norm,
there exist an almost-everywhere class $f\in L^p(Q,\mu_{d,T})$ and a strictly increasing
map $\varphi:\mathbb N\to\mathbb N$ such that
$$
\lim_{n\to\infty}\bigl\|V(u_{\varphi(n)})-f\bigr\|_{L^p(Q,\mu_{d,T})}=0.
$$

## Why it matters

This provides the strong convergence of values used to pass to limits in nonlinear terms
on a finite time cylinder. For $1 < p < \infty$, [[Cylinder-Rellich-Strong-Weak-Limit]] also
identifies the strong limit as the value of a weak Sobolev limit along the same subsequence.

## Proof idea

The proved compactness theorem `AnalysisBase.Sobolev.cylinder_rellich_compact` gives compact
closure of the values of any bounded set in the graph. Its proof controls spatial
translations by the weak spatial derivatives and time smoothing by the weak time derivative.
Continuous space-time smoothing kernels then produce uniformly bounded, equicontinuous
families on the closed cylinder and finite nets for the original values in $L^p$.
Apply sequential compactness of the resulting compact metric set to the values of $(u_n)$.

## Fidelity

This is a sequential periodic-cylinder adaptation of Evans, *Partial Differential Equations*,
second edition, §5.7, Theorem 1, printed p. 286, with the extension discussed in the remark on
printed p. 289, and Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Theorem 9.16, printed pp. 285–286. Those sources state compact Sobolev
embeddings on bounded Euclidean domains with $C^1$ boundary. The Lean domain instead has
periodic spatial variables and two time faces. It has no initial, terminal, or zero-boundary
condition. The natural number $d$ may be zero, in which case the cylinder is a time interval.

Only compactness into the same $L^p$ exponent is asserted, rather than the sources' broader
subcritical embedding ranges. The formal Sobolev space stores the value and all first weak
derivatives, including the time derivative, as real almost-everywhere classes. Its maximum
graph norm is equivalent to the usual Sobolev norm; time measure is unnormalized and spatial
Haar measure has mass one. Strong convergence is norm convergence of the value classes,
not convergence of the whole Sobolev jet. At $p=1$ the limit is only asserted to be in $L^1$:
time-dependent ramps approaching an interior step have bounded $W^{1,1}$ norm but a limit
with a jump.

The endpoint $p=\infty$ is included in Brezis, Theorem 9.16, printed p. 285, through
Corollary 9.14 (Morrey) and Ascoli, and in Evans's remark in §5.7, printed p. 289.
The Lean endpoint proof instead follows the smoothing-and-finite-net structure of Brezis,
Theorem 4.26, printed pp. 111–113: a uniformly small smoothing error and a uniformly bounded,
equicontinuous smoothed family on the compact closed cylinder give a finite net. Theorem 4.26
itself is stated for finite exponents; the essential-supremum estimates used here are the
project's endpoint adaptation of that argument, not an application of its finite-exponent
statement or a formalization of the Morrey proof in Theorem 9.16.

Specifically, the canonical time representative bounds the time error by
$2\theta T\|\partial_tu\|_{L^\infty}$, and torus translation estimates on almost every time
slice bound the spatial error. Averaging these bounds controls the space-time smoothing
error. Sup-norm finite nets of the smoothed family then give $L^\infty$ finite nets of the
original value classes. No derivative convergence or Sobolev regularity of $f$ is part of
this declaration.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderRellich`

**Lean:** `AnalysisBase.Sobolev.cylinder_rellich_subsequence`, in `AnalysisBase.Sobolev.CylinderRellich`

```lean
AnalysisBase.Sobolev.cylinder_rellich_subsequence {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ENNReal}
  [Fact (1 ≤ p)] {u : ℕ → AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ f φ,
    StrictMono φ ∧
      Filter.Tendsto (fun n => (AnalysisBase.Sobolev.Cylinder.valueMap d T p) (u (φ n)))
        Filter.atTop (nhds f)
```

**Proof record:** [[Cylinder-Rellich-Subsequence.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
