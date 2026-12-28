---
type: "theorem"
title: "Fourier characterization of H1 on the torus"
summary: "A real L2 class has L2 weak derivatives exactly when its squared Fourier coefficients are summable with the squared-frequency weight."
tags: ["analysis", "sobolev-spaces", "fourier-series"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_h1_fourier_characterization"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusFourier"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d$ be a nonnegative integer and let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ carry the
[[Torus-Measure|normalized Haar measure]] $\mu_d$. Let
$u\in L^2(\mathbb T^d,\mu_d;\mathbb R)$ and define
$$
\widehat u(k)=\int_{\mathbb T^d}u(x)e^{-2\pi\mathrm{i}k\cdot x}\,d\mu_d(x),
\qquad |k|^2=\sum_{j=1}^d k_j^2.
$$
There exists $v\in W^{1,2}(\mathbb T^d)$ whose value projection from
[[Torus-Sobolev-Space]] equals $u$ as an $L^2$ class if and only if
$$
\sum_{k\in\mathbb Z^d}|k|^2|\widehat u(k)|^2<\infty.
$$

## Why it matters

The equivalence characterizes first-order Sobolev regularity by the decay of
Fourier coefficients, including reconstruction of weak derivatives from that
decay.

## Proof idea

For the forward implication, apply Parseval to each weak derivative and use
[[Torus-Fourier-Coefficient-Weak-Derivative]]. Conversely, the assumed
summability makes each sequence $2\pi\mathrm{i}k_j\widehat u(k)$ square
summable. The Fourier basis reconstructs complex $L^2$ functions with these
coefficients. Taking their real parts and using Parseval for pairings with
smooth periodic tests proves the weak derivative identities. The resulting
value and derivative classes form an element of the Sobolev graph.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.8.5, Theorem 8(i),
printed p. 297, characterizes complex-valued $H^k(\mathbb R^n)$ using a weighted Fourier
transform. This is its first-order periodic analogue for real-valued functions,
with lattice frequencies and normalized Haar measure. The hypothesis already
puts $u$ in $L^2$, so the unweighted coefficient squares are summable by
Parseval; only the $|k|^2$ weight remains to be required here.

The formal conclusion is existence of a graph element with exactly the given
value class, not a pointwise identity between chosen representatives. The graph
has the maximum norm defined in [[Torus-Sobolev-Space]]; this theorem asserts
membership, not equality with a Fourier-defined Hilbert norm. Lean states
`Summable` explicitly, so a divergent series cannot satisfy the condition by
the default value of an infinite sum. Fourier coefficients are genuine
integrals since $L^2\subseteq L^1$ on this probability space. Dimension zero is
included: the weighted sequence vanishes and the gradient tuple is empty.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`

**Lean:** `AnalysisBase.Sobolev.torus_h1_fourier_characterization`, in `AnalysisBase.Sobolev.TorusFourier`

```lean
AnalysisBase.Sobolev.torus_h1_fourier_characterization {d : ℕ}
  (u : ↥(MeasureTheory.Lp ℝ 2 (AnalysisBase.Domains.torusMeasure d))) :
  (∃ v, AnalysisBase.Sobolev.Torus.value v = u) ↔
    Summable fun k => (∑ i, ↑(k i) ^ 2) * ‖UnitAddTorus.mFourierCoeff (fun x => ↑(↑↑u x)) k‖ ^ 2
```

**Proof record:** [[Torus-H1-Fourier-Characterization.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
