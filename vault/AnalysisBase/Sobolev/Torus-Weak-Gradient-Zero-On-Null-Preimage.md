---
type: "theorem"
title: "Torus weak derivatives vanish over null sets of values"
summary: "For a torus Sobolev function, including p = infinity, every coordinate weak derivative vanishes almost everywhere on the preimage of any Lebesgue-null set."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_gradient_eq_zero_on_null_preimage"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusChainRule"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, $1\le p\le\infty$, and let $u$ belong to the
[[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$, with
[[Torus-Measure|normalized Haar measure]] $\mu$. Write $u(x)$ and $D_i u(x)$ for
representatives of its value and coordinate weak-derivative classes. Let
$N\subseteq\mathbb R$ have Lebesgue outer measure zero. Then for every coordinate
$i\in\{1,\ldots,d\}$,
$$
u(x)\in N\quad\Longrightarrow\quad D_i u(x)=0
$$
for $\mu$-almost every $x\in\mathbb T^d$.

## Why it matters

The exceptional set where a Lipschitz scalar function is not differentiable is
Lebesgue-null, but its preimage under $u$ need not be null. Vanishing of the weak
gradient on that preimage makes the derivative product in [[Torus-Lipschitz-Chain-Rule]]
well defined almost everywhere regardless of derivative values assigned there.

## Proof idea

First regard $u$ as an element of $W^{1,1}$. Enclose $N$ in decreasing open sets
$V_m$ whose Lebesgue measures tend to zero, and let $B=\bigcap_m V_m$. Approximate
each indicator of $V_m$ by bounded continuous functions and apply the $C^1$ chain
rule to their primitives. The weak-test identities give
$$
\left|\int_{\mathbb T^d}\mathbf 1_{V_m}(u)D_i u\,\varphi\,d\mu\right|
\le \mathcal L^1(V_m)\int_{\mathbb T^d}|D_i\varphi|\,d\mu.
$$
Dominated convergence shows that $\mathbf 1_B(u)D_i u$ is a weak derivative of zero.
Uniqueness of weak derivatives makes it zero almost everywhere. Since $N\subseteq B$,
the claimed implication follows, and the representatives transfer back to the original $u$.

## Fidelity

The source for the underlying chain-rule and locality methods is Evans and Gariepy,
*Measure Theory and Fine Properties of Functions*, revised edition (2015), §4.2.2,
Theorem 4.4(ii), (iv), printed p. 153 (proofs pp. 154–155). That theorem states a
$C^1$ chain rule and vanishing of the gradient on the zero set; it does not state
locality on the preimage of an arbitrary Lebesgue-null set. The result here is a
strengthening proved in this module, rather than a direct restatement of Theorem 4.4.

The setting changes from an open Euclidean domain with Lebesgue measure to the torus
with normalized Haar measure. The exponent range extends from the source's
$1\le p<\infty$ to $1\le p\le\infty$ by reduction to $W^{1,1}$ on this finite measure
space. Lean assumes only `volume N = 0`, with no separate measurability or Borel
hypothesis on $N$; the proof works through a measurable null superset. The conclusion
is an almost-everywhere implication for chosen value and gradient representatives,
not a claim that $u^{-1}(N)$ has measure zero. It is invariant under changes of those
representatives on null sets. Unlike the source's actual functions (Definition 4.2(iv),
p. 144), the project uses `Lp` classes. The source's compactly supported $C^1$ weak tests
(p. 143) become smooth periodic tests. The dimension may be zero, with no coordinates then.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`

**Lean:** `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_null_preimage`, in `AnalysisBase.Sobolev.TorusChainRule`

```lean
AnalysisBase.Sobolev.torus_gradient_eq_zero_on_null_preimage {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) {N : Set ℝ} (hN : MeasureTheory.volume N = 0)
  (i : Fin d) :
  ∀ᵐ (x : UnitAddTorus (Fin d)) ∂AnalysisBase.Domains.torusMeasure d,
    ↑↑(AnalysisBase.Sobolev.Torus.value u) x ∈ N →
      ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x = 0
```

**Proof record:** [[Torus-Weak-Gradient-Zero-On-Null-Preimage.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
