---
type: "theorem"
title: "The Lipschitz chain rule in torus Sobolev spaces"
summary: "For 1 ≤ p ≤ ∞, composition with any Lipschitz real function stays in the torus Sobolev space and has weak derivatives given by the chain rule."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_lipschitz_chain_rule"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusChainRule"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d\in\mathbb N$, $1\le p\le\infty$, and let $u$ belong to the
[[Torus-Sobolev-Space|Sobolev space]] $W^{1,p}(\mathbb T^d)$, with
[[Torus-Measure|normalized Haar measure]] $\mu$. Let $K\ge0$ be a finite real number,
and let $G:\mathbb R\to\mathbb R$ satisfy
$$
\lvert G(s)-G(t)\rvert\le K\lvert s-t\rvert\qquad(s,t\in\mathbb R).
$$
Write $w(x)$ and $D_i w(x)$ for representatives of the value and coordinate
weak-derivative classes of a Sobolev element $w$. Define $G'_0(t)$ to be the
ordinary derivative of $G$ at $t$ when it exists and zero otherwise. There exists
$v\in W^{1,p}(\mathbb T^d)$ such that
$$
v(x)=G(u(x))\qquad\text{for }\mu\text{-almost every }x,
$$
and, for every coordinate $i\in\{1,\ldots,d\}$,
$$
D_i v(x)=G'_0(u(x))D_i u(x)
\qquad\text{for }\mu\text{-almost every }x.
$$
No condition on $G(0)$ is imposed.

## Why it matters

This gives Sobolev control of nonsmooth nonlinear compositions, including absolute
values and truncations, which are used as test functions in nonlinear PDE estimates.

## Proof idea

Subtract $G(0)$ and approximate the resulting Lipschitz function by $C^1$ Steklov
averages, normalized to vanish at zero, with derivatives bounded by $K$. Apply the
$C^1$ chain rule to each approximation. Rademacher's theorem makes the
nondifferentiability set of $G$ Lebesgue-null. On its preimage,
[[Torus-Weak-Gradient-Zero-On-Null-Preimage]] makes every derivative product zero
almost everywhere; elsewhere the derivatives of the averages converge to $G'$.

The Lipschitz bounds give $L^p$ convergence of the values and derivative products
for finite $p$. Closedness of the weak-gradient graph produces the composed Sobolev
element. The Lean proof runs this argument at $p=1$ and transfers it to every
$p\le\infty$: the torus has measure $1$, so $u\in W^{1,1}(\mathbb T^d)$, the case
$p=1$ gives the weak derivative identity, and the bounds
$\lvert G(u)\rvert\le\lvert G(0)\rvert+K\lvert u\rvert$ and
$\lvert G'_0(u)D_iu\rvert\le K\lvert D_iu\rvert$ put the value and derivatives in
$L^p$. Adding back the constant $G(0)$ is permitted because the torus has finite
measure and constants have zero weak derivative.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §4.2.2, Theorem 4.4(ii), printed p. 153 (proof p. 154), assumes a $C^1$ scalar
function with bounded derivative and $G(0)=0$, for $1\le p<\infty$ on an open
Euclidean domain. The finite-measure remark on p. 153 removes $G(0)=0$. This result
adapts the setting to the normalized torus and extends the chain rule to arbitrary
globally Lipschitz scalar functions. It also covers $p=\infty$, beyond the source's
finite range, through the inclusion $W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$
on the finite-measure torus, as Antigravity's finding asked.

The conclusion is existence of a Sobolev graph element with the specified value and
coordinate-gradient classes, expressed as almost-everywhere equalities of chosen
representatives. The source keeps actual functions (Definition 4.2(iv), p. 144); its
compactly supported $C^1$ weak tests (p. 143) become smooth periodic tests in the torus
definition. The formal bound is `LipschitzWith K G`, with `K` a nonnegative real.
The symbol $G'_0$ in the Statement is exactly Mathlib's totalized `deriv G`, which is
zero at nondifferentiability points. That convention does not make the identity
vacuous: the weak gradient of $u$ vanishes almost everywhere on the preimage of the
exceptional set. The dimension may be zero; then only the value identity remains.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusChainRule`

**Lean:** `AnalysisBase.Sobolev.torus_lipschitz_chain_rule`, in `AnalysisBase.Sobolev.TorusChainRule`

```lean
AnalysisBase.Sobolev.torus_lipschitz_chain_rule {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) {G : ℝ → ℝ} {K : NNReal} (hG : LipschitzWith K G) :
  ∃ v,
    (↑↑(AnalysisBase.Sobolev.Torus.value v) =ᵐ[AnalysisBase.Domains.torusMeasure d] fun x =>
        G (↑↑(AnalysisBase.Sobolev.Torus.value u) x)) ∧
      ∀ (i : Fin d),
        ↑↑((AnalysisBase.Sobolev.Torus.gradient i) v) =ᵐ[AnalysisBase.Domains.torusMeasure d]
          fun x =>
          deriv G (↑↑(AnalysisBase.Sobolev.Torus.value u) x) *
            ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x
```

**Proof record:** [[Torus-Lipschitz-Chain-Rule.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
