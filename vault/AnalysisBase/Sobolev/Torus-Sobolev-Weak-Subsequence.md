---
type: "theorem"
title: "Weak sequential compactness in the torus Sobolev space"
summary: "For 1 < p < ∞, every bounded sequence in the torus Sobolev space has a subsequence converging weakly to a Sobolev element."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-SOBOLEV-WEAK-SUBSEQUENCE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$ and $1 < p < \infty$. Every norm-bounded sequence $(u_n)$ in the [[Torus-Sobolev-Space|Sobolev space]]
$W^{1,p}(\mathbb T^d)$ over [[Torus-Measure|normalized Haar measure]] has a strictly increasing subsequence $(u_{\varphi(n)})$ and an element
$v\in W^{1,p}(\mathbb T^d)$ with $F(u_{\varphi(n)})\to F(v)$ for every continuous linear
functional $F$ on $W^{1,p}(\mathbb T^d)$.

## Why it matters

This is the compactness step of the direct method on the torus.

## Proof idea

Apply [[Weak-Sequential-Compactness]] to the reflexive space of
[[Torus-Sobolev-Reflexivity]], whose dual is separable by
[[Torus-Sobolev-Dual-Separability]].

## Fidelity

Sobolev specialization of Brezis, Theorem 3.18, p. 69, using Proposition 9.1, p. 264.
This is weak sequential compactness in the Sobolev space; no strong compactness in $L^p$ is
claimed. At $p = \infty$ the theorem fails for $d \ge 1$ (compare Brezis 2011, Theorem 3.18, printed p. 69, and Proposition 9.1, printed p. 264): if $s : \mathbb R \to \mathbb R$ is the $1$-periodic sawtooth function with $s'(t) = \operatorname{sign}(\sin(2\pi t))$, then $u_n(x) = 2^{-n} s(2^n x_1)$ is bounded in $W^{1,\infty}(\mathbb T^d)$, while $D_1 u_n(x) = \operatorname{sign}(\sin(2^{n+1}\pi x_1))$ is the Rademacher sequence in $L^\infty(\mathbb T^d)$, which has no weakly convergent subsequence in $L^\infty(\mathbb T^d)$, so $(u_n)$ has no weakly convergent subsequence in $W^{1,\infty}(\mathbb T^d)$ because $D_1 : W^{1,\infty}(\mathbb T^d) \to L^\infty(\mathbb T^d)$ is continuous and linear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → ↥(AnalysisBase.Sobolev.Torus.W1p d p)}
  (hu : Bornology.IsBounded (Set.range u)) :
  ∃ v φ,
    StrictMono φ ∧
      ∀ (F : StrongDual ℝ ↥(AnalysisBase.Sobolev.Torus.W1p d p)),
        Filter.Tendsto (fun n => F (u (φ n))) Filter.atTop (nhds (F v))
```

**Proof record:** [[Torus-Sobolev-Weak-Subsequence.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
