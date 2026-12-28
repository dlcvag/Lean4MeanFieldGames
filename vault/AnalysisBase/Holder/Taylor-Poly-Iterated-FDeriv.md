---
type: "theorem"
title: "Derivatives and jets of the Taylor polynomial"
summary: "The order-k Taylor polynomial of u at x₀ is smooth, equals u(x₀) at x₀, has the same diagonal jets as u at x₀ up to order k, has constant k-th derivative, and its derivatives of order greater than k vanish."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.contDiff_taylorPoly", "AnalysisBase.Holder.iteratedFDeriv_taylorPoly_eq_zero", "AnalysisBase.Holder.iteratedFDeriv_taylorPoly_succ", "AnalysisBase.Holder.iteratedFDeriv_taylorPoly_const", "AnalysisBase.Holder.iteratedFDeriv_taylorPoly_const_diag", "AnalysisBase.Holder.iteratedFDeriv_taylorPoly_diag", "AnalysisBase.Holder.taylorPoly_self", "AnalysisBase.Holder.taylorPoly_add_smul"]
challenge: "Challenges.AnalysisBase.Holder.TaylorJets"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ and $F$ be real normed spaces, $u : E \to F$ an arbitrary function, $x_0 \in E$, $k \in \mathbb{N}$, and let $T = T_k u(x_0; \cdot)$ be the Taylor polynomial of [[Taylor-Poly]]. Then:

1. $T$ is of class $C^n$ for every $n \in \mathbb{N} \cup \{\infty, \omega\}$, where $C^\omega$ means analytic, and $T(x_0) = u(x_0)$.
2. $D^m T(x) = 0$ for every $x \in E$ and every $m > k$, in particular for $m = k + 1$.
3. $D^k T(x) = D^k T(x_0)$ for every $x \in E$, and $D^k T(x)[w, \dots, w] = D^k u(x_0)[w, \dots, w]$ for all $x, w \in E$.
4. For every $i \le k$ and $w \in E$, $D^i T(x_0)[w, \dots, w] = D^i u(x_0)[w, \dots, w]$.
5. For $w \in E$ and $s \in \mathbb{R}$,
$$T(x_0 + s w) = \sum_{j=0}^{k} \frac{s^j}{j!}\, D^j u(x_0)[w, \dots, w].$$

## Why it matters

These are the properties of the polynomial that the remainder estimates [[Taylor-Poly-Remainder-Bound]] and [[Taylor-Poly-Remainder-Holder]] use, and that say it is the right approximant: it matches the jet of $u$ at $x_0$ on the diagonal.

## Proof idea

Each summand is a constant multiple of the diagonal of a continuous $j$-linear map, which is smooth and has vanishing derivatives of order above $j$. Summing gives the smoothness and the vanishing of part 2. For part 5, homogeneity of each $j$-linear map pulls $s^j$ out. Part 4 then differentiates part 5 $i$ times in $s$ at $0$ and uses the ray formula of [[Iterated-Deriv-Comp-Add-Smul]]; the case $i = 0$ gives $T(x_0) = u(x_0)$. For part 3, $D^{k+1}T = 0$ makes $D^k T$ constant, and its diagonal values are those of part 4 with $i = k$.

## Fidelity

These are standard properties of the Taylor polynomial, and the list of them is the project's. This is a project lemma: it has no printed source. No hypothesis on $u$ is needed, since the polynomial is built from the junk-valued derivatives and the statements are about it. They are not vacuous: when $u$ is $C^k$ near $x_0$ they are the intended facts. The Lean statement is only about diagonal values in part 4, not the full multilinear maps: equality of $D^i T(x_0)$ and $D^i u(x_0)$ as multilinear maps would need symmetry of $D^i u(x_0)$ and isn't claimed or proved.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets`

**Lean:** `AnalysisBase.Holder.contDiff_taylorPoly`, in `AnalysisBase.Holder.TaylorJets`

```lean
AnalysisBase.Holder.contDiff_taylorPoly.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
  (u : E → F) (x₀ : E) {n : WithTop ℕ∞} : ContDiff ℝ n (AnalysisBase.Holder.taylorPoly k u x₀)
```

**Proof record:** [[Taylor-Poly-Iterated-FDeriv.proof]]

## Lean dependencies

- [[Taylor-Poly]]
<!-- generated:end -->
