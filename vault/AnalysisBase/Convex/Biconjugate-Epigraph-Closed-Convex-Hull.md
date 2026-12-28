---
type: "theorem"
title: "Epigraph of the biconjugate as closed convex hull"
summary: "For a function admitting a continuous affine minorant, the real epigraph of its restricted biconjugate equals the closure of the convex hull of its real epigraph."
tags: ["analysis", "convex-analysis", "duality", "biconjugate"]
aliases: []
lean: ["AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull"]
challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space and let $F : E \to \overline{\mathbb{R}}$ admit a continuous affine minorant, i.e., there exist $p \in E^*$ and $c \in \mathbb{R}$ such that $p(x) - c \le F(x)$ for all $x \in E$.
Let $F^{**} \circ J_E : E \to \overline{\mathbb{R}}$ denote the restriction of the double [[Fenchel-Conjugate]] of $F$ along the canonical embedding $J_E : E \to E^{**}$.
Then
$$
\{ (x, t) \in E \times \mathbb{R} : F^{**}(J_E(x)) \le t \}
= \overline{\operatorname{co}} \{ (x, t) \in E \times \mathbb{R} : F(x) \le t \}.
$$

## Why it matters

This geometric characterization identifies the $\Gamma$-regularization (biconjugate) of a nonconvex function with the closed convex hull of its epigraph, which is central to relaxation of nonconvex variational problems.

## Proof idea

If $F \equiv +\infty$, then $F^* \equiv -\infty$, $F^{**} \circ J_E \equiv +\infty$, and both sides are empty. Otherwise $F$ is proper; let $K := \overline{\operatorname{co}}(\operatorname{epi} F)$ and define $k(x) := \inf \{ t \in \mathbb{R} : (x, t) \in K \}$. The continuous affine minorant ensures $k$ never takes $-\infty$, upward stability of $K$ gives $\operatorname{epi} k = K$, so $k$ is proper, convex, and lower semicontinuous with $k \le F$. Since $F^{**} \circ J_E$ is the greatest proper convex lower semicontinuous minorant of $F$, we have $k \le F^{**} \circ J_E \le F$, whence $\operatorname{epi}(F^{**} \circ J_E) = K$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §3.2, Proposition I.3.2, printed p. 16 (combined with Proposition I.4.1 identifying the $\Gamma$-regularization with $F^{**}$).

Lean represents $\overline{\mathbb{R}}$ by `EReal` and uses the real epigraph in $E \times \mathbb{R}$ (matching Definition I.1.4, p. 7). The continuous affine minorant hypothesis automatically rules out $F(x) = -\infty$ everywhere while permitting $F \equiv +\infty$ (which belongs to $\Gamma(E)$).

Vacuity check: the continuous affine minorant hypothesis is satisfiable and non-degenerate; both sides are genuine sets in $E \times \mathbb{R}$ with no `toReal` or division fallbacks.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition I.3.2 for a real locally convex Hausdorff space $V$ in duality with $V^*$ (the standing setting of Chapter I), with the closure taken in the weak topology. This note proves only the case in which $E$ is a real normed space and $E^*$ is its continuous dual; there the weak and the norm closure of a convex set agree by Hahn–Banach, so the closure in the Statement is the norm closure. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.EkelandTemamComplements`

**Lean:** `AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull`, in `AnalysisBase.Convex.EkelandTemamComplements`

```lean
AnalysisBase.Convex.real_epigraph_biconjugate_eq_closure_convexHull.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → EReal)
  (ha : ∃ p c, ∀ (x : E), ↑(p x - c) ≤ F x) :
  {q |
      AnalysisBase.Convex.conjugate (AnalysisBase.Convex.conjugate F)
          ((NormedSpace.inclusionInDoubleDual ℝ E) q.1) ≤
        ↑q.2} =
    closure ((convexHull ℝ) {q | F q.1 ≤ ↑q.2})
```

**Proof record:** [[Biconjugate-Epigraph-Closed-Convex-Hull.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
