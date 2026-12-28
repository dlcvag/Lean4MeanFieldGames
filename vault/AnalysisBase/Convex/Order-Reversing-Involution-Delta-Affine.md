---
type: "theorem"
title: "An order-reversing involution exchanges delta-type and affine functions"
summary: "An order-reversing involution of Cvx(R^n) sends every delta-type function D_z + c to an affine function, and every affine function to a delta-type function."
tags: ["analysis", "convexity", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.orderReversingInvolution_deltaFn_exists_affineFn", "AnalysisBase.Convex.orderReversingInvolution_affineFn_exists_deltaFn"]
challenge: "Challenges.AnalysisBase.Convex.LegendreCharacterization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $T$ be an [[Order-Reversing-Involution]] of $\mathrm{Cvx}(\mathbb{R}^n)$ ([[Legendre-Characterization-Class]]). With the notation of [[Delta-And-Affine-Functions]]:

1. for every $z \in \mathbb{R}^n$ and $c \in \mathbb{R}$ there are $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$ with $T(D_z + c) = l_a + s$;
2. for every $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$ there are $z \in \mathbb{R}^n$ and $c \in \mathbb{R}$ with $T(l_a + s) = D_z + c$.

## Why it matters

It lets one define the maps $G_1(z, c) = (a, s)$ and $G_2(a, s) = (z, c)$ of $\mathbb{R}^{n+1}$, whose affinity is the heart of the proof of [[Legendre-Transform-Characterization]].

## Proof idea

If $T\phi = D_z + c$ and $\phi$ is not affine, $\phi$ has two affine minorants with different slopes; their images lie above $D_z + c$, so both are delta-type functions at $z$, and comparing their maximum with the smaller of them contradicts injectivity of $T$. For the second part, if $T$ of an affine function were finite at two points, the two delta-type functions at those points would be images of affine functions parallel to it, and ordering those leads to a contradiction. The two directions are symmetric because $T$ is its own inverse.

## Fidelity

Tran (2021), Lemma C.6, `appendix-L-characterization.tex`, lines 186–188, proof lines 191–230. The statement is the book's, on the corrected class (misprint 34). The book adds, after the proof, that the correspondence is one-to-one and onto; the Lean proves that separately for the parameter maps (`deltaToAffineMap_injective`, `deltaToAffineMap_surjective` in `AnalysisBase.Convex.LegendreCharacterizationLemmas.ParameterMaps`), outside this note.

Vacuity check: satisfiable by the Legendre transform, for which $(D_z + c)^* = l_z - c$ and $(l_a + s)^* = D_a - s$. No derivative, integral or division appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreCharacterization`

**Lean:** `AnalysisBase.Convex.orderReversingInvolution_deltaFn_exists_affineFn`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`

```lean
AnalysisBase.Convex.orderReversingInvolution_deltaFn_exists_affineFn {n : ℕ}
  {T : (EuclideanSpace ℝ (Fin n) → EReal) → EuclideanSpace ℝ (Fin n) → EReal}
  (hT : AnalysisBase.Convex.IsOrderReversingInvolution T) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
  ∃ a s, T (AnalysisBase.Convex.deltaFn z c) = AnalysisBase.Convex.affineFn a s
```

**Proof record:** [[Order-Reversing-Involution-Delta-Affine.proof]]

## Lean dependencies

- [[Delta-And-Affine-Functions]]
- [[Order-Reversing-Involution]]
<!-- generated:end -->
