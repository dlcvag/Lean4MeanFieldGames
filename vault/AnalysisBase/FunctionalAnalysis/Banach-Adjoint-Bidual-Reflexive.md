---
type: "theorem"
title: "Density of $D(A^*)$ and bidual identity $A^{**} = A$ on reflexive spaces"
summary: "For a densely defined closed linear operator $A$ between reflexive real Banach spaces, $D(A^*)$ is norm-dense in $F^*$ and $A^{**}$ identifies with $A$ under the canonical bidual embeddings."
tags: ["analysis", "functional-analysis", "unbounded-operators", "reflexivity"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.banachAdjoint_domain_dense_of_reflexive", "AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_graph_eq", "AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be real normed spaces (with canonical bidual embeddings $J_E : E \to E^{**}$ and $J_F : F \to F^{**}$) and let $A : D(A) \subseteq E \to F$ be a densely defined closed linear operator, with [[Banach-Adjoint|Banach-space adjoint]] $A^*$.

1. If $F$ is reflexive (i.e., $J_F$ is surjective), then $D(A^*)$ is norm-dense in $F^*$.
2. If both $E$ and $F$ are reflexive, then the graph of the double adjoint $A^{**}$ equals the image of the graph of $A$ under $J_E \times J_F$:
   $$
   G(A^{**}) = (J_E \times J_F)\bigl(G(A)\bigr).
   $$
3. In particular, when $E$ and $F$ are reflexive real Banach spaces, $D(A^*)$ is dense in $F^*$, an element $u \in E$ belongs to $D(A)$ if and only if $J_E u \in D(A^{**})$, and for every $u \in D(A)$, $A^{**}(J_E u) = J_F(A u)$.

## Why it matters

Guarantees that the double adjoint $A^{**}$ of a closed densely defined operator on reflexive Banach spaces (such as $L^p$ for $1 < p < \infty$) is well-defined and recovers $A$, a key duality tool for unbounded PDE operators.

## Proof idea

Using Hahn–Banach separation on the closed graph $G(A) \subseteq E \times F$ together with $\mathcal{I}(G(A^*)) = G(A)^\perp$, any functional in $F^{**}$ vanishing on $D(A^*)$ must vanish identically, giving density of $D(A^*)$ in $F^*$. Applying the graph-annihilator identity a second time to $A^*$ and using reflexivity of $E$ and $F$ yields $G(A^{**}) = (J_E \times J_F)(G(A))$ and the domain/value identification.

## Fidelity

This is Brezis (2011), Theorem 3.24, printed p. 72 (with part 1 also in Section 2.6, Remark 15, printed p. 44). Because `StrongDual ℝ (StrongDual ℝ E)` and `E` are distinct types in Lean, $A^{**} = A$ is stated explicitly via `NormedSpace.inclusionInDoubleDual`. The challenge `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint` states the target independently.

Vacuity check: `hA_dense` ensures `banachAdjoint A` takes its genuine branch, and part (1) guarantees `Dense (banachAdjoint A).domain` so `banachAdjoint (banachAdjoint A)` also takes its genuine branch; satisfied by any bounded operator on a reflexive Banach space.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.BanachAdjoint`

**Lean:** `AnalysisBase.FunctionalAnalysis.banachAdjoint_domain_dense_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjointReflexive`

```lean
AnalysisBase.FunctionalAnalysis.banachAdjoint_domain_dense_of_reflexive.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : E →ₗ.[ℝ] F} (hA_dense : Dense ↑A.domain) (hA_closed : A.IsClosed)
  (hF : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ F)) :
  Dense ↑(AnalysisBase.FunctionalAnalysis.banachAdjoint A).domain
```

**Proof record:** [[Banach-Adjoint-Bidual-Reflexive.proof]]

## Lean dependencies

- [[Banach-Adjoint]]
<!-- generated:end -->
