---
type: "theorem"
title: "Uniqueness of the Dual Saddle-Point Component under Strict Concavity"
summary: "If p |-> L(u, p) is strictly concave on B for every u in A, then the dual saddle-point projection B_0 contains at most one point."
tags: ["analysis", "convex", "saddle-points"]
aliases: ["Proposition VI.1.5 (dual uniqueness)"]
lean: ["AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a type, let $Z$ be a real vector space, let $A \subseteq V$ and $B \subseteq Z$ be subsets, and let $L : V \to Z \to \mathbb{R}$. Suppose that $p \mapsto L(u, p)$ is strictly concave on $B$ for every $u \in A$. Then the dual saddle-point projection

$$B_0 = \{p \in B \mid \exists u \in A,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}$$

contains at most one point.

## Why it matters

Strict concavity in the dual variable yields uniqueness of the dual saddle-point component whenever a saddle point exists.

## Proof idea

Suppose $p_1, p_2 \in B_0$ are distinct with witnesses $u_1, u_2 \in A$. By the exchange property $(u_1, p_2)$ is also a saddle point, so $L(u_1, p_1) = L(u_1, p_2)$. Evaluating at the midpoint $\tfrac{1}{2}(p_1 + p_2) \in B$ gives a strict increase by strict concavity, contradicting the saddle-point inequality for $(u_1, p_1)$.

## Fidelity

This is the second sentence of Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.5, printed p. 169. Unused standing hypotheses (1.13)–(1.16) are omitted; $V$ needs no vector-space structure. Vacuity check: satisfied by $L(u, p) = u^2 - p^2$ on $\mathbb{R} \times \mathbb{R}$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn.{u_1, u_2} {V : Type u_1}
  {Z : Type u_2} [AddCommGroup Z] [Module ℝ Z] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
  (hstrict : ∀ u ∈ A, StrictConcaveOn ℝ B fun p => L u p) :
  {p | p ∈ B ∧ ∃ u ∈ A, IsSaddlePointOn A B L u p}.Subsingleton
```

**Proof record:** [[Saddle-Point-Second-Unique-Of-Strict-Concave.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
