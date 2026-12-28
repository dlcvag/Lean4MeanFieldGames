---
type: "theorem"
title: "Uniqueness of the Primal Saddle-Point Component under Strict Convexity"
summary: "If u |-> L(u, p) is strictly convex on A for every p in B, then the primal saddle-point projection A_0 contains at most one point."
tags: ["analysis", "convex", "saddle-points"]
aliases: ["Proposition VI.1.5 (primal uniqueness)"]
lean: ["AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a real vector space, let $Z$ be a type, let $A \subseteq V$ and $B \subseteq Z$ be subsets, and let $L : V \to Z \to \mathbb{R}$. Suppose that $u \mapsto L(u, p)$ is strictly convex on $A$ for every $p \in B$. Then the primal saddle-point projection

$$A_0 = \{u \in A \mid \exists p \in B,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}$$

contains at most one point.

## Why it matters

Strict convexity in the primal variable immediately yields uniqueness of the primal saddle-point component whenever a saddle point exists.

## Proof idea

Suppose $u_1, u_2 \in A_0$ are distinct with witnesses $p_1, p_2 \in B$. By the exchange property $(u_2, p_1)$ is also a saddle point, so $L(u_1, p_1) = L(u_2, p_1)$. Evaluating at the midpoint $\tfrac{1}{2}(u_1 + u_2) \in A$ gives a strict decrease by strict convexity, contradicting the saddle-point inequality for $(u_1, p_1)$.

## Fidelity

This is the third sentence of Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.5, printed p. 169. It corrects a misprint in the printed statement, which writes $\mathscr{A}$ instead of $\mathscr{A}_0$ (confirmed by the proof on the same page). Unused standing hypotheses (1.13)–(1.16) are omitted; $Z$ needs no vector-space structure. Note that `Subsingleton` cannot be strengthened to existence: $L(u, p) = e^u - e^{-p}$ on $\mathbb{R} \times \mathbb{R}$ has no saddle point. Vacuity check: satisfied by $L(u, p) = u^2 - p^2$ on $\mathbb{R} \times \mathbb{R}$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn.{u_1, u_2} {V : Type u_1}
  {Z : Type u_2} [AddCommGroup V] [Module ℝ V] {A : Set V} {B : Set Z} (L : V → Z → ℝ)
  (hstrict : ∀ p ∈ B, StrictConvexOn ℝ A fun u => L u p) :
  {u | u ∈ A ∧ ∃ p ∈ B, IsSaddlePointOn A B L u p}.Subsingleton
```

**Proof record:** [[Saddle-Point-First-Unique-Of-Strict-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
