---
type: "theorem"
title: "Convexity of Saddle-Point Components"
summary: "For a convex-concave function on convex sets A and B, the saddle-point projections A_0, B_0 and the saddle-point set A_0 x B_0 are convex."
tags: ["analysis", "convex", "saddle-points"]
aliases: ["Proposition VI.1.5 (convexity)"]
lean: ["AnalysisBase.Convex.convex_saddlePointComponents"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be real vector spaces, let $A \subseteq V$ and $B \subseteq Z$ be convex subsets, and let $L : V \to Z \to \mathbb{R}$. Suppose that $u \mapsto L(u, p)$ is convex on $A$ for every $p \in B$, and $p \mapsto L(u, p)$ is concave on $B$ for every $u \in A$. Define

$$A_0 = \{u \in A \mid \exists p \in B,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}$$

and

$$B_0 = \{p \in B \mid \exists u \in A,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}.$$

Then $A_0$, $B_0$, and $A_0 \times B_0$ are convex.

## Why it matters

Convexity of the primal and dual solution sets is a fundamental structural property of convex–concave minimax problems and Lagrangian duality.

## Proof idea

Given $u_1, u_2 \in A_0$ with witnesses $p_1, p_2 \in B$, the exchange property makes $(u_2, p_1)$ a saddle point. Convexity of $u \mapsto L(u, y)$ then shows that $(a u_1 + b u_2, p_1)$ is a saddle point for $a, b \ge 0$ with $a + b = 1$. The argument for $B_0$ is symmetric using concavity in $p$, and convexity of $A_0 \times B_0$ follows from the product of convex sets.

## Fidelity

This is the first assertion of Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.5, printed p. 169. The book's Chapter VI standing hypotheses (1.13)–(1.16) (reflexive Banach spaces, closedness, nonemptiness, semicontinuity) are not used in the proof and are omitted so the theorem holds in arbitrary real vector spaces. Vacuity check: hypotheses are satisfied by any bilinear saddle problem such as $L(u, p) = u p$ on $\mathbb{R} \times \mathbb{R}$, and no partial operations (`fderiv`, integrals, division) appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.convex_saddlePointComponents`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.convex_saddlePointComponents.{u_1, u_2} {V : Type u_1} {Z : Type u_2}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z] {A : Set V} {B : Set Z}
  (hA : Convex ℝ A) (hB : Convex ℝ B) (L : V → Z → ℝ)
  (hL_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => L u p)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => L u p) :
  have A₀ := {u | u ∈ A ∧ ∃ p ∈ B, IsSaddlePointOn A B L u p};
  have B₀ := {p | p ∈ B ∧ ∃ u ∈ A, IsSaddlePointOn A B L u p};
  Convex ℝ A₀ ∧ Convex ℝ B₀ ∧ Convex ℝ (A₀ ×ˢ B₀)
```

**Proof record:** [[Saddle-Point-Components-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
