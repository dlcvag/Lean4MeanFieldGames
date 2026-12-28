---
type: "theorem"
title: "Stampacchia's theorem"
summary: "A continuous coercive bilinear form gives a unique solution of the variational inequality on a closed convex set."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.existsUnique_stampacchia"]
challenge: "Challenges.AnalysisBase.Monotone.Stampacchia"
task: "STAMPACCHIA"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a real Hilbert space, let $a$ be a continuous bilinear form on $H$ that is coercive, so that $a(v, v) \ge c \Vert v \Vert^2$ for some $c > 0$, let $K \subseteq H$ be nonempty, closed and convex, and let $\varphi \in H'$. Then there is exactly one $u \in K$ with $a(u, v - u) \ge \varphi(v - u)$ for all $v \in K$.

## Why it matters

It's the linear model for the variational inequalities in this project, and it gives Lax–Milgram when $K = H$.

## Proof idea

Represent $a(u, \cdot)$ and $\varphi$ through Riesz, then find $u$ as a fixed point of $v \mapsto P_K(v - \rho(Av - f))$, a contraction for small $\rho > 0$, where $P_K$ is the projection onto $K$.

## Fidelity

This is Brezis (2011), Theorem 5.6, printed p. 138, in his setting. Coercivity is Mathlib's `IsCoercive`, which is Brezis's condition. The form isn't assumed symmetric, as in Brezis. Mathlib has Lax–Milgram as `IsCoercive.continuousLinearEquivOfBilin`, which is the case $K = H$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Stampacchia`

**Lean:** `AnalysisBase.Monotone.existsUnique_stampacchia`, in `AnalysisBase.Monotone.Stampacchia`

```lean
AnalysisBase.Monotone.existsUnique_stampacchia.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) {K : Set H}
  (hK : Convex ℝ K) (hKc : IsClosed K) (hKne : K.Nonempty) (φ : StrongDual ℝ H) :
  ∃! u, u ∈ K ∧ ∀ v ∈ K, φ (v - u) ≤ (a u) (v - u)
```

**Proof record:** [[Stampacchia.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
