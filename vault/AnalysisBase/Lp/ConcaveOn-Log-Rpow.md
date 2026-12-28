---
type: "theorem"
title: "Concavity of powers of the logarithm on a half-line"
summary: "For p ≥ 1, the function z ↦ (log z)^p is concave on [exp(p - 1), ∞); in particular, for p > 1 there exists A in (0, 1) such that it is concave on (1/A, ∞)."
tags: ["analysis", "lp-spaces", "convex-analysis"]
aliases: []
lean: ["AnalysisBase.Lp.concaveOn_Ici_log_rpow", "AnalysisBase.Lp.exists_pos_concaveOn_log_rpow"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $p \in \mathbb{R}$.
- If $p \ge 1$, then the function $z \mapsto (\ln z)^p$ is concave on $[e^{p - 1}, \infty)$.
- If $p > 1$, then there exists $A \in (0, 1)$ such that the function $z \mapsto (\ln z)^p$ is concave on $\{z \in \mathbb{R} \mid z > 1 / A\}$.

## Why it matters

Concavity of $z \mapsto (\ln z)^p$ on a ray $[1 / A, \infty)$ allows Jensen's inequality to be applied to $\int (\ln(1 / m))^p \, d\mu$ in [[Log-Inverse-Density-Sublevel-Lp-Bound]], bounding $L^p$ norms of $\ln(1 / m)$ by $(\ln \int m^{-1})^p$.

## Proof idea

For $z > e^{p - 1}$, the second derivative of $f(z) = (\ln z)^p$ is
$$
f''(z) = p (\ln z)^{p - 2} z^{-2} \bigl((p - 1) - \ln z\bigr) \le 0,
$$
so $f$ is concave on $[e^{p - 1}, \infty)$ by continuity at the left endpoint and the second-derivative concavity criterion. For $p > 1$, taking $A = e^{1 - p} \in (0, 1)$ gives $1 / A = e^{p - 1}$ and concavity on $(1 / A, \infty)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Lemma 9.3, printed p. 84, together with the closed-ray form `concaveOn_Ici_log_rpow` needed for Jensen's inequality. The standing assumption $p > 1$ from Lemma 9.2 is made explicit (the claim is false for $p < 0$, e.g. at $p = -1$ where $(\ln z)^{-1}$ is strictly convex on $(1, \infty)$), and $A < 1$ is recorded explicitly.

Vacuity check: all hypotheses are elementary real inequalities and the intervals $[e^{p - 1}, \infty)$ and $(1 / A, \infty)$ are nonempty convex sets on which $\ln z > 0$.

## References

- [@GPV, Lemma 9.3, p. 84] generalized: the printed lemma asserts only the existence of some $A=A(p)>0$ such that $(\ln z)^p$ is concave for $z>1/A$, with $p>1$ as in the surrounding lemmas; this note also proves concavity on the explicit ray $[e^{p-1},\infty)$ for every $p\ge1$ and records $A<1$. Anchor: "Next, we present an auxiliary lemma".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.concaveOn_Ici_log_rpow`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.concaveOn_Ici_log_rpow {p : ℝ} (hp : 1 ≤ p) :
  ConcaveOn ℝ (Set.Ici (Real.exp (p - 1))) fun z => Real.log z ^ p
```

**Proof record:** [[ConcaveOn-Log-Rpow.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
