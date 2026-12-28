---
type: "theorem"
title: "The Hopf–Lax formula for an initial datum infinite off a compact set (formula only)"
summary: "For L convex, K compact and nonempty, u_0 continuous on K and t > 0, the minimum over y in K of t L((x - y)/t) + u_0(y) is attained and equals the infimum over all y in R^n with u_0 replaced by +infinity off K."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_compact_isLeast", "PDEBase.HamiltonJacobi.hopfLax_compact_eq_iInf_withTop"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxEnvelope"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \to \mathbb{R}$ be convex, let $K \subset \mathbb{R}^n$ be compact and nonempty, let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be continuous on $K$, and let $x \in \mathbb{R}^n$ and $t > 0$. Then:

1. the set $\{ t L((x - y)/t) + u_0(y) \,:\, y \in K \}$ has a least element, so $\min_{y \in K} \{ t L((x - y)/t) + u_0(y) \}$ exists;
2. this minimum equals the infimum over all $y \in \mathbb{R}^n$, taken in $\mathbb{R} \cup \{ +\infty \}$, of $t L((x - y)/t) + u_0^K(y)$, where $u_0^K = u_0$ on $K$ and $u_0^K = +\infty$ off $K$.

## Why it matters

It is the Hopf–Lax formula for an initial datum that is infinite off a compact set, the "fundamental solutions" from which all solutions are built by infimum, in the book's discussion of the Hopf–Lax formula revisited.

## Proof idea

A convex function on $\mathbb{R}^n$ is continuous, so $y \mapsto t L((x - y)/t) + u_0(y)$ is continuous on the compact set $K$ and attains its minimum. Off $K$ the terms are $+\infty$, so the infimum over $\mathbb{R}^n$ is the minimum over $K$.

## Fidelity

1. Tran (2021), Corollary 2.37, `chapter2-HJ.tex`, lines 1442–1456, in the subsection on the Hopf–Lax formula revisited (lines 1382–1460).
2. Differences from the book:
   - **Restricted: formula only.** The book states that the solution of the Cauchy problem with initial datum $u_0^K$ is $u^K(x, t) = \min_{y \in K} \phi^y(x, t)$, where $\phi^y(x, t) = t L((x - y)/t) + u_0(y)$ for $t > 0$. The book does not define a solution with an initial datum taking the value $+\infty$ (recorded as imprecise in `docs/inventories/Tran2021.md`), so there is no solution property to formalize as stated. The Lean proves the two facts that give the formula a meaning: the minimum over $K$ is attained, and it is the Hopf–Lax infimum with the extended initial datum.
   - The book assumes the setting of Theorem 2.26 ($H$ convex and superlinear, $L = H^*$); the Lean needs only $L$ convex, and $u_0$ continuous on $K$ rather than in $\mathrm{BUC}(\mathbb{R}^n)$. The case $t = 0$ is not stated.
3. Vacuity check: the hypotheses are satisfiable, for example $L = 0$, $K = \{0\}$, $u_0 = 0$. The infimum in item 1 is over a nonempty compact image, hence genuine; the infimum in item 2 is in $\mathbb{R} \cup \{ +\infty \}$, where every infimum exists. The division by $t$ has $t > 0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Corollary 2.37.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxEnvelope`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_compact_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`

```lean
PDEBase.HamiltonJacobi.hopfLax_compact_isLeast {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → ℝ}
  (hL_conv : ConvexOn ℝ Set.univ L) {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K)
  (hK_ne : K.Nonempty) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ K)
  (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (_ht : 0 < t) :
  IsLeast ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K)
    (sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K))
```

**Proof record:** [[Hopf-Lax-Compact-Initial-Data.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
