---
type: "theorem"
title: "Existence of weak solutions (Theorem 1.6)"
summary: "Under the four assumptions, the associated problem has a weak solution of bounded variation."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.existence_weak"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-EXISTENCE-WEAK"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T>0$, and $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $m_0,m_T:\mathbb{R}\to\mathbb{R}$ satisfy [[ABGU-Hamiltonian-Assumption|Assumption 1]] and [[ABGU-Boundary-Data|Assumption 2]]. Assume also [[ABGU-Lagrangian-Growth|Assumption 3]] and [[ABGU-Lagrangian-Lower-Bound|Assumption 4]] for $H$. Then there is a function $\varphi$ on [[ABGU-Rectangle|space-time]] that is a [[ABGU-Weak-Solution|weak solution of Problem 2]].

## Why it matters

It is the paper's main existence result.

## Proof idea

The paper (`main.tex`, Section 3) writes the associated problem as a monotone operator on $\varphi^0+W^{1,q}_0(\Omega)$, adds a $q$-Laplacian regularization, and obtains regularized solutions from the abstract existence theorem for monotone, coercive, hemicontinuous operators (Corollary 3.17). A priori estimates (Proposition 3.19) give compactness in $BV$ (Corollary 3.20), the limit attains the traces (Proposition 3.21), and Minty's method passes to the limit in the variational inequality (Proposition 3.22).

## Fidelity

This is Theorem 1.6 (`Existence theorem`), `main.tex`, l. 400–402.

- **Assumptions 3 and 4** are structures carrying their constants, so the theorem takes one argument for each.
- **$T>0$** is a hypothesis.
- **Not met trivially.** The reference potential $\varphi^0$ satisfies the variational inequality only in special cases, so the statement is not met by a default function (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, vacuity audit, item 10).
- **Divergences** of [[ABGU-Weak-Solution]] and [[ABGU-BV-Rectangle]] apply: traces through the Gauss–Green formula, and measures as witnesses.

**Point for the author.** The trace conditions of Definition 1.4, read through the Gauss–Green formula (see [[ABGU-BV-Rectangle]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.existence_weak`, in `Papers.AlmadehBakaryanGomesUcer2026.Existence.Main`

```lean
RankingMFPChallenge.Theorems.existence_weak (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
  (hH : RankingMFPChallenge.HypothesisH H DpH) (hdata : RankingMFPChallenge.HypothesisData m₀ mT)
  (hgrowth : RankingMFPChallenge.HypothesisLGrowth H)
  (hlower : RankingMFPChallenge.HypothesisLLowerBound H) :
  ∃ φ, RankingMFPChallenge.IsWeakSolution T H m₀ mT φ
```

**Proof record:** [[ABGU-Theorem-Existence-Weak.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Lagrangian-Growth]]
- [[ABGU-Lagrangian-Lower-Bound]]
- [[ABGU-Rectangle]]
- [[ABGU-Weak-Solution]]
<!-- generated:end -->
