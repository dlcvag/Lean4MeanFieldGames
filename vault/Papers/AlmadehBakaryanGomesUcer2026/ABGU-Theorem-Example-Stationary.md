---
type: "theorem"
title: "The stationary example (Example 2.5)"
summary: "For an explicit quadratic Hamiltonian and an affine density, the assumptions hold and an explicit potential is a classical solution of the associated problem."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.example_stationary"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-EXAMPLE-STATIONARY"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ and $m$ be the [[ABGU-Stationary-Example-Data|example Hamiltonian and density]], and $D_pH(x,p):=p$. Then:
- $(H,D_pH)$ satisfies [[ABGU-Hamiltonian-Assumption|Assumption 1]];
- $(m,m)$ satisfies [[ABGU-Boundary-Data|Assumption 2]];
- for $T=1$ and $m_0=m_T=m$, the function
$$\varphi(t,x) := \frac{(8-3x)\,x}{5}$$
on [[ABGU-Rectangle|space-time]] is a [[ABGU-Classical-Potential|classical solution of Problem 2 with positive space derivative]].

## Why it matters

It shows that the hypotheses of [[ABGU-Theorem-Uniqueness-Associated]] and [[ABGU-Theorem-Linking-Potential-To-MFP]] can be met together, so those theorems are not empty.

## Proof idea

Here $L(x,v)=v^2/2-(8-3x)x/5$, and along the time-independent $\varphi$ one has $F_j[\varphi]=0$ and $F_m[\varphi](t,x)=L(x,0)=-(8-3x)x/5$, so the equation reads $0+(8-6x)/5-\varphi_x=0$. The boundary condition holds because $\varphi^0(t,x)=\int_0^x m=\varphi(t,x)$ when $m_0=m_T$.

## Fidelity

The paper's Example 2.5 (`ex:smooth_construction`, `main.tex`, l. 677 on) gives a construction of smooth solutions. This theorem is one explicit stationary instance of it, with $T=1$, and is not a statement of the paper (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 5, accepted on 19 November 2026).

- **Why it is a target.** It is the non-vacuity check for the classical definitions.
- **$D_pH$** is given as $(x,p)\mapsto p$.

**Point for the author.** The explicit instance is ours. Is it an acceptable representative of Example 2.5?

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.example_stationary`, in `Papers.AlmadehBakaryanGomesUcer2026.Example`

```lean
RankingMFPChallenge.Theorems.example_stationary :
  (RankingMFPChallenge.HypothesisH RankingMFPChallenge.exampleH fun x p => p) ∧
    RankingMFPChallenge.HypothesisData RankingMFPChallenge.exampleDensity
        RankingMFPChallenge.exampleDensity ∧
      RankingMFPChallenge.IsClassicalPotential 1 RankingMFPChallenge.exampleH
        RankingMFPChallenge.exampleDensity RankingMFPChallenge.exampleDensity fun z =>
        (8 - 3 * z.2) * z.2 / 5
```

**Proof record:** [[ABGU-Theorem-Example-Stationary.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Rectangle]]
- [[ABGU-Stationary-Example-Data]]
<!-- generated:end -->
