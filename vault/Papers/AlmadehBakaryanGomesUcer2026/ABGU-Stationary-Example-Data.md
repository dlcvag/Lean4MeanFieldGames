---
type: "definition"
title: "The data of the stationary example"
summary: "The Hamiltonian and the density of the stationary instance of the paper's example of smooth solutions."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.exampleH", "RankingMFPChallenge.exampleDensity"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

The **example Hamiltonian** and the **example density** are
$$
H(x,p) := \frac{p^2}{2} + \frac{(8-3x)\,x}{5}, \qquad m(x) := \frac{8}{5} - \frac{6}{5}\,x .
$$

## Why it matters

They are the data of [[ABGU-Theorem-Example-Stationary]], which shows that the classical definitions and the hypotheses of the uniqueness theorem can be met.

## Fidelity

The paper's Example 2.5 (`ex:smooth_construction`, `main.tex`, l. 677 on) constructs smooth solutions from a chosen potential. These are the data of its stationary instance, chosen in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md` (question 5, accepted on 19 November 2026): the potential is $\varphi(t,x)=(8-3x)x/5$, with $\varphi_x = 8/5-6x/5$, positive on $[0,1]$ and of integral $1$.

**Point for the author.** The explicit instance is ours, within the family of Example 2.5. Is it an acceptable representative of the example?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.exampleH`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.exampleH (x p : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
