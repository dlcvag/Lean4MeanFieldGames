---
type: "definition"
title: "Admissible test potential"
summary: "A continuously differentiable function on the closed rectangle with positive space derivative, equal to the reference potential on the boundary."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.IsTestPotential", "RankingMFPChallenge.IsTestPotential.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $m_0,m_T:\mathbb{R}\to\mathbb{R}$, and let $\eta$ be a function on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, with [[ABGU-Partial-Derivatives|space derivative]] $\eta_x$ taken within $\bar\Omega$. Then $\eta$ is an **admissible test potential** if:
- $\eta$ is continuously differentiable on $\bar\Omega$;
- $\eta_x(z)>0$ for every $z\in\bar\Omega$;
- $\eta=\varphi^0$ on the boundary $\partial\Omega$, where $\varphi^0$ is the [[ABGU-Reference-Potential|reference potential]].

## Why it matters

It is the class of test functions in the variational inequality of [[ABGU-Weak-Solution]].

## Fidelity

This is the test class of Definition 1.4 (`def:weak_solution`), `main.tex`, l. 373: $\eta\in\mathcal{C}^1(\bar\Omega)$ with $\eta_x>0$ and $\eta=\varphi^0$ on $\partial\Omega$.

- **Positivity** is on the closed rectangle (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **Regularity** is `ContDiffOn` on the closed rectangle (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2).
- **Not empty.** Under [[ABGU-Boundary-Data|Assumption 2]] and for $T>0$, $\varphi^0$ is itself an admissible test potential: its space derivative is a convex combination of $m_0$ and $m_T$.

**Point for the author.** Is $\eta_x>0$ in Definition 1.4 meant on the closed rectangle, as drafted?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.IsTestPotential`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.IsTestPotential (T : ℝ) (m₀ mT : ℝ → ℝ)
  (η : RankingMFPChallenge.SpaceTime → ℝ) : Prop
```

## Lean dependencies

- [[ABGU-Partial-Derivatives]]
- [[ABGU-Rectangle]]
- [[ABGU-Reference-Potential]]
<!-- generated:end -->
