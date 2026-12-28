---
type: "definition"
title: "Classical solution of the associated problem"
summary: "A twice continuously differentiable potential with positive space derivative solving the associated equation, equal to the reference potential on the boundary."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.IsClassicalPotential", "RankingMFPChallenge.IsClassicalPotential.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, $m_0,m_T:\mathbb{R}\to\mathbb{R}$, and let $\varphi$ be a function on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, with [[ABGU-Partial-Derivatives|partial derivatives]] taken within $\bar\Omega$. Write $F_j[\varphi]$, $F_m[\varphi]$ for the [[ABGU-Perspective-Function|derivatives of the perspective function along $\varphi$]], and $\varphi^0$ for the [[ABGU-Reference-Potential|reference potential]]. Then $\varphi$ is a **classical solution of Problem 2 with $\varphi_x>0$** if:
- $\varphi$ is twice continuously differentiable on $\bar\Omega$;
- $\varphi_x(z)>0$ for every $z\in\bar\Omega$;
- for every $(t,x)\in\Omega$, the function $s\mapsto F_j[\varphi](s,x)$ is differentiable at $t$ with derivative $a$, the function $y\mapsto F_m[\varphi](t,y)$ is differentiable at $x$ with derivative $b$, and
$$a - b - \varphi_x(t,x) = 0;$$
- $\varphi=\varphi^0$ on the boundary $\partial\Omega$.

## Why it matters

It is the solution concept of [[ABGU-Theorem-Uniqueness-Associated]], of the Linking Lemma, and of [[ABGU-Theorem-Example-Stationary]].

## Fidelity

This is Problem 2 (`associated problem`), `main.tex`, l. 334–343, with the classical regularity and the positivity $\varphi_x>0$ of Theorem 1.2 and Lemma 2.4.

- **Positivity is part of the definition.** Problem 2 asks for $\varphi_x\ge0$, and the theorems for $\varphi_x>0$. The Lean puts $\varphi_x>0$ on the closed rectangle into the definition, because $F_j$ and $F_m$ mean nothing where $\varphi_x=0$ (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **The equation.** The paper's $(F_j)_t+(-F_m)_x-\varphi_x=0$ is stated as $a-b-\varphi_x=0$ with $a$, $b$ the two derivatives, which are asked to exist, with witnesses.
- **Regularity.** $\mathcal{C}^2(\bar\Omega)$ is `ContDiffOn` on the closed rectangle (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2).
- **Boundary.** Equality with $\varphi^0$ at every point of $\partial\Omega$, corners included.

**Point for the author.** Is $\varphi_x>0$ in Theorem 1.2 and Lemma 2.4 meant on the closed rectangle, as drafted?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.IsClassicalPotential`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.IsClassicalPotential (T : ℝ) (H : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
  (φ : RankingMFPChallenge.SpaceTime → ℝ) : Prop
```

## Lean dependencies

- [[ABGU-Partial-Derivatives]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Rectangle]]
- [[ABGU-Reference-Potential]]
<!-- generated:end -->
