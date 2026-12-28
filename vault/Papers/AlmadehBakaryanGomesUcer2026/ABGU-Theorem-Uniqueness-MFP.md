---
type: "theorem"
title: "Uniqueness for the ranking planning problem (Corollary 1.3)"
summary: "Two classical solutions of the ranking planning problem with positive densities have the same density, and their value functions differ by a constant."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.uniqueness_mfp"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-UNIQUENESS-MFP"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T>0$, and $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $m_0,m_T:\mathbb{R}\to\mathbb{R}$ satisfy [[ABGU-Hamiltonian-Assumption|Assumption 1]] and [[ABGU-Boundary-Data|Assumption 2]]. Let $(u_1,m_1)$ and $(u_2,m_2)$ be [[ABGU-Classical-Solution|classical solutions of Problem 1]] on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, with $m_1>0$ and $m_2>0$ on $\bar\Omega$. Then $m_1=m_2$ on $\bar\Omega$, and there is a constant $c\in\mathbb{R}$ such that $u_1=u_2+c$ on $\bar\Omega$.

## Why it matters

It is the uniqueness statement for the game itself.

## Proof idea

The paper normalizes $u_i(0,0)=0$ by subtracting a constant, passes to the potentials $\varphi_i$ by the second part of the Linking Lemma ([[ABGU-Theorem-Linking-MFP-To-Potential]]), applies [[ABGU-Theorem-Uniqueness-Associated]], and reads $m_i=(\varphi_i)_x$ and $u_i$ from the reconstruction formula.

## Fidelity

This is Corollary 1.3 (`uniq. main prob.`), `main.tex`, l. 362–364.

- **"Up to an additive constant in $u$"** is stated as: the densities are equal, and $u_1=u_2+c$ for one constant $c$, at every point of the closed rectangle.
- **Positivity** $m_i>0$ is on the closed rectangle, as a hypothesis beside the definition, which has $m\ge0$ (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **$T>0$** is a hypothesis.

**Point for the author.** Is $m>0$ meant on the closed rectangle, as drafted?

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.uniqueness_mfp`, in `Papers.AlmadehBakaryanGomesUcer2026.UniquenessMFP`

```lean
RankingMFPChallenge.Theorems.uniqueness_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
  (hH : RankingMFPChallenge.HypothesisH H DpH) (hdata : RankingMFPChallenge.HypothesisData m₀ mT)
  (u₁ m₁ u₂ m₂ : RankingMFPChallenge.SpaceTime → ℝ)
  (h₁ : RankingMFPChallenge.IsClassicalMFP T H DpH m₀ mT u₁ m₁)
  (h₂ : RankingMFPChallenge.IsClassicalMFP T H DpH m₀ mT u₂ m₂)
  (hpos₁ : ∀ z ∈ RankingMFPChallenge.closedRect T, 0 < m₁ z)
  (hpos₂ : ∀ z ∈ RankingMFPChallenge.closedRect T, 0 < m₂ z) :
  Set.EqOn m₁ m₂ (RankingMFPChallenge.closedRect T) ∧
    ∃ c, ∀ z ∈ RankingMFPChallenge.closedRect T, u₁ z = u₂ z + c
```

**Proof record:** [[ABGU-Theorem-Uniqueness-MFP.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Rectangle]]
<!-- generated:end -->
