---
type: "theorem"
title: "Uniqueness for the associated problem (Theorem 1.2)"
summary: "Two classical solutions of the associated problem with positive space derivative coincide."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.uniqueness_associated"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-UNIQUENESS-ASSOCIATED"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T>0$, and $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $m_0,m_T:\mathbb{R}\to\mathbb{R}$ satisfy [[ABGU-Hamiltonian-Assumption|Assumption 1]] and [[ABGU-Boundary-Data|Assumption 2]]. Let $\varphi_1,\varphi_2$ be functions on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, each a [[ABGU-Classical-Potential|classical solution of Problem 2 with positive space derivative]]. Then $\varphi_1=\varphi_2$ on $\bar\Omega$.

## Why it matters

It is the paper's first main result, and [[ABGU-Theorem-Uniqueness-MFP]] follows from it through the Linking Lemma.

## Proof idea

The paper (`main.tex`, l. 631–659) subtracts the two equations, tests the difference against $\varphi_2-\varphi_1$, which vanishes on $\partial\Omega$, and integrates by parts; the ranking term integrates to zero. With $v_i=-(\varphi_i)_t/(\varphi_i)_x$, the remaining integrand is a sum of two terms, each $(\varphi_i)_x$ times the gap in the tangent inequality of $L(x,\cdot)$, so it is nonnegative and must vanish. Strict convexity of $L(x,\cdot)$ gives $v_1=v_2$, the equation then gives equal space derivatives, hence equal gradients, and the boundary condition gives equality.

## Fidelity

This is Theorem 1.2 (`uniq. assoc. prob.`), `main.tex`, l. 358–360.

- **"At most one"** is stated as: any two such solutions are equal at every point of the closed rectangle.
- **Positivity** $\varphi_x>0$ is on the closed rectangle, inside [[ABGU-Classical-Potential]] (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **$T>0$** is a hypothesis; the paper has it implicitly.
- **Regularity** is within the closed rectangle (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2), which is the weaker hypothesis and so the stronger theorem.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.uniqueness_associated`, in `Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated`

```lean
RankingMFPChallenge.Theorems.uniqueness_associated (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
  (m₀ mT : ℝ → ℝ) (hH : RankingMFPChallenge.HypothesisH H DpH)
  (hdata : RankingMFPChallenge.HypothesisData m₀ mT) (φ₁ φ₂ : RankingMFPChallenge.SpaceTime → ℝ)
  (h₁ : RankingMFPChallenge.IsClassicalPotential T H m₀ mT φ₁)
  (h₂ : RankingMFPChallenge.IsClassicalPotential T H m₀ mT φ₂) :
  Set.EqOn φ₁ φ₂ (RankingMFPChallenge.closedRect T)
```

**Proof record:** [[ABGU-Theorem-Uniqueness-Associated.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Rectangle]]
<!-- generated:end -->
