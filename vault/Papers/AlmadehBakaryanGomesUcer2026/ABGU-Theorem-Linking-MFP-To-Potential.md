---
type: "theorem"
title: "Linking Lemma, from the game to the potential (Lemma 2.4 (ii))"
summary: "A classical solution of the ranking planning problem with positive density, normalized at the origin, comes from a classical solution of the associated problem."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.linking_mfp_to_potential"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-LINKING-MFP-TO-POTENTIAL"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T>0$, and $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $m_0,m_T:\mathbb{R}\to\mathbb{R}$ satisfy [[ABGU-Hamiltonian-Assumption|Assumption 1]] and [[ABGU-Boundary-Data|Assumption 2]]. Let $(u,m)$ be a [[ABGU-Classical-Solution|classical solution of Problem 1]] on the [[ABGU-Rectangle|closed rectangle]] $\bar\Omega$, with $m>0$ on $\bar\Omega$ and $u(0,0)=0$. Then there is a [[ABGU-Classical-Potential|classical solution $\varphi$ of Problem 2 with positive space derivative]] such that, on $\bar\Omega$, $m=\varphi_x$, the [[ABGU-Partial-Derivatives|space derivative]] of $\varphi$, and $u=u_\varphi$, the [[ABGU-Reconstructed-Value|reconstructed value function]].

## Why it matters

It is the other half of the equivalence, and the step that transfers uniqueness from the potential to the game in [[ABGU-Theorem-Uniqueness-MFP]].

## Proof idea

The paper (`main.tex`, l. 577–627) reads the transport equation as the compatibility condition of the system $\varphi_x=m$, $\varphi_t=m\,D_pH(x,u_x)$ (`potential function`), and obtains $\varphi$ from the Poincaré lemma on the simply connected $\Omega$. The planning and zero-flux conditions give $\varphi=\varphi^0$ on $\partial\Omega$ after fixing the additive constant, the Legendre relations turn the Hamilton–Jacobi equation into the associated equation, and the normalization $u(0,0)=0$ fixes the time-integral term of the reconstruction.

## Fidelity

This is part 2 of Lemma 2.4 (`Linking Lemma`), `main.tex`, l. 494 on.

- **Existential.** The paper obtains $\varphi$ from the Poincaré lemma, through `potential function`; the Lean asserts that some $\varphi$ exists with the stated properties.
- **Normalization** $u(0,0)=0$ is a hypothesis, as in the paper.
- **Positivity** $m>0$ is on the closed rectangle (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 1).
- **$\varphi$ twice continuously differentiable.** With $m$ only $\mathcal{C}^1$, this uses $\varphi_t=m\,D_pH(x,u_x)$ with $u$ twice continuously differentiable; it is part of what is to be proved.
- **$T>0$** is a hypothesis.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.linking_mfp_to_potential`, in `Papers.AlmadehBakaryanGomesUcer2026.LinkingConverse`

```lean
RankingMFPChallenge.Theorems.linking_mfp_to_potential (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
  (m₀ mT : ℝ → ℝ) (hH : RankingMFPChallenge.HypothesisH H DpH)
  (hdata : RankingMFPChallenge.HypothesisData m₀ mT) (u m : RankingMFPChallenge.SpaceTime → ℝ)
  (h : RankingMFPChallenge.IsClassicalMFP T H DpH m₀ mT u m)
  (hpos : ∀ z ∈ RankingMFPChallenge.closedRect T, 0 < m z) (hnorm : u (0, 0) = 0) :
  ∃ φ,
    RankingMFPChallenge.IsClassicalPotential T H m₀ mT φ ∧
      (∀ z ∈ RankingMFPChallenge.closedRect T, m z = RankingMFPChallenge.partialX T φ z) ∧
        ∀ z ∈ RankingMFPChallenge.closedRect T, u z = RankingMFPChallenge.reconstructU T H φ z
```

**Proof record:** [[ABGU-Theorem-Linking-MFP-To-Potential.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Reconstructed-Value]]
- [[ABGU-Rectangle]]
<!-- generated:end -->
