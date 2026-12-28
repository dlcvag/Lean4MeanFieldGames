---
type: "theorem"
title: "Linking Lemma, from the potential to the game (Lemma 2.4 (i))"
summary: "A classical solution of the associated problem gives a classical solution of the ranking planning problem, with density the space derivative and value function reconstructed from the potential."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.Theorems.linking_potential_to_mfp"]
challenge: "Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems"
task: "ABGU-MAIN-LINKING-POTENTIAL-TO-MFP"
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T>0$, and $H,D_pH:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $m_0,m_T:\mathbb{R}\to\mathbb{R}$ satisfy [[ABGU-Hamiltonian-Assumption|Assumption 1]] and [[ABGU-Boundary-Data|Assumption 2]]. Let $\varphi$ be a [[ABGU-Classical-Potential|classical solution of Problem 2 with positive space derivative]] on the [[ABGU-Rectangle|closed rectangle]]. Let $m:=\varphi_x$ be its [[ABGU-Partial-Derivatives|space derivative]] and $u:=u_\varphi$ the [[ABGU-Reconstructed-Value|reconstructed value function]]. Then $(u,m)$ is a [[ABGU-Classical-Solution|classical solution of Problem 1]].

## Why it matters

It is one half of the equivalence between the game and its potential formulation, on which the paper's whole approach rests.

## Proof idea

The paper (`main.tex`, l. 512–577) differentiates the reconstruction formula: $u_x=-F_j$ gives, through the Legendre relations of Remark 2.1, $D_pH(x,u_x)=-\varphi_t/\varphi_x$, so the transport equation is the equality of mixed derivatives of $\varphi$; and $u_t$ is computed by differentiating under the integral and using the associated equation, which gives the Hamilton–Jacobi equation. The planning and zero-flux conditions come from $\varphi=\varphi^0$ on $\partial\Omega$.

## Fidelity

This is part 1 of Lemma 2.4 (`Linking Lemma`), `main.tex`, l. 494–503.

- **Two targets.** The lemma's two parts are two theorems (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 4).
- **Conclusion.** The paper says the pair defined by `solutions` is a classical solution of Problem 1. The Lean states exactly that, for $m=\varphi_x$ taken within the closed rectangle and $u=u_\varphi$. In particular $u_\varphi$ is twice continuously differentiable on the closed rectangle, which is part of what is to be proved.
- **$T>0$** is a hypothesis.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`

**Lean:** `RankingMFPChallenge.Theorems.linking_potential_to_mfp`, in `Papers.AlmadehBakaryanGomesUcer2026.LinkingForward`

```lean
RankingMFPChallenge.Theorems.linking_potential_to_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
  (m₀ mT : ℝ → ℝ) (hH : RankingMFPChallenge.HypothesisH H DpH)
  (hdata : RankingMFPChallenge.HypothesisData m₀ mT) (φ : RankingMFPChallenge.SpaceTime → ℝ)
  (hφ : RankingMFPChallenge.IsClassicalPotential T H m₀ mT φ) :
  RankingMFPChallenge.IsClassicalMFP T H DpH m₀ mT (RankingMFPChallenge.reconstructU T H φ)
    (RankingMFPChallenge.partialX T φ)
```

**Proof record:** [[ABGU-Theorem-Linking-Potential-To-MFP.proof]]

## Lean dependencies

- [[ABGU-Boundary-Data]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Reconstructed-Value]]
- [[ABGU-Rectangle]]
<!-- generated:end -->
