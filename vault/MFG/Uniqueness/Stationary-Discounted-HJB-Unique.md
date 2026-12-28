---
type: "theorem"
title: "Uniqueness for stationary discounted HJB equations"
summary: "For positive discount rate and nonnegative viscosity, the stationary discounted HJB equation on the torus has at most one C2 periodic solution."
tags: ["mfg", "uniqueness", "hjb", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_discounted_hjb_unique"]
challenge: "Challenges.MFG.Uniqueness.StationaryValue"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\gamma, \nu \in \mathbb{R}$ with $\gamma > 0$ and $\nu \ge 0$, let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $V, u_1, u_2 : \mathbb{R}^d \to \mathbb{R}$. Assume that $u_1, u_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$,
$$
\gamma u_k(x) - \nu \Delta u_k(x) + H(x, D u_k(x)) = V(x),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]]. Then $u_1 = u_2$.

## Why it matters

Once the equilibrium density $m$ is known to be unique in a discounted stationary mean-field game, this theorem immediately upgrades density uniqueness to full uniqueness of the value function $u$.

## Proof idea

Apply [[Stationary-Discounted-HJB-Comparison]] twice, once to $(u_1, u_2)$ and once to $(u_2, u_1)$, and conclude by antisymmetry.

## Fidelity

Project lemma: no source prints this statement. Evans (2010), §10.4, Problems 10–11, printed pp. 605–606, concern the discounted value function of a deterministic control problem on $\mathbb{R}^n$ (its regularity, and that it is a viscosity solution of a first-order equation), and do not state uniqueness. This note proves a restricted classical case: periodic $C^2$ solutions with viscosity $\nu \ge 0$ and an arbitrary Hamiltonian $H$, by the comparison principle below. It does not cover non-periodic solutions (for example the value function for $f=0$, $r=\sin x$, which is not periodic) or viscosity solutions, and Evans is context only.

Vacuity check: `ContDiff ℝ 2` on $u_1, u_2$ ensures all derivatives are genuine; no integrals or divisions appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $V = 0$, $H = 0$, $\gamma = 1$, $\nu = 0$). Its challenge is `Challenges.MFG.Uniqueness.StationaryValue`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryValue`

**Lean:** `MFG.Uniqueness.stationary_discounted_hjb_unique`, in `MFG.Uniqueness.StationaryValue`

```lean
MFG.Uniqueness.stationary_discounted_hjb_unique {d : ℕ} {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂) (hu₁_reg : ContDiff ℝ 2 u₁)
  (hu₂_reg : ContDiff ℝ 2 u₂)
  (hHJB₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₁ x - ν * MFG.Uniqueness.spatialLaplacian u₁ x + H x (MFG.Uniqueness.spatialGrad u₁ x) =
        V x)
  (hHJB₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₂ x - ν * MFG.Uniqueness.spatialLaplacian u₂ x + H x (MFG.Uniqueness.spatialGrad u₂ x) =
        V x) :
  u₁ = u₂
```

**Proof record:** [[Stationary-Discounted-HJB-Unique.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
