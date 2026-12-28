---
type: "theorem"
title: "Uniqueness of the ergodic constant for stationary HJB equations"
summary: "For nonnegative viscosity, the ergodic constant in the stationary periodic HJB equation is uniquely determined."
tags: ["mfg", "uniqueness", "hjb", "ergodic", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda"]
challenge: "Challenges.MFG.Uniqueness.StationaryValue"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\nu, \lambda_1, \lambda_2 \in \mathbb{R}$ with $\nu \ge 0$, let $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $V, u_1, u_2 : \mathbb{R}^d \to \mathbb{R}$. Assume that $u_1, u_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$,
$$
-\nu \Delta u_k(x) + H(x, D u_k(x)) + \lambda_k = V(x),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]]. Then $\lambda_1 = \lambda_2$.

## Why it matters

It supplies the ergodic-constant uniqueness component of [[Stationary-MFG-Unique-Grad-And-Value-Mod-Const]] once the equilibrium density $m$ (and hence the right-hand side $V(x) = F(x, m(x))$) is shown to be unique.

## Proof idea

At a global maximum $x_0$ of $w = u_1 - u_2$ given by [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]], $D u_1(x_0) = D u_2(x_0)$ and $-\nu(\Delta u_1(x_0) - \Delta u_2(x_0)) \ge 0$, so subtracting the two HJB equations at $x_0$ yields $\lambda_1 \le \lambda_2$. Reversing the roles of $(u_1, \lambda_1)$ and $(u_2, \lambda_2)$ gives $\lambda_2 \le \lambda_1$.

## Fidelity

Project lemma: no source prints this statement. Gomes, Pimentel, and Voskanyan (2016), Chapter 3, equation (3.2), printed p. 19, displays the stationary equation $-\epsilon\Delta u + H(x,Du) = \overline H$ for a single pair $(u,\overline H)$, and Chapter 1, equation (1.3), printed p. 9, is the time-dependent system; neither prints a uniqueness assertion for the constant. The result is a consequence of the stationary equation proved here by the maximum principle (see the proof idea), and the sources are cited as context only.

No regularity or convexity hypotheses on $H$ or $V$ are required. Vacuity check: `ContDiff ℝ 2` on $u_1, u_2$ ensures all derivatives are genuine; no integrals or divisions appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $\lambda_1 = \lambda_2 = 0$, $H = 0$, $V = 0$, $\nu = 0$). Its challenge is `Challenges.MFG.Uniqueness.StationaryValue`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryValue`

**Lean:** `MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda`, in `MFG.Uniqueness.StationaryValue`

```lean
MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
  (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁) (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
  (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
  (hHJB₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * MFG.Uniqueness.spatialLaplacian u₁ x + H x (MFG.Uniqueness.spatialGrad u₁ x) + lam₁ =
        V x)
  (hHJB₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * MFG.Uniqueness.spatialLaplacian u₂ x + H x (MFG.Uniqueness.spatialGrad u₂ x) + lam₂ =
        V x) :
  lam₁ = lam₂
```

**Proof record:** [[Stationary-Ergodic-HJB-Unique-Lambda.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
