---
type: "theorem"
title: "Uniqueness for second-order periodic HJB equations"
summary: "For nonnegative viscosity, two spatially periodic C2 solutions of a terminal-value HJB equation with matching terminal data coincide on the cylinder."
tags: ["mfg", "uniqueness", "hjb", "time-dependent"]
aliases: []
lean: ["MFG.Uniqueness.periodic_secondOrder_hjb_unique"]
challenge: "Challenges.MFG.Uniqueness.TimeDependentComparison"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T, \nu \in \mathbb{R}$ with $T > 0$ and $\nu \ge 0$, let $H : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $V, u_1, u_2 : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $u_1(t, \cdot)$ and $u_2(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $u_1, u_2 \in C^2(\mathbb{R} \times \mathbb{R}^d)$;
- for every $t \in [0, T)$, $x \in \mathbb{R}^d$, and $k \in \{1, 2\}$,
$$
-\partial_t u_k(t, x) - \nu \Delta u_k(t, x) + H(t, x, D u_k(t, x)) = V(t, x),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]];
- for every $x \in \mathbb{R}^d$, $u_1(T, x) = u_2(T, x)$.

Then $u_1(t, x) = u_2(t, x)$ for every $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Why it matters

Once the density $m$ is proved unique in [[Periodic-MFG-Unique-Classical]], this theorem immediately yields uniqueness of the value function $u$ on $[0, T] \times \mathbb{R}^d$.

## Proof idea

Apply [[Periodic-Second-Order-HJB-Comparison]] twice, once to $(u_1, u_2)$ and once to $(u_2, u_1)$, and conclude by antisymmetry.

## Fidelity

Source: corollary of Gomes, Pimentel, and Voskanyan (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19.

Vacuity check: `ContDiff ℝ 2 (Function.uncurry u_k)` makes all time and spatial derivatives genuine; no integrals or divisions appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $H = 0$, $V = 0$, $T = 1$, $\nu = 0$). The target is stated in `Challenges.MFG.Uniqueness.TimeDependentComparison`, whose `spatialGrad` and `spatialLaplacian` come from `MFG.Spec.Uniqueness.Basic`.

Restriction: the regularity hypotheses `ContDiff ℝ 2 (Function.uncurry u_k)` ask for joint $C^2$ regularity in $(t, x)$ on all of $\mathbb{R} \times \mathbb{R}^d$, so two time derivatives. The source's classical solutions need only one time derivative and two spatial derivatives, so this statement proves the result for a smaller class of solutions than the source covers. For example, with $d = 1$, $T = 1$, $\nu = 1$ and $H = 0$, the function $u(t,x) = \sum_{n \ge 1} n^{-4} e^{-4\pi^2 n^2 (1-t)} \cos(2\pi n x)$ is a classical periodic solution on $[0,1]$, $C^1$ in time and $C^2$ in space, whose second time derivative at $t = 1$, $x = 0$ is infinite, so it has no jointly $C^2$ extension and is outside these hypotheses. A version under parabolic regularity is not formalized.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependentComparison`

**Lean:** `MFG.Uniqueness.periodic_secondOrder_hjb_unique`, in `MFG.Uniqueness.TimeDependentComparison`

```lean
MFG.Uniqueness.periodic_secondOrder_hjb_unique {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (V u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hu₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₁ t))
  (hu₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₂ t))
  (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)) (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
  (heq₁ :
    ∀ t ∈ Set.Ico 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₁ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₁ t) x +
            H t x (MFG.Uniqueness.spatialGrad (u₁ t) x) =
          V t x)
  (heq₂ :
    ∀ t ∈ Set.Ico 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₂ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₂ t) x +
            H t x (MFG.Uniqueness.spatialGrad (u₂ t) x) =
          V t x)
  (hT_eq : ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ T x = u₂ T x) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ t x = u₂ t x
```

**Proof record:** [[Periodic-Second-Order-HJB-Unique.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
