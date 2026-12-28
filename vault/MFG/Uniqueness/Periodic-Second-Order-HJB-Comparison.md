---
type: "theorem"
title: "Comparison principle for second-order periodic HJB equations"
summary: "For nonnegative viscosity, a spatially periodic C2 subsolution of a terminal-value HJB equation on the cylinder lies pointwise below a supersolution."
tags: ["mfg", "uniqueness", "hjb", "comparison", "time-dependent"]
aliases: []
lean: ["MFG.Uniqueness.periodic_secondOrder_hjb_comparison"]
challenge: "Challenges.MFG.Uniqueness.TimeDependentComparison"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $T, \nu \in \mathbb{R}$ with $T > 0$ and $\nu \ge 0$, let $H : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $u_1, u_2 : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$. Assume that:
- for every $t \in [0, T]$, the spatial slices $u_1(t, \cdot)$ and $u_2(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]];
- $u_1, u_2 \in C^2(\mathbb{R} \times \mathbb{R}^d)$;
- for every $t \in [0, T)$ and $x \in \mathbb{R}^d$,
$$
-\partial_t u_1(t, x) - \nu \Delta u_1(t, x) + H(t, x, D u_1(t, x))
\le -\partial_t u_2(t, x) - \nu \Delta u_2(t, x) + H(t, x, D u_2(t, x)),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] and $D$ is the [[Euclidean-Spatial-Gradient|spatial gradient]];
- for every $x \in \mathbb{R}^d$, $u_1(T, x) \le u_2(T, x)$.

Then $u_1(t, x) \le u_2(t, x)$ for every $t \in [0, T]$ and $x \in \mathbb{R}^d$.

## Why it matters

It is the classical parabolic/first-order comparison principle on the periodic cylinder, directly yielding [[Periodic-Second-Order-HJB-Unique]] and the value-function uniqueness step of [[Periodic-MFG-Unique-Classical]].

## Proof idea

Suppose $u_1(t_1, y_1) - u_2(t_1, y_1) = \varepsilon > 0$ for some $(t_1, y_1) \in [0, T] \times \mathbb{R}^d$, and maximize $w(t, y) = u_1(t, y) - u_2(t, y) - \delta (T - t)$ with $\delta = \varepsilon / (2(T + 1))$ over $[0, T] \times \mathbb{R}^d$ using spatial periodicity and compactness of $[0, T] \times [0, 1]^d$. Since $w(T, \cdot) \le 0$, the positive maximum is attained at some $(t_0, y_0)$ with $t_0 \in [0, T)$. There $D u_1(t_0, y_0) = D u_2(t_0, y_0)$, $\Delta u_1(t_0, y_0) - \Delta u_2(t_0, y_0) \le 0$, and the right-hand time slope gives $\partial_t u_1(t_0, y_0) - \partial_t u_2(t_0, y_0) + \delta \le 0$. Combined with $\nu \ge 0$, this contradicts the differential inequality at $(t_0, y_0)$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19, generalized from autonomous $H(x, p)$ with viscosity $\varepsilon$ (the source prints $\varepsilon \Delta u$) to time-dependent $H(t, x, p)$ and any $\nu \ge 0$.

Proposition 3.1 in the source assumes the differential inequalities on $\mathbb{T}^d \times [0, T)$ and perturbs by $\delta / t$ in its proof, which would divide by zero at $t = 0$ (row 6 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md`); the Lean proof perturbs by the smooth linear barrier $\delta (T - t)$ instead, handling $t_0 = 0$ via the right-hand slope test on $[t_0, T]$ without modifying the theorem statement. Vacuity check: `ContDiff ℝ 2 (Function.uncurry u_k)` ensures that the time derivative `deriv (fun s => u_k s x) t`, the spatial gradient, and the spatial Laplacian are all genuine derivatives everywhere; no integrals appear; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $H = 0$, $T = 1$, $\nu = 0$). The target is stated in `Challenges.MFG.Uniqueness.TimeDependentComparison`, whose `spatialGrad` and `spatialLaplacian` come from `MFG.Spec.Uniqueness.Basic`.

Restriction: the regularity hypotheses `ContDiff ℝ 2 (Function.uncurry u_k)` ask for joint $C^2$ regularity in $(t, x)$ on all of $\mathbb{R} \times \mathbb{R}^d$, so two time derivatives. The source's classical solutions need only one time derivative and two spatial derivatives, so this statement proves the result for a smaller class of solutions than the source covers. For example, with $d = 1$, $T = 1$, $\nu = 1$ and $H = 0$, the function $u(t,x) = \sum_{n \ge 1} n^{-4} e^{-4\pi^2 n^2 (1-t)} \cos(2\pi n x)$ is a classical periodic solution on $[0,1]$, $C^1$ in time and $C^2$ in space, whose second time derivative at $t = 1$, $x = 0$ is infinite, so it has no jointly $C^2$ extension and is outside these hypotheses. A version under parabolic regularity is not formalized.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.TimeDependentComparison`

**Lean:** `MFG.Uniqueness.periodic_secondOrder_hjb_comparison`, in `MFG.Uniqueness.TimeDependentComparison`

```lean
MFG.Uniqueness.periodic_secondOrder_hjb_comparison {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
  (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hu₁_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₁ t))
  (hu₂_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u₂ t))
  (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)) (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
  (hsub :
    ∀ t ∈ Set.Ico 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u₁ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₁ t) x +
            H t x (MFG.Uniqueness.spatialGrad (u₁ t) x) ≤
          -deriv (fun s => u₂ s x) t - ν * MFG.Uniqueness.spatialLaplacian (u₂ t) x +
            H t x (MFG.Uniqueness.spatialGrad (u₂ t) x))
  (hT_le : ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ T x ≤ u₂ T x) (t : ℝ) :
  t ∈ Set.Icc 0 T → ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ t x ≤ u₂ t x
```

**Proof record:** [[Periodic-Second-Order-HJB-Comparison.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
