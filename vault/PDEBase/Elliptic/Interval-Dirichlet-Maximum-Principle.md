---
type: "theorem"
title: "Maximum principle for the Dirichlet problem on an interval"
summary: "A weak H¹(0, 1) solution of -u'' + u = f with boundary values α and β is bounded above by max{α, β, M} whenever f ≤ M a.e. and below by min{α, β, m} whenever m ≤ f a.e."
tags: ["pde", "elliptic", "dirichlet-problem", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.interval_dirichlet_maximum_principle"]
challenge: "Challenges.PDEBase.Elliptic.IntervalDirichlet"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha, \beta \in \mathbb{R}$, and let $u, u', f : \mathbb{R} \to \mathbb{R}$ satisfy:
- $u$ is continuous on $[0, 1]$ with $u(0) = \alpha$ and $u(1) = \beta$;
- $u, u', f \in L^2(0, 1)$;
- $\int_0^1 u(x)\varphi'(x)\,dx = -\int_0^1 u'(x)\varphi(x)\,dx$ for every continuously differentiable function $\varphi : \mathbb{R} \to \mathbb{R}$ with compact support contained in $(0, 1)$;
- for every pair $(v, v')$ of functions $\mathbb{R} \to \mathbb{R}$ with $v$ continuous on $[0, 1]$, $v(0) = 0$, $v(1) = 0$, $v, v' \in L^2(0, 1)$, and $\int_0^1 v(x)\varphi'(x)\,dx = -\int_0^1 v'(x)\varphi(x)\,dx$ for every continuously differentiable function $\varphi : \mathbb{R} \to \mathbb{R}$ with compact support contained in $(0, 1)$,
$$
\int_0^1 u'(x)v'(x)\,dx + \int_0^1 u(x)v(x)\,dx = \int_0^1 f(x)v(x)\,dx.
$$

Then both of the following hold:
1. For every $M \in \mathbb{R}$, if $f(x) \le M$ for almost every $x \in (0, 1)$, then $u(x) \le \max\{\alpha, \beta, M\}$ for all $x \in [0, 1]$.
2. For every $m \in \mathbb{R}$, if $m \le f(x)$ for almost every $x \in (0, 1)$, then $\min\{\alpha, \beta, m\} \le u(x)$ for all $x \in [0, 1]$.

## Why it matters

It is the weak-solution maximum principle on $(0, 1)$, proved by Stampacchia's truncation method without requiring $C^2$ regularity. It immediately implies positivity and $L^\infty$ stability in [[Interval-Dirichlet-Comparison]].

## Proof idea

Set $K = \max\{\alpha, \beta, M\}$ and define the smooth Stampacchia truncation $G(t) = \int_0^t \max(0, \min(s, 1))\,ds$, which is $1$-Lipschitz, vanishes for $t \le 0$, and satisfies $t G(t) > 0$ for $t > 0$. Test the weak equation with $v(x) = G(u(x) - K) \in H_0^1(0, 1)$, whose weak derivative is $G'(u - K)u'$. Since $u' v' = G'(u - K)(u')^2 \ge 0$ and $(f - K)v \le 0$ a.e., one obtains $\int_0^1 (u - K)G(u - K)\,dx \le 0$. Continuity and nonnegativity of the integrand force $(u - K)G(u - K) = 0$ on $[0, 1]$, hence $u \le K$ on $[0, 1]$. Applying the upper bound to $-u$ and $-f$ yields the lower bound.

## Fidelity

This is Brezis (2011), Chapter 8, Section 8.5, Theorem 8.19, printed p. 229. Brezis states $\min\{\alpha, \beta, \inf_I f\} \le u(x) \le \max\{\alpha, \beta, \sup_I f\}$ with essential extrema in $[-\infty, +\infty]$. To avoid Mathlib's junk value $0$ for `essSup`/`essInf` on `ℝ` when $f \in L^2(0, 1)$ is unbounded, the Lean statement instead quantifies over every real essential upper bound $M \in \mathbb{R}$ and every real essential lower bound $m \in \mathbb{R}$, which is equivalent to Brezis's inequalities on each side where $f$ is essentially bounded (and trivially satisfied on an unbounded side, just as $\pm\infty$ is in Brezis). Membership $u \in H^1(0, 1)$ and test functions $v \in H_0^1(0, 1)$ are written inline using continuous representatives on $[0, 1]$.

Vacuity check: the hypotheses are satisfiable (for instance, every solution produced by [[Interval-Dirichlet-Classical-Regularity]] satisfies them). The bound for $M$ (respectively $m$) is non-vacuous whenever $f$ is essentially bounded above (respectively below) on $(0, 1)$. The derivative `deriv φ` is evaluated only on `ContDiff ℝ 1 φ`. All integrands are products of $L^2(0, 1)$ or continuous functions on $[0, 1]$, hence interval-integrable on $[0, 1]$. There is no division. The hypothesis `hu : MemLp u 2` is redundant given `hu_cont : ContinuousOn u (Set.Icc 0 1)` and does not restrict the class. No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalDirichlet`

**Lean:** `PDEBase.Elliptic.interval_dirichlet_maximum_principle`, in `PDEBase.Elliptic.IntervalDirichlet`

```lean
PDEBase.Elliptic.interval_dirichlet_maximum_principle {u u' f : ℝ → ℝ} {α β : ℝ}
  (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
  (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hu' : MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hu_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ (x : ℝ) in 0..1, u x * deriv φ x = -∫ (x : ℝ) in 0..1, u' x * φ x)
  (hu_sol :
    ∀ (v v' : ℝ → ℝ),
      ContinuousOn v (Set.Icc 0 1) →
        v 0 = 0 →
          v 1 = 0 →
            MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
              MeasureTheory.MemLp v' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                (∀ (φ : ℝ → ℝ),
                    ContDiff ℝ 1 φ →
                      HasCompactSupport φ →
                        tsupport φ ⊆ Set.Ioo 0 1 →
                          ∫ (x : ℝ) in 0..1, v x * deriv φ x = -∫ (x : ℝ) in 0..1, v' x * φ x) →
                  (∫ (x : ℝ) in 0..1, u' x * v' x) + ∫ (x : ℝ) in 0..1, u x * v x =
                    ∫ (x : ℝ) in 0..1, f x * v x) :
  (∀ (M : ℝ),
      (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), f x ≤ M) →
        ∀ x ∈ Set.Icc 0 1, u x ≤ max α (max β M)) ∧
    ∀ (m : ℝ),
      (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), m ≤ f x) →
        ∀ x ∈ Set.Icc 0 1, min α (min β m) ≤ u x
```

**Proof record:** [[Interval-Dirichlet-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
