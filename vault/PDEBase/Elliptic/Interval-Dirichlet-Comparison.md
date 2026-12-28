---
type: "theorem"
title: "Comparison and $L^\\infty$ bounds for the Dirichlet problem on an interval"
summary: "Positivity preservation, $L^\\infty$ stability for homogeneous boundary data, and boundary maximum bounds for homogeneous equations on (0, 1)."
tags: ["pde", "elliptic", "dirichlet-problem", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.interval_dirichlet_comparison"]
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

Then all three of the following hold:
1. If $\alpha \ge 0$, $\beta \ge 0$, and $f(x) \ge 0$ for almost every $x \in (0, 1)$, then $u(x) \ge 0$ for all $x \in [0, 1]$.
2. For every $M \in \mathbb{R}$, if $\alpha = 0$, $\beta = 0$, and $\lvert f(x)\rvert \le M$ for almost every $x \in (0, 1)$, then $\lvert u(x)\rvert \le M$ for all $x \in [0, 1]$.
3. If $f(x) = 0$ for almost every $x \in (0, 1)$, then $\lvert u(x)\rvert \le \max\{\lvert\alpha\rvert, \lvert\beta\rvert\}$ for all $x \in [0, 1]$.

## Why it matters

These three consequences of [[Interval-Dirichlet-Maximum-Principle]] give the standard positivity, $L^\infty$ a priori estimate, and homogeneous boundary control used to compare weak solutions on an interval.

## Proof idea

Apply [[Interval-Dirichlet-Maximum-Principle]] directly: part 1 uses the lower bound with $m = 0$; part 2 deduces $M \ge 0$ from $\lvert f\rvert \le M$ a.e. on the positive-measure interval $(0, 1)$ and combines the upper bound $M$ with the lower bound $-M$; part 3 applies both bounds with $M = m = 0$ and compares $\alpha, \beta$ with $\pm\max\{\lvert\alpha\rvert, \lvert\beta\rvert\}$.

## Fidelity

This is Brezis (2011), Chapter 8, Section 8.5, Corollary 8.20, printed p. 230. As in [[Interval-Dirichlet-Maximum-Principle]], membership $u \in H^1(0, 1)$ and test functions $v \in H_0^1(0, 1)$ are stated inline via continuous representatives on $[0, 1]$. In part 2, Brezis writes $\Vert u\Vert_{L^\infty} \le \Vert f\Vert_{L^\infty}$ for $f \in L^\infty(0, 1)$, whereas Lean quantifies over every real constant $M \in \mathbb{R}$ with $\lvert f\rvert \le M$ a.e. on $(0, 1)$ and concludes $\lvert u(x)\rvert \le M$ for all $x \in [0, 1]$ (which is equivalent for $f \in L^\infty(0, 1)$). In part 3, the vanishing of $f$ is stated almost everywhere on $(0, 1)$.

Vacuity check: the hypotheses on $u, u', f, \alpha, \beta$ are satisfiable (for example by solutions from [[Interval-Dirichlet-Classical-Regularity]]). In part 2, if $M < 0$ the hypothesis $\lvert f(x)\rvert \le M$ a.e. on $(0, 1)$ is impossible since $(0, 1)$ has positive measure; for $M \ge 0$ and $f \in L^\infty(0, 1)$ it is non-vacuous. Parts 1 and 3 are non-vacuous. The derivative `deriv φ` is evaluated only on `ContDiff ℝ 1 φ`, all integrands are interval-integrable on $[0, 1]$, and there is no division. As in [[Interval-Dirichlet-Maximum-Principle]], `hu : MemLp u 2` is redundant given `hu_cont`. No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalDirichlet`

**Lean:** `PDEBase.Elliptic.interval_dirichlet_comparison`, in `PDEBase.Elliptic.IntervalDirichlet`

```lean
PDEBase.Elliptic.interval_dirichlet_comparison {u u' f : ℝ → ℝ} {α β : ℝ}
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
  (0 ≤ α →
      0 ≤ β →
        (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
          ∀ x ∈ Set.Icc 0 1, 0 ≤ u x) ∧
    (∀ (M : ℝ),
        α = 0 →
          β = 0 →
            (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
              ∀ x ∈ Set.Icc 0 1, |u x| ≤ M) ∧
      ((∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), f x = 0) →
        ∀ x ∈ Set.Icc 0 1, |u x| ≤ max |α| |β|)
```

**Proof record:** [[Interval-Dirichlet-Comparison.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
