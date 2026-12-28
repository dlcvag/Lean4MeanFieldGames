---
type: "theorem"
title: "Maximum principle for the Neumann problem on (0, 1)"
summary: "A weak H^1(0, 1) solution of -u'' + u = f with homogeneous Neumann boundary conditions obeys every almost-everywhere upper and lower bound of f pointwise on [0, 1]."
tags: ["pde", "elliptic", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_maximum_principle"]
challenge: "Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $u, u', f : \mathbb{R} \to \mathbb{R}$ satisfy the following hypotheses. Assume that $u$ is continuous on $[0, 1]$, that $u, u', f \in L^2(0, 1)$, and that $u'$ is the weak derivative of $u$ on $(0, 1)$ in the sense that
$$
\int_0^1 u(x)\,\varphi'(x)\,dx = -\int_0^1 u'(x)\,\varphi(x)\,dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$. Assume further that $u$ solves the weak homogeneous Neumann problem for $-u'' + u = f$, meaning that
$$
\int_0^1 u'(x)\,v'(x)\,dx + \int_0^1 u(x)\,v(x)\,dx = \int_0^1 f(x)\,v(x)\,dx
$$
for all $v, v' : \mathbb{R} \to \mathbb{R}$ such that $v$ is continuous on $[0, 1]$, $v, v' \in L^2(0, 1)$, and $\int_0^1 v(x)\,\varphi'(x)\,dx = -\int_0^1 v'(x)\,\varphi(x)\,dx$ for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$.

Both of the following assertions hold.

1. For every $M \in \mathbb{R}$, if $f(x) \le M$ for almost every $x \in (0, 1)$, then $u(x) \le M$ for every $x \in [0, 1]$.
2. For every $m \in \mathbb{R}$, if $m \le f(x)$ for almost every $x \in (0, 1)$, then $m \le u(x)$ for every $x \in [0, 1]$.

## Why it matters

This is the one-dimensional weak maximum principle for the homogeneous Neumann problem $-u'' + u = f$ on $(0, 1)$, proving Stampacchia's truncation method in a Sobolev setting where boundary values are not prescribed. It immediately yields sign preservation ([[Interval-Neumann-Sign]]) and the $L^\infty$ contraction bound ([[Interval-Neumann-Linfty-Bound]]).

## Proof idea

For the upper bound with constant $K = M$, construct a $C^1$ Stampacchia truncation $G(t) = \int_0^t \max(0, \min(s, 1))\,ds$, which vanishes for $t \le 0$, is strictly positive for $t > 0$, and has nonnegative bounded continuous derivative. Applying the interval Sobolev chain rule to $v(x) = G(u(x) - K)$ produces a valid continuous $H^1(0, 1)$ test function with weak derivative $v' = G'(u - K)\,u'$. Substituting $v$ into the weak Neumann identity and subtracting $K \int_0^1 v$ gives
$$
\int_0^1 G'(u - K)\,(u')^2 + \int_0^1 (u - K)\,G(u - K) = \int_0^1 (f - K)\,G(u - K) \le 0.
$$
Since the first term is nonnegative, the continuous nonnegative integrand $(u - K)\,G(u - K)$ has nonpositive integral on $[0, 1]$, hence vanishes identically on $[0, 1]$, forcing $u(x) \le K$ for all $x \in [0, 1]$. The lower bound follows by applying the upper bound to $-u$, $-u'$, $-f$ with constant $-m$.

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.5, Proposition 8.21, printed p. 230.

Differences from the source:
- Brezis uses a bundled space $H^1(0, 1)$ and implicitly identifies $u$ with its continuous representative on $[0, 1]$. Lean represents $H^1(0, 1)$ inline via a continuous representative on $[0, 1]$, $L^2(0, 1)$ membership of $u$ and $u'$, and the weak-derivative identity against $C_c^1(0, 1)$ test functions, and quantifies the weak Neumann formulation over all such continuous $H^1(0, 1)$ pairs $(v, v')$. Because every $H^1(0, 1)$ function has a continuous representative on $[0, 1]$, testing against continuous representatives is mathematically equivalent to testing against all of $H^1(0, 1)$ (and formally weaker as a hypothesis).
- Brezis writes $\inf_I f \le u(x) \le \sup_I f$ using extended-real essential bounds in $[-\infty, +\infty]$ (Footnote 16, printed p. 229). To avoid Mathlib's real-valued `essSup`/`essInf` default value `0` when $f \in L^2(0, 1) \setminus L^\infty(0, 1)$, Lean states the equivalent real-constant formulation: every almost-everywhere upper bound $M \in \mathbb{R}$ (resp. lower bound $m \in \mathbb{R}$) of $f$ bounds $u$ pointwise on $[0, 1]$.

Vacuity checks:
- The hypotheses are satisfiable (for instance, any constant $u \equiv c$, $u' \equiv 0$, $f \equiv c$, or $u(x) = \cos(\pi x)$ with $f(x) = (\pi^2 + 1)\cos(\pi x)$).
- All integrals in the weak-derivative and weak-solution hypotheses are genuine Lebesgue integrals: $u, u', f, v, v' \in L^2(0, 1)$ and $\varphi, \varphi' \in C_c(0, 1)$ imply all products are in $L^1(0, 1)$, so no integral defaults to $0$ due to non-integrability.
- Test functions $\varphi$ are `ContDiff ℝ 1`, so `deriv φ` is the genuine classical derivative everywhere.
- `hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1))` is implied by `hu_cont : ContinuousOn u (Set.Icc 0 1)` and is benignly redundant.
- No project definitions appear in the Lean signature (all symbols come from Mathlib).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.interval_neumann_maximum_principle`, in `PDEBase.Elliptic.IntervalMaximumPrinciple`

```lean
PDEBase.Elliptic.interval_neumann_maximum_principle {u u' f : ℝ → ℝ}
  (hu_cont : ContinuousOn u (Set.Icc 0 1))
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
        ∀ x ∈ Set.Icc 0 1, u x ≤ M) ∧
    ∀ (m : ℝ),
      (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), m ≤ f x) →
        ∀ x ∈ Set.Icc 0 1, m ≤ u x
```

**Proof record:** [[Interval-Neumann-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
