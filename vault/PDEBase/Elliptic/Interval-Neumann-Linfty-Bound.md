---
type: "theorem"
title: "L-infinity bound for the Neumann problem on (0, 1)"
summary: "A weak H^1(0, 1) solution of -u'' + u = f with homogeneous Neumann boundary conditions satisfies |u| <= M on [0, 1] whenever |f| <= M a.e., and is L^infinity-contractive."
tags: ["pde", "elliptic", "maximum-principles", "project-lemma"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_linfty_bound"]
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

1. For every $M \in \mathbb{R}$, if $\lvert f(x) \rvert \le M$ for almost every $x \in (0, 1)$, then $\lvert u(x) \rvert \le M$ for every $x \in [0, 1]$.
2. If $f \in L^\infty(0, 1)$, then $u \in L^\infty(0, 1)$, $\lvert u(x) \rvert \le \lVert f \rVert_{L^\infty(0, 1)}$ for every $x \in [0, 1]$, and $\lVert u \rVert_{L^\infty(0, 1)} \le \lVert f \rVert_{L^\infty(0, 1)}$.

## Why it matters

This establishes that the weak homogeneous Neumann resolvent $f \mapsto u$ for $-u'' + u = f$ is a contraction from $L^\infty(0, 1)$ into $C([0, 1]) \cap L^\infty(0, 1)$, giving uniform a priori bounds directly from the right-hand side.

## Proof idea

For the first part, $\lvert f \rvert \le M$ almost everywhere gives $-M \le f \le M$ almost everywhere, so [[Interval-Neumann-Maximum-Principle]] yields $-M \le u(x) \le M$ for all $x \in [0, 1]$. For the second part, when $f \in L^\infty(0, 1)$ its essential supremum norm $M = \lVert f \rVert_{L^\infty(0, 1)}$ is finite and satisfies $\lvert f \rvert \le M$ almost everywhere on $(0, 1)$; applying the first part gives $\lvert u(x) \rvert \le M$ on $[0, 1]$, which in turn implies $u \in L^\infty(0, 1)$ and $\lVert u \rVert_{L^\infty(0, 1)} \le \lVert f \rVert_{L^\infty(0, 1)}$.

## Fidelity

This is the Neumann counterpart of Brezis (2011), Chapter 8, Section 8.5, Corollary 8.20(ii) (stated there for the Dirichlet problem) and an immediate consequence of Proposition 8.21, printed p. 230.

Differences from the source:
- As in [[Interval-Neumann-Maximum-Principle]], $H^1(0, 1)$ and the weak Neumann formulation are stated inline via continuous representatives on $[0, 1]$ and weak derivatives in $L^2(0, 1)$ tested against $C_c^1(0, 1)$.
- Lean states both the real-constant almost-everywhere bound ($\lvert f \rvert \le M$ a.e. implies $\lvert u \rvert \le M$ on $[0, 1]$) and, under the explicit hypothesis `MemLp f ⊤`, the three $L^\infty$ conclusions (`MemLp u ⊤`, the pointwise bound against `(eLpNorm f ⊤ _).toReal`, and the `ℝ≥0∞` inequality `eLpNorm u ⊤ ≤ eLpNorm f ⊤`).

Vacuity checks:
- The hypotheses are satisfiable (for instance, $u \equiv c$, $u' \equiv 0$, $f \equiv c$, which also satisfies $f \in L^\infty(0, 1)$).
- All integrals in `hu_weak` and `hu_sol` are genuine Lebesgue integrals of $L^1(0, 1)$ products, and `deriv φ` is evaluated only on `ContDiff ℝ 1` functions.
- In the second part, the explicit hypothesis `MemLp f ⊤ (volume.restrict (Set.Ioo 0 1))` guarantees `eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 1)) < ⊤`, so `.toReal` is never evaluated on `⊤` (no junk value `0`).
- In the first part, if $M < 0$, the premise $\lvert f(x) \rvert \le M$ a.e. on $(0, 1)$ is unsatisfiable since $(0, 1)$ has measure $1$, which is expected.
- No project definitions appear in the Lean signature (all symbols come from Mathlib).

No source prints this result; it is a project lemma. Brezis prints the Dirichlet statement (Corollary 8.20(ii)) and Proposition 8.21 only, so Brezis is background only for this Neumann version.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.interval_neumann_linfty_bound`, in `PDEBase.Elliptic.IntervalMaximumPrinciple`

```lean
PDEBase.Elliptic.interval_neumann_linfty_bound {u u' f : ℝ → ℝ}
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
      (∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
        ∀ x ∈ Set.Icc 0 1, |u x| ≤ M) ∧
    (MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
      MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
        (∀ x ∈ Set.Icc 0 1,
            |u x| ≤
              (MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 1))).toReal) ∧
          MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ≤
            MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
```

**Proof record:** [[Interval-Neumann-Linfty-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
