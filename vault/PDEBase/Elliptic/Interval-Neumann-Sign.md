---
type: "theorem"
title: "Sign preservation for the Neumann problem on (0, 1)"
summary: "A weak H^1(0, 1) solution of -u'' + u = f with homogeneous Neumann boundary conditions preserves the almost-everywhere sign of f everywhere on [0, 1]."
tags: ["pde", "elliptic", "maximum-principles", "project-lemma"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_sign"]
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

1. If $0 \le f(x)$ for almost every $x \in (0, 1)$, then $0 \le u(x)$ for every $x \in [0, 1]$.
2. If $f(x) \le 0$ for almost every $x \in (0, 1)$, then $u(x) \le 0$ for every $x \in [0, 1]$.

## Why it matters

Sign preservation gives comparison for weak Neumann solutions on $(0, 1)$ by linearity: if $f_1 \le f_2$ almost everywhere, then the corresponding solutions satisfy $u_1 \le u_2$ on $[0, 1]$.

## Proof idea

Apply [[Interval-Neumann-Maximum-Principle]] with $m = 0$ for the nonnegativity assertion and with $M = 0$ for the nonpositivity assertion.

## Fidelity

This is the Neumann counterpart of Brezis (2011), Chapter 8, Section 8.5, Corollary 8.20(i) (stated there for the Dirichlet problem) and an immediate consequence of Proposition 8.21, printed p. 230.

Differences from the source:
- As in [[Interval-Neumann-Maximum-Principle]], $H^1(0, 1)$ and the weak Neumann formulation are stated inline via continuous representatives on $[0, 1]$ and weak derivatives in $L^2(0, 1)$ tested against $C_c^1(0, 1)$.
- Both the $f \ge 0$ and $f \le 0$ directions are packaged as a conjunction.

Vacuity checks:
- The hypotheses are satisfiable (for instance, $u \equiv c$, $u' \equiv 0$, $f \equiv c$ with $c \ge 0$ or $c \le 0$).
- All integrals in `hu_weak` and `hu_sol` are genuine Lebesgue integrals of $L^1(0, 1)$ products, and `deriv φ` is evaluated only on `ContDiff ℝ 1` functions.
- No project definitions appear in the Lean signature (all symbols come from Mathlib).

No source prints this result; it is a project lemma. Brezis prints the Dirichlet statement (Corollary 8.20(i)) and Proposition 8.21 only, so Brezis is background only for this Neumann version.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple`

**Lean:** `PDEBase.Elliptic.interval_neumann_sign`, in `PDEBase.Elliptic.IntervalMaximumPrinciple`

```lean
PDEBase.Elliptic.interval_neumann_sign {u u' f : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 1))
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
  ((∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
      ∀ x ∈ Set.Icc 0 1, 0 ≤ u x) ∧
    ((∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 1), f x ≤ 0) →
      ∀ x ∈ Set.Icc 0 1, u x ≤ 0)
```

**Proof record:** [[Interval-Neumann-Sign.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
