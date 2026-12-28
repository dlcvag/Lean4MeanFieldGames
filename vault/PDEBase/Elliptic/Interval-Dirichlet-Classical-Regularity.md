---
type: "theorem"
title: "Classical C² regularity for the Dirichlet problem on an interval (continuous right-hand side)"
summary: "For continuous f on [0, 1] and any real boundary values, -u'' + u = f has a unique C² solution, which also solves the weak formulation."
tags: ["pde", "elliptic", "dirichlet-problem", "regularity"]
aliases: []
lean: ["PDEBase.Elliptic.interval_dirichlet_classical_regularity"]
challenge: "Challenges.PDEBase.Elliptic.IntervalDirichlet"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\alpha, \beta \in \mathbb{R}$, and let $f : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$. Then there exists a twice continuously differentiable function $u : \mathbb{R} \to \mathbb{R}$ such that $u(0) = \alpha$, $u(1) = \beta$, and
$$
-u''(x) + u(x) = f(x) \qquad \text{for all } x \in [0, 1].
$$
Moreover, $u$ satisfies the weak formulation: for every pair $(v, v')$ of functions $\mathbb{R} \to \mathbb{R}$ with $v$ continuous on $[0, 1]$, $v(0) = 0$, $v(1) = 0$, $v, v' \in L^2(0, 1)$, and
$$
\int_0^1 v(x)\varphi'(x)\,dx = -\int_0^1 v'(x)\varphi(x)\,dx
$$
for every continuously differentiable function $\varphi : \mathbb{R} \to \mathbb{R}$ with compact support contained in $(0, 1)$,
$$
\int_0^1 u'(x)v'(x)\,dx + \int_0^1 u(x)v(x)\,dx = \int_0^1 f(x)v(x)\,dx.
$$
Finally, $u$ is unique on $[0, 1]$ among globally twice continuously differentiable solutions: if $w : \mathbb{R} \to \mathbb{R}$ is twice continuously differentiable on $\mathbb{R}$ with $w(0) = \alpha$, $w(1) = \beta$, and $-w''(x) + w(x) = f(x)$ for all $x \in [0, 1]$, then $w(x) = u(x)$ for all $x \in [0, 1]$.

## Why it matters

It shows that weak solutions of the one-dimensional elliptic Dirichlet problem automatically gain classical $C^2$ regularity whenever the right-hand side is continuous, and handles general nonhomogeneous Dirichlet data $\alpha, \beta$.

## Proof idea

Subtract the affine function $u_0(x) = (1 - x)\alpha + x\beta$ to reduce to homogeneous boundary data with right-hand side $f - u_0$, and apply [[Interval-Dirichlet-Weak-Solution]] to obtain a weak solution $u_1$ with $u_1(0) = \alpha$, $u_1(1) = \beta$. The weak equation shows that the weak derivative $g_1$ of $u_1$ has weak derivative $u_1 - f$. Extending $u_1 - f$ continuously outside $[0, 1]$ by clamping the argument to $[0, 1]$ and integrating twice produces a globally $C^2$ function $u$ agreeing with $u_1$ on $[0, 1]$ and solving $-u'' + u = f$ pointwise on $[0, 1]$. Uniqueness follows by integrating any $C^2$ solution against $H_0^1(0, 1)$ test functions and invoking uniqueness in [[Interval-Dirichlet-Weak-Solution]].

## Fidelity

Restricted case: Brezis Proposition 8.16 has more than one clause (regularity of the weak solution for $f \in L^2$ and the $C^2$ clause for continuous $f$); this note states and proves only the $C^2$ clause for continuous $f$, so it proves less than the source states. In particular the $L^2$ case is not covered: for $f$ the indicator of $(1/2, 1)$, which is not continuous, the solution is not $C^2$, and this note says nothing about it.

This is Brezis (2011), Chapter 8, Section 8.4, Proposition 8.16, printed p. 222, combined with nonhomogeneous boundary values $u(0) = \alpha$, $u(1) = \beta$. Because Mathlib's iterated `deriv` is defined globally on $\mathbb{R}$, the Lean theorem asserts global regularity `ContDiff ℝ 2 u` on $\mathbb{R}$ rather than $C^2([0, 1])$ regularity on the closed interval; correspondingly, uniqueness is stated among globally `ContDiff ℝ 2` functions $w : \mathbb{R} \to \mathbb{R}$ satisfying the equation and boundary conditions on $[0, 1]$, concluding equality on $[0, 1]$. Test functions $v \in H_0^1(0, 1)$ in the weak formulation are represented inline as pairs $(v, v')$, matching [[Interval-Dirichlet-Weak-Solution]].

Vacuity check: the hypotheses $\alpha, \beta \in \mathbb{R}$ and `ContinuousOn f (Set.Icc 0 1)` are standard and satisfiable. Both `deriv u`, `deriv (deriv u)`, and `deriv (deriv w)` are evaluated only on globally `ContDiff ℝ 2` functions, and `deriv φ` only on `ContDiff ℝ 1 φ`, so no derivative defaults to $0$. Because $u$, $u'$, $f$, and $v$ are continuous on $[0, 1]$ and $v' \in L^2(0, 1)$, all integrands are interval-integrable on $[0, 1]$ and no integral defaults to $0$. There is no division. No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalDirichlet`

**Lean:** `PDEBase.Elliptic.interval_dirichlet_classical_regularity`, in `PDEBase.Elliptic.IntervalDirichlet`

```lean
PDEBase.Elliptic.interval_dirichlet_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
  (hf : ContinuousOn f (Set.Icc 0 1)) :
  ∃ u,
    ContDiff ℝ 2 u ∧
      u 0 = α ∧
        u 1 = β ∧
          (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
            (∀ (v v' : ℝ → ℝ),
                ContinuousOn v (Set.Icc 0 1) →
                  v 0 = 0 →
                    v 1 = 0 →
                      MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                        MeasureTheory.MemLp v' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                          (∀ (φ : ℝ → ℝ),
                              ContDiff ℝ 1 φ →
                                HasCompactSupport φ →
                                  tsupport φ ⊆ Set.Ioo 0 1 →
                                    ∫ (x : ℝ) in 0..1, v x * deriv φ x =
                                      -∫ (x : ℝ) in 0..1, v' x * φ x) →
                            (∫ (x : ℝ) in 0..1, deriv u x * v' x) + ∫ (x : ℝ) in 0..1, u x * v x =
                              ∫ (x : ℝ) in 0..1, f x * v x) ∧
              ∀ (w : ℝ → ℝ),
                ContDiff ℝ 2 w →
                  w 0 = α →
                    w 1 = β →
                      (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
                        ∀ x ∈ Set.Icc 0 1, w x = u x
```

**Proof record:** [[Interval-Dirichlet-Classical-Regularity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
