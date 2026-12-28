---
type: "theorem"
title: "Weak solution of the Dirichlet problem on an interval"
summary: "For every right-hand side in L²(0, 1), the homogeneous Dirichlet problem -u'' + u = f on (0, 1) has a unique weak solution in H₀¹(0, 1), which also minimizes the Dirichlet energy."
tags: ["pde", "elliptic", "dirichlet-problem"]
aliases: []
lean: ["PDEBase.Elliptic.interval_dirichlet_weak_solution"]
challenge: "Challenges.PDEBase.Elliptic.IntervalDirichlet"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f : \mathbb{R} \to \mathbb{R}$ be square-integrable on $(0, 1)$ with respect to Lebesgue measure. Call a pair $(v, v')$ of functions $\mathbb{R} \to \mathbb{R}$ admissible if $v$ is continuous on $[0, 1]$, $v(0) = 0$, $v(1) = 0$, both $v$ and $v'$ belong to $L^2(0, 1)$, and
$$
\int_0^1 v(x)\varphi'(x)\,dx = -\int_0^1 v'(x)\varphi(x)\,dx
$$
for every continuously differentiable function $\varphi : \mathbb{R} \to \mathbb{R}$ with compact support contained in $(0, 1)$.

Then there exists an admissible pair $(u, u')$ such that for every admissible pair $(v, v')$,
$$
\int_0^1 u'(x)v'(x)\,dx + \int_0^1 u(x)v(x)\,dx = \int_0^1 f(x)v(x)\,dx
$$
and
$$
\frac{1}{2}\int_0^1 \bigl(u'(x)^2 + u(x)^2\bigr)\,dx - \int_0^1 f(x)u(x)\,dx
\le \frac{1}{2}\int_0^1 \bigl(v'(x)^2 + v(x)^2\bigr)\,dx - \int_0^1 f(x)v(x)\,dx.
$$
Moreover, the solution is unique: if $(v, v')$ is any admissible pair such that
$$
\int_0^1 v'(x)w'(x)\,dx + \int_0^1 v(x)w(x)\,dx = \int_0^1 f(x)w(x)\,dx
$$
for every admissible pair $(w, w')$, then $v(x) = u(x)$ for all $x \in [0, 1]$ and $v' = u'$ almost everywhere on $(0, 1)$.

## Why it matters

This is the one-dimensional prototype for the variational method in elliptic PDE, linking Lax–Milgram existence with energy minimization. It supplies the weak solution lifted to nonhomogeneous boundary data in [[Interval-Dirichlet-Classical-Regularity]].

## Proof idea

Realize $H_0^1(0, 1)$ as a closed subspace of $L^2(0, 1) \times L^2(0, 1)$ cut out by integration by parts against all $C^1$ functions on $\mathbb{R}$. Apply the Lax–Milgram theorem (via Mathlib's coercivity equivalence for the inner product) to obtain a solution pair in this closed subspace, recover its continuous representative $u(x) = \int_0^x u'(s)\,ds$, and verify energy minimization and uniqueness by expanding the quadratic difference with test function $v - u$.

## Fidelity

This is Brezis (2011), Chapter 8, Section 8.4, Proposition 8.15, printed p. 221. Instead of using a separate project definition for $H_0^1(0, 1)$, the Lean statement expresses membership inline via a continuous representative on $[0, 1]$ vanishing at $0$ and $1$ together with an $L^2(0, 1)$ weak derivative tested against $C_c^1(0, 1)$ functions (`ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Set.Ioo 0 1`). Uniqueness is stated pointwise on $[0, 1]$ for the continuous representative and almost everywhere on $(0, 1)$ for its weak derivative. Both the variational equation and energy minimization are bundled in one theorem.

Vacuity check: the hypothesis $f \in L^2(0, 1)$ is satisfiable, and the admissible test class is nonempty (containing for instance the zero pair and all $C_c^1(0, 1)$ functions). The derivative `deriv φ` is evaluated only on `ContDiff ℝ 1 φ`, so it never returns the non-differentiable default value $0$. Every integrand is a product or sum of squares of $L^2(0, 1)$ functions (or continuous functions on $[0, 1]$), hence interval-integrable on $[0, 1]$, so no integral defaults to $0$. The only division is $1/2$. The condition `MemLp u 2` (and `MemLp v 2`) is redundant given `ContinuousOn _ (Set.Icc 0 1)` and does not restrict the class. No project definitions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalDirichlet`

**Lean:** `PDEBase.Elliptic.interval_dirichlet_weak_solution`, in `PDEBase.Elliptic.IntervalDirichlet`

```lean
PDEBase.Elliptic.interval_dirichlet_weak_solution {f : ℝ → ℝ}
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) :
  ∃ u u',
    ContinuousOn u (Set.Icc 0 1) ∧
      u 0 = 0 ∧
        u 1 = 0 ∧
          MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
            MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
              (∀ (φ : ℝ → ℝ),
                  ContDiff ℝ 1 φ →
                    HasCompactSupport φ →
                      tsupport φ ⊆ Set.Ioo 0 1 →
                        ∫ (x : ℝ) in 0..1, u x * deriv φ x = -∫ (x : ℝ) in 0..1, u' x * φ x) ∧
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
                                (∫ (x : ℝ) in 0..1, u' x * v' x) + ∫ (x : ℝ) in 0..1, u x * v x =
                                    ∫ (x : ℝ) in 0..1, f x * v x ∧
                                  (1 / 2 * ∫ (x : ℝ) in 0..1, u' x ^ 2 + u x ^ 2) -
                                      ∫ (x : ℝ) in 0..1, f x * u x ≤
                                    (1 / 2 * ∫ (x : ℝ) in 0..1, v' x ^ 2 + v x ^ 2) -
                                      ∫ (x : ℝ) in 0..1, f x * v x) ∧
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
                                        ∫ (x : ℝ) in 0..1, v x * deriv φ x =
                                          -∫ (x : ℝ) in 0..1, v' x * φ x) →
                                (∀ (w w' : ℝ → ℝ),
                                    ContinuousOn w (Set.Icc 0 1) →
                                      w 0 = 0 →
                                        w 1 = 0 →
                                          MeasureTheory.MemLp w 2
                                              (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                            MeasureTheory.MemLp w' 2
                                                (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                              (∀ (φ : ℝ → ℝ),
                                                  ContDiff ℝ 1 φ →
                                                    HasCompactSupport φ →
                                                      tsupport φ ⊆ Set.Ioo 0 1 →
                                                        ∫ (x : ℝ) in 0..1, w x * deriv φ x =
                                                          -∫ (x : ℝ) in 0..1, w' x * φ x) →
                                                (∫ (x : ℝ) in 0..1, v' x * w' x) +
                                                    ∫ (x : ℝ) in 0..1, v x * w x =
                                                  ∫ (x : ℝ) in 0..1, f x * w x) →
                                  (∀ x ∈ Set.Icc 0 1, v x = u x) ∧
                                    v' =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] u'
```

**Proof record:** [[Interval-Dirichlet-Weak-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
