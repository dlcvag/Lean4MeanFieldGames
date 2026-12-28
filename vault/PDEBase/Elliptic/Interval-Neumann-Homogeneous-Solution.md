---
type: "theorem"
title: "Homogeneous Neumann problem on an interval"
summary: "For every f ∈ L²(0, 1), -u'' + u = f with u'(0) = u'(1) = 0 has a unique solution u ∈ H²(0, 1), which solves the weak formulation and minimizes the energy on H¹(0, 1)."
tags: ["pde", "elliptic", "neumann"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_homogeneous_solution"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $f \in L^2(0, 1)$. Then there exist functions $u, u', u'' : \mathbb{R} \to \mathbb{R}$ such that $u$ and $u'$ are continuous on $[0, 1]$ with $u'(0) = 0$ and $u'(1) = 0$, all three functions $u, u', u''$ belong to $L^2(0, 1)$, the weak derivative identities $\int_0^1 u \varphi' = -\int_0^1 u' \varphi$ and $\int_0^1 u' \varphi' = -\int_0^1 u'' \varphi$ hold for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$, and $-u''(x) + u(x) = f(x)$ for almost every $x \in (0, 1)$.

Moreover, for every pair $(v, v')$ of functions in $L^2(0, 1)$ satisfying $\int_0^1 v \varphi' = -\int_0^1 v' \varphi$ for all $\varphi \in C_c^1(0, 1)$,
$$
\int_0^1 u'(x) v'(x) \, dx + \int_0^1 u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx
$$
and
$$
\frac{1}{2} \int_0^1 \bigl(u'(x)^2 + u(x)^2\bigr) \, dx - \int_0^1 f(x) u(x) \, dx
\le \frac{1}{2} \int_0^1 \bigl(v'(x)^2 + v(x)^2\bigr) \, dx - \int_0^1 f(x) v(x) \, dx.
$$
Finally, if $v, v', v'' \in L^2(0, 1)$ satisfy that $v$ and $v'$ are continuous on $[0, 1]$, $v'(0) = v'(1) = 0$, $v'$ is the weak derivative of $v$, $v''$ is the weak derivative of $v'$, and $-v'' + v = f$ almost everywhere on $(0, 1)$, then $v(x) = u(x)$ and $v'(x) = u'(x)$ for all $x \in [0, 1]$, and $v'' = u''$ almost everywhere on $(0, 1)$.

## Why it matters

This is the canonical one-dimensional example of natural (Neumann) boundary conditions emerging automatically from a variational problem on $H^1(0, 1)$ without imposing boundary constraints on the test space. It is used directly to prove [[Interval-Neumann-Inhomogeneous-Solution]] and [[Interval-Neumann-Classical-Regularity]].

## Proof idea

Model $H^1(0, 1)$ as a closed subspace of $L^2(0, 1) \times L^2(0, 1)$ via the weak derivative relation against $C_c^1(0, 1)$ test functions, and apply Lax–Milgram (equivalently Riesz representation) with the $H^1$ inner product and right-hand side $v \mapsto \int_0^1 f v$. Testing with $\varphi \in C_c^1(0, 1)$ shows that $u'$ has weak derivative $u'' = u - f \in L^2(0, 1)$, so $u'$ has a continuous representative on $[0, 1]$. Integrating by parts against $\varphi \in C^1(\mathbb{R})$ yields $u'(1) \varphi(1) - u'(0) \varphi(0) = 0$; choosing $\varphi(x) = 1 - x$ and $\varphi(x) = x$ gives $u'(0) = u'(1) = 0$. Energy minimization follows from expanding $\int_0^1 ((v' - u')^2 + (v - u)^2) \ge 0$, and uniqueness follows by integrating by parts on $v - u$.

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.4, Proposition 8.17 (Example 3, equations (21)–(23)), printed p. 225. The final sentence of Proposition 8.17 ("If, in addition, $f \in C(\bar I)$, then $u \in C^2(\bar I)$") is formalized separately in [[Interval-Neumann-Classical-Regularity]]. As in the Sturm–Liouville results, $H^1(0, 1)$ and $H^2(0, 1)$ are stated inline, and the boundary conditions $u'(0) = u'(1) = 0$ are evaluated on the continuous representative of $u'$ on $[0, 1]$ (matching Brezis's footnote 13 on p. 225).

Vacuity check: the hypothesis $f \in L^2(0, 1)$ is satisfiable (e.g., $f \equiv 0$). `deriv φ` is applied only to `ContDiff ℝ 1 φ`, and boundary values are evaluated on continuous representatives rather than `deriv`. Every integrand is a product or square of $L^2(0, 1)$ (or continuous) functions, hence integrable on $[0, 1]$ with no default-zero integrals. No division appears in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_neumann_homogeneous_solution`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_neumann_homogeneous_solution {f : ℝ → ℝ}
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) :
  ∃ u u' u'',
    ContinuousOn u (Set.Icc 0 1) ∧
      ContinuousOn u' (Set.Icc 0 1) ∧
        u' 0 = 0 ∧
          u' 1 = 0 ∧
            MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
              MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
                MeasureTheory.MemLp u'' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
                  (∀ (φ : ℝ → ℝ),
                      ContDiff ℝ 1 φ →
                        HasCompactSupport φ →
                          tsupport φ ⊆ Set.Ioo 0 1 →
                            ∫ (x : ℝ) in 0..1, u x * deriv φ x = -∫ (x : ℝ) in 0..1, u' x * φ x) ∧
                    (∀ (φ : ℝ → ℝ),
                        ContDiff ℝ 1 φ →
                          HasCompactSupport φ →
                            tsupport φ ⊆ Set.Ioo 0 1 →
                              ∫ (x : ℝ) in 0..1, u' x * deriv φ x =
                                -∫ (x : ℝ) in 0..1, u'' x * φ x) ∧
                      (fun x => -u'' x + u x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] f ∧
                        (∀ (v v' : ℝ → ℝ),
                            MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                              MeasureTheory.MemLp v' 2
                                  (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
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
                          ∀ (v v' v'' : ℝ → ℝ),
                            ContinuousOn v (Set.Icc 0 1) →
                              ContinuousOn v' (Set.Icc 0 1) →
                                v' 0 = 0 →
                                  v' 1 = 0 →
                                    MeasureTheory.MemLp v 2
                                        (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                      MeasureTheory.MemLp v' 2
                                          (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                        MeasureTheory.MemLp v'' 2
                                            (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                          (∀ (φ : ℝ → ℝ),
                                              ContDiff ℝ 1 φ →
                                                HasCompactSupport φ →
                                                  tsupport φ ⊆ Set.Ioo 0 1 →
                                                    ∫ (x : ℝ) in 0..1, v x * deriv φ x =
                                                      -∫ (x : ℝ) in 0..1, v' x * φ x) →
                                            (∀ (φ : ℝ → ℝ),
                                                ContDiff ℝ 1 φ →
                                                  HasCompactSupport φ →
                                                    tsupport φ ⊆ Set.Ioo 0 1 →
                                                      ∫ (x : ℝ) in 0..1, v' x * deriv φ x =
                                                        -∫ (x : ℝ) in 0..1, v'' x * φ x) →
                                              (fun x =>
                                                    -v'' x +
                                                      v
                                                        x) =ᵐ[MeasureTheory.volume.restrict
                                                    (Set.Ioo 0 1)]
                                                  f →
                                                (∀ x ∈ Set.Icc 0 1, v x = u x) ∧
                                                  (∀ x ∈ Set.Icc 0 1, v' x = u' x) ∧
                                                    v'' =ᵐ[MeasureTheory.volume.restrict
                                                        (Set.Ioo 0 1)]
                                                      u''
```

**Proof record:** [[Interval-Neumann-Homogeneous-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
