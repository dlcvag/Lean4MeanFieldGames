---
type: "theorem"
title: "Weak solution of the Sturm–Liouville Dirichlet problem on an interval"
summary: "Existence, uniqueness, and energy minimization in H₀¹(0, 1) for -(p u')' + q u = f with zero Dirichlet boundary values."
tags: ["pde", "elliptic", "sturm-liouville"]
aliases: []
lean: ["PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha > 0$, let $p : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $\mathbb{R}$ with $p(x) \ge \alpha$ for all $x \in [0, 1]$, let $q : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$ with $q(x) \ge 0$ for all $x \in [0, 1]$, and let $f \in L^2(0, 1)$. Call a pair $(v, v')$ of functions $\mathbb{R} \to \mathbb{R}$ admissible if $v$ is continuous on $[0, 1]$ with $v(0) = v(1) = 0$, both $v$ and $v'$ belong to $L^2(0, 1)$, and
$$
\int_0^1 v(x) \varphi'(x) \, dx = -\int_0^1 v'(x) \varphi(x) \, dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$.

Then there exists an admissible pair $(u, u')$ such that, for every admissible pair $(v, v')$,
$$
\int_0^1 p(x) u'(x) v'(x) \, dx + \int_0^1 q(x) u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx
$$
and
$$
\frac{1}{2} \int_0^1 \bigl(p(x) u'(x)^2 + q(x) u(x)^2\bigr) \, dx - \int_0^1 f(x) u(x) \, dx
\le \frac{1}{2} \int_0^1 \bigl(p(x) v'(x)^2 + q(x) v(x)^2\bigr) \, dx - \int_0^1 f(x) v(x) \, dx.
$$
Moreover, if $(v, v')$ is any admissible pair satisfying the same variational identity for all admissible pairs $(w, w')$, then $v(x) = u(x)$ for every $x \in [0, 1]$ and $v' = u'$ almost everywhere on $(0, 1)$.

## Why it matters

This is the variational existence and uniqueness foundation for one-dimensional divergence-form elliptic boundary value problems with variable coefficients. It feeds directly into [[Interval-Sturm-Liouville-Dirichlet-H2-Regularity]] and [[Interval-Sturm-Liouville-Dirichlet-Classical-Regularity]].

## Proof idea

Model $H_0^1(0, 1)$ as a closed subspace of $L^2(0, 1) \times L^2(0, 1)$ defined by the integration-by-parts relation against all $\varphi \in C^1(\mathbb{R})$, and define the continuous symmetric bilinear form $B((u, u'), (v, v')) = \int_0^1 p u' v' + \int_0^1 q u v$. Coercivity of $B$ follows from $p \ge \alpha > 0$, $q \ge 0$, and the one-dimensional Poincaré inequality $\int_0^1 u^2 \le \int_0^1 (u')^2$ for $u(0) = 0$. Apply Lax–Milgram to obtain $(u, u')$, extract the continuous primitive $u(x) = \int_0^x u'(s) \, ds$ vanishing at $0$ and $1$, and deduce both energy minimization and uniqueness by expanding the quadratic form on $v - u$.

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.4, Example 2, equations (18)–(19), printed pp. 223–224. Brezis states $p \in C^1([0, 1])$ with $p(x) \ge \alpha > 0$ on $(0, 1)$, whereas Lean assumes global `ContDiff ℝ 1 p` on $\mathbb{R}$ and $p(x) \ge \alpha$ on $[0, 1]$ (equivalent up to extending $p$ outside $[0, 1]$). Membership in $H_0^1(0, 1)$ is stated inline via a continuous representative on $[0, 1]$ vanishing at $0$ and $1$, $L^2(0, 1)$ membership of $u$ and $u'$, and the weak derivative identity against $C_c^1(0, 1)$ test functions. Brezis Example 2 also treats the non-symmetric equation $-(pu')' + ru' + qu = f$ (equation (20), pp. 224–225); only the symmetric case $r = 0$ is formalized here.

Vacuity check: the hypotheses are satisfiable (e.g., $p \equiv 1$, $\alpha = 1$, $q \equiv 0$, $f \equiv 0$). The derivative `deriv φ` is applied only to `ContDiff ℝ 1 φ`, so it is a genuine classical derivative. Because $p$, $q$, $\varphi$, and $\varphi'$ are continuous on $[0, 1]$ and $u, u', v, v', f \in L^2(0, 1)$, every integrand in the statement is integrable on $[0, 1]$ and no integral defaults to zero. No division appears in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution {p q f : ℝ → ℝ} {α : ℝ}
  (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
  (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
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
                                (∫ (x : ℝ) in 0..1, p x * u' x * v' x) +
                                      ∫ (x : ℝ) in 0..1, q x * u x * v x =
                                    ∫ (x : ℝ) in 0..1, f x * v x ∧
                                  (1 / 2 * ∫ (x : ℝ) in 0..1, p x * u' x ^ 2 + q x * u x ^ 2) -
                                      ∫ (x : ℝ) in 0..1, f x * u x ≤
                                    (1 / 2 * ∫ (x : ℝ) in 0..1, p x * v' x ^ 2 + q x * v x ^ 2) -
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
                                                (∫ (x : ℝ) in 0..1, p x * v' x * w' x) +
                                                    ∫ (x : ℝ) in 0..1, q x * v x * w x =
                                                  ∫ (x : ℝ) in 0..1, f x * w x) →
                                  (∀ x ∈ Set.Icc 0 1, v x = u x) ∧
                                    v' =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] u'
```

**Proof record:** [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
