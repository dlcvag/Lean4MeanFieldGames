---
type: "theorem"
title: "Inhomogeneous Neumann problem on an interval"
summary: "For every α, β ∈ ℝ and f ∈ L²(0, 1), -u'' + u = f with u'(0) = α and u'(1) = β has a unique solution u ∈ H²(0, 1), solving the weak Neumann formulation and minimizing the associated energy on H¹(0, 1)."
tags: ["pde", "elliptic", "neumann"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_inhomogeneous_solution"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha, \beta \in \mathbb{R}$ and $f \in L^2(0, 1)$. Then there exist functions $u, u', u'' : \mathbb{R} \to \mathbb{R}$ such that $u$ and $u'$ are continuous on $[0, 1]$ with $u'(0) = \alpha$ and $u'(1) = \beta$, all three functions $u, u', u''$ belong to $L^2(0, 1)$, the weak derivative identities $\int_0^1 u \varphi' = -\int_0^1 u' \varphi$ and $\int_0^1 u' \varphi' = -\int_0^1 u'' \varphi$ hold for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$, and $-u''(x) + u(x) = f(x)$ for almost every $x \in (0, 1)$.

Moreover, for every pair $(v, v')$ of functions in $L^2(0, 1)$ such that $v$ is continuous on $[0, 1]$ and $\int_0^1 v \varphi' = -\int_0^1 v' \varphi$ for all $\varphi \in C_c^1(0, 1)$,
$$
\int_0^1 u'(x) v'(x) \, dx + \int_0^1 u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx - \alpha v(0) + \beta v(1)
$$
and
$$
\frac{1}{2} \int_0^1 \bigl(u'(x)^2 + u(x)^2\bigr) \, dx - \int_0^1 f(x) u(x) \, dx + \alpha u(0) - \beta u(1)
\le \frac{1}{2} \int_0^1 \bigl(v'(x)^2 + v(x)^2\bigr) \, dx - \int_0^1 f(x) v(x) \, dx + \alpha v(0) - \beta v(1).
$$
Finally, if $v, v', v'' \in L^2(0, 1)$ satisfy that $v$ and $v'$ are continuous on $[0, 1]$, $v'(0) = \alpha$, $v'(1) = \beta$, $v'$ is the weak derivative of $v$, $v''$ is the weak derivative of $v'$, and $-v'' + v = f$ almost everywhere on $(0, 1)$, then $v(x) = u(x)$ and $v'(x) = u'(x)$ for all $x \in [0, 1]$, and $v'' = u''$ almost everywhere on $(0, 1)$.

## Why it matters

This extends the variational Neumann theory to arbitrary boundary fluxes $\alpha, \beta \in \mathbb{R}$, showing how inhomogeneous Neumann data enter as boundary terms in the linear functional and energy without changing the test space $H^1(0, 1)$. It is the input to [[Interval-Neumann-Classical-Regularity]].

## Proof idea

Lift the boundary data with the explicit quadratic polynomial $w_0(x) = \alpha x + \frac{\beta - \alpha}{2} x^2$, which satisfies $w_0'(0) = \alpha$, $w_0'(1) = \beta$, and $w_0'' = \beta - \alpha$. Apply [[Interval-Neumann-Homogeneous-Solution]] to $\tilde{f} = f + (\beta - \alpha) - w_0 \in L^2(0, 1)$ to obtain $\tilde{u} \in H^2(0, 1)$, and set $u = \tilde{u} + w_0$. The weak equation follows from Sobolev integration by parts on $u'$ and $v$, energy minimization follows by expanding $\int_0^1 ((v' - u')^2 + (v - u)^2) \ge 0$, and uniqueness reduces to the homogeneous case by subtracting $w_0$.

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.4, Proposition 8.18 (Example 4, equation (24)), printed p. 226. The final sentence of Proposition 8.18 ("If, in addition, $f \in C(\bar I)$ then $u \in C^2(\bar I)$") is formalized separately in [[Interval-Neumann-Classical-Regularity]]. Whereas Brezis's proof applies Lax–Milgram directly to $v \mapsto \int_0^1 f v - \alpha v(0) + \beta v(1)$, the Lean proof reduces to the homogeneous problem via the quadratic lift $w_0$; the theorem statement matches Proposition 8.18. In the weak formulation and minimization, test functions $v \in H^1(0, 1)$ are required to be continuous on $[0, 1]$ so that the pointwise evaluations $v(0)$ and $v(1)$ are well-defined.

Vacuity check: the hypotheses are satisfiable (e.g., $\alpha = \beta = 0$, $f \equiv 0$). `deriv φ` is applied only to `ContDiff ℝ 1 φ`, and boundary evaluations $u'(0)$, $u'(1)$, $v(0)$, $v(1)$ are taken on continuous representatives. Every integrand is integrable on $[0, 1]$ with no default-zero integrals, no division appears in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_neumann_inhomogeneous_solution`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_neumann_inhomogeneous_solution (α β : ℝ) {f : ℝ → ℝ}
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) :
  ∃ u u' u'',
    ContinuousOn u (Set.Icc 0 1) ∧
      ContinuousOn u' (Set.Icc 0 1) ∧
        u' 0 = α ∧
          u' 1 = β ∧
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
                            ContinuousOn v (Set.Icc 0 1) →
                              MeasureTheory.MemLp v 2
                                  (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                MeasureTheory.MemLp v' 2
                                    (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                                  (∀ (φ : ℝ → ℝ),
                                      ContDiff ℝ 1 φ →
                                        HasCompactSupport φ →
                                          tsupport φ ⊆ Set.Ioo 0 1 →
                                            ∫ (x : ℝ) in 0..1, v x * deriv φ x =
                                              -∫ (x : ℝ) in 0..1, v' x * φ x) →
                                    (∫ (x : ℝ) in 0..1, u' x * v' x) +
                                          ∫ (x : ℝ) in 0..1, u x * v x =
                                        (∫ (x : ℝ) in 0..1, f x * v x) - α * v 0 + β * v 1 ∧
                                      ((1 / 2 * ∫ (x : ℝ) in 0..1, u' x ^ 2 + u x ^ 2) -
                                              ∫ (x : ℝ) in 0..1, f x * u x) +
                                            α * u 0 -
                                          β * u 1 ≤
                                        ((1 / 2 * ∫ (x : ℝ) in 0..1, v' x ^ 2 + v x ^ 2) -
                                              ∫ (x : ℝ) in 0..1, f x * v x) +
                                            α * v 0 -
                                          β * v 1) ∧
                          ∀ (v v' v'' : ℝ → ℝ),
                            ContinuousOn v (Set.Icc 0 1) →
                              ContinuousOn v' (Set.Icc 0 1) →
                                v' 0 = α →
                                  v' 1 = β →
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

**Proof record:** [[Interval-Neumann-Inhomogeneous-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
