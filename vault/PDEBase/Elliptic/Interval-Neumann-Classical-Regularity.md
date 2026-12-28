---
type: "theorem"
title: "Classical regularity for the Neumann problem on an interval"
summary: "For continuous f and arbitrary α, β ∈ ℝ, -u'' + u = f with u'(0) = α and u'(1) = β admits a unique classical C² solution, which also solves the weak Neumann formulation."
tags: ["pde", "elliptic", "neumann", "regularity"]
aliases: []
lean: ["PDEBase.Elliptic.interval_neumann_classical_regularity"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha, \beta \in \mathbb{R}$, and let $f : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$. Then there exists a twice continuously differentiable function $u \in C^2(\mathbb{R})$ satisfying $u'(0) = \alpha$, $u'(1) = \beta$, and
$$
-u''(x) + u(x) = f(x) \qquad (x \in [0, 1]).
$$
Moreover, $u$ satisfies the weak Neumann formulation
$$
\int_0^1 u'(x) v'(x) \, dx + \int_0^1 u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx - \alpha v(0) + \beta v(1)
$$
for every pair $(v, v')$ of functions in $L^2(0, 1)$ such that $v$ is continuous on $[0, 1]$ and $\int_0^1 v \varphi' = -\int_0^1 v' \varphi$ for all $\varphi \in C_c^1(0, 1)$. Finally, if $w \in C^2(\mathbb{R})$ satisfies $w'(0) = \alpha$, $w'(1) = \beta$, and $-w''(x) + w(x) = f(x)$ for all $x \in [0, 1]$, then $w(x) = u(x)$ for every $x \in [0, 1]$.

## Why it matters

This supplies the classical $C^2$ regularity and uniqueness counterpart to [[Interval-Neumann-Homogeneous-Solution]] and [[Interval-Neumann-Inhomogeneous-Solution]] whenever the forcing term $f$ is continuous on $[0, 1]$.

## Proof idea

Apply [[Interval-Neumann-Inhomogeneous-Solution]] to $f \in L^2(0, 1)$ to obtain $(u_0, u_0', u_0'') \in H^2(0, 1)$. Clamp $u_0 - f$ outside $[0, 1]$ to get a globally continuous function $h$ agreeing almost everywhere with $u_0''$ on $(0, 1)$. Integrating twice from $0$, set $g(x) = \alpha + \int_0^x h(s) \, ds \in C^1(\mathbb{R})$ and $u(x) = u_0(0) + \int_0^x g(s) \, ds \in C^2(\mathbb{R})$. By the Sobolev fundamental theorem of calculus, $g = u_0'$ and $u = u_0$ on $[0, 1]$, yielding the boundary conditions, pointwise equation, and weak compatibility. Any other $C^2(\mathbb{R})$ solution $w$ belongs to $H^2(0, 1)$ and solves the same problem, so uniqueness in $H^2(0, 1)$ forces $w = u$ on $[0, 1]$.

## Fidelity

This formalizes the classical regularity clauses of Brezis (2011), Chapter 8, Section 8.4, Propositions 8.17 and 8.18, printed pp. 225–226 (the homogeneous case is $\alpha = \beta = 0$). Brezis states $u \in C^2([0, 1])$, whereas Lean uses global `ContDiff ℝ 2 u` (and states uniqueness on $[0, 1]$ among globally `ContDiff ℝ 2` solutions) so that Mathlib's `deriv` and `deriv (deriv u)` are genuine classical derivatives everywhere on $[0, 1]$, including at the endpoints $0$ and $1$. Lean also explicitly records weak compatibility against continuous $H^1(0, 1)$ test functions.

Vacuity check: the hypotheses are satisfiable (e.g., $\alpha = \beta = 0$, $f \equiv 0$). Because $u, w \in C^2(\mathbb{R})$, both `deriv u` and `deriv (deriv u)` (and likewise for $w$) are classical derivatives everywhere on $\mathbb{R}$. All integrands are integrable on $[0, 1]$ with no default-zero integrals, no division appears in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_neumann_classical_regularity`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_neumann_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
  (hf : ContinuousOn f (Set.Icc 0 1)) :
  ∃ u,
    ContDiff ℝ 2 u ∧
      deriv u 0 = α ∧
        deriv u 1 = β ∧
          (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
            (∀ (v v' : ℝ → ℝ),
                ContinuousOn v (Set.Icc 0 1) →
                  MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                    MeasureTheory.MemLp v' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) →
                      (∀ (φ : ℝ → ℝ),
                          ContDiff ℝ 1 φ →
                            HasCompactSupport φ →
                              tsupport φ ⊆ Set.Ioo 0 1 →
                                ∫ (x : ℝ) in 0..1, v x * deriv φ x =
                                  -∫ (x : ℝ) in 0..1, v' x * φ x) →
                        (∫ (x : ℝ) in 0..1, deriv u x * v' x) + ∫ (x : ℝ) in 0..1, u x * v x =
                          (∫ (x : ℝ) in 0..1, f x * v x) - α * v 0 + β * v 1) ∧
              ∀ (w : ℝ → ℝ),
                ContDiff ℝ 2 w →
                  deriv w 0 = α →
                    deriv w 1 = β →
                      (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
                        ∀ x ∈ Set.Icc 0 1, w x = u x
```

**Proof record:** [[Interval-Neumann-Classical-Regularity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
