---
type: "theorem"
title: "Classical regularity for the Sturm–Liouville Dirichlet problem on an interval"
summary: "For continuous f, the Sturm–Liouville Dirichlet problem -(p u')' + q u = f, u(0) = u(1) = 0 admits a unique classical C² solution, which coincides with the weak solution."
tags: ["pde", "elliptic", "sturm-liouville", "regularity"]
aliases: []
lean: ["PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha > 0$, let $p : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $\mathbb{R}$ with $p(x) \ge \alpha$ for all $x \in [0, 1]$, let $q : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$ with $q(x) \ge 0$ for all $x \in [0, 1]$, and let $f : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$. Then there exists a twice continuously differentiable function $u \in C^2(\mathbb{R})$ satisfying $u(0) = 0$, $u(1) = 0$, and
$$
-(p u')'(x) + q(x) u(x) = f(x) \qquad (x \in [0, 1]).
$$
Moreover, $u$ satisfies the weak formulation
$$
\int_0^1 p(x) u'(x) v'(x) \, dx + \int_0^1 q(x) u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx
$$
for every pair $(v, v')$ of functions in $L^2(0, 1)$ such that $v$ is continuous on $[0, 1]$, $v(0) = v(1) = 0$, and $\int_0^1 v \varphi' = -\int_0^1 v' \varphi$ for all $\varphi \in C_c^1(0, 1)$. Finally, if $w \in C^2(\mathbb{R})$ satisfies $w(0) = w(1) = 0$ and $-(p w')'(x) + q(x) w(x) = f(x)$ for all $x \in [0, 1]$, then $w(x) = u(x)$ for every $x \in [0, 1]$.

## Why it matters

This closes the variational-to-classical loop for the one-dimensional Sturm–Liouville Dirichlet problem, showing that when $f$ is continuous the weak solution from [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]] is a genuine classical $C^2$ solution and the unique one.

## Proof idea

Start with the weak solution $(u_0, u_0')$ from [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]]. Because $q$, $u_0$, and $f$ are continuous on $[0, 1]$, clamping $q u_0 - f$ outside $[0, 1]$ produces a globally continuous function $h$ that is the weak derivative of $p u_0'$ on $(0, 1)$. Hence $p u_0'$ equals $J(x) = c + \int_0^x h(s) \, ds \in C^1(\mathbb{R})$ almost everywhere. Dividing $J$ by a positive $C^1$ extension $p_{\mathrm{ext}}$ of $p$ and integrating from $0$ yields $u(x) = \int_0^x (J(s) / p_{\mathrm{ext}}(s)) \, ds \in C^2(\mathbb{R})$, which agrees with $u_0$ on $[0, 1]$ and satisfies $-(p u')' + q u = f$ pointwise on $[0, 1]$. Any other $C^2(\mathbb{R})$ solution $w$ integrates by parts to satisfy the weak formulation, so uniqueness of the weak solution gives $w = u$ on $[0, 1]$.

## Fidelity

This formalizes the classical regularity conclusion of Brezis (2011), Chapter 8, Section 8.4, Example 2, printed p. 224. Brezis states $p \in C^1([0, 1])$ and $u \in C^2([0, 1])$, whereas Lean uses global `ContDiff ℝ 1 p` and `ContDiff ℝ 2 u` (and states uniqueness on $[0, 1]$ among globally `ContDiff ℝ 2` solutions) so that Mathlib's `deriv` is a genuine classical derivative at every point of $[0, 1]$, including the endpoints $0$ and $1$. Lean also explicitly records weak compatibility of the classical solution against $H_0^1(0, 1)$.

Vacuity check: the hypotheses are satisfiable (e.g., $p \equiv 1$, $\alpha = 1$, $q \equiv 0$, $f \equiv 0$). Because $p \in C^1(\mathbb{R})$ and $u, w \in C^2(\mathbb{R})$, both `deriv u` (resp. `deriv w`) and `fun y => p y * deriv u y` (resp. `w`) are globally $C^1$ on $\mathbb{R}$, so every `deriv` in the statement is a true classical derivative everywhere. All integrands are integrable on $[0, 1]$, no division occurs in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity {p q f : ℝ → ℝ} {α : ℝ}
  (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
  (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
  (hf : ContinuousOn f (Set.Icc 0 1)) :
  ∃ u,
    ContDiff ℝ 2 u ∧
      u 0 = 0 ∧
        u 1 = 0 ∧
          (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv u y) x + q x * u x = f x) ∧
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
                            (∫ (x : ℝ) in 0..1, p x * deriv u x * v' x) +
                                ∫ (x : ℝ) in 0..1, q x * u x * v x =
                              ∫ (x : ℝ) in 0..1, f x * v x) ∧
              ∀ (w : ℝ → ℝ),
                ContDiff ℝ 2 w →
                  w 0 = 0 →
                    w 1 = 0 →
                      (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv w y) x + q x * w x = f x) →
                        ∀ x ∈ Set.Icc 0 1, w x = u x
```

**Proof record:** [[Interval-Sturm-Liouville-Dirichlet-Classical-Regularity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
