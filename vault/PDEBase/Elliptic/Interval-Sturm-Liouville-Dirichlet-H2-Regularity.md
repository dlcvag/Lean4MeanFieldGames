---
type: "theorem"
title: "H² regularity for the Sturm–Liouville Dirichlet problem on an interval"
summary: "Any weak solution of -(p u')' + q u = f with p ∈ C¹ bounded below positively, q continuous, and f ∈ L²(0, 1) satisfies p u' ∈ H¹(0, 1) and u ∈ H²(0, 1)."
tags: ["pde", "elliptic", "sturm-liouville", "regularity"]
aliases: []
lean: ["PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity"]
challenge: "Challenges.PDEBase.Elliptic.IntervalSturmLiouville"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $\alpha > 0$, let $p : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $\mathbb{R}$ with $p(x) \ge \alpha$ for all $x \in [0, 1]$, let $q : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$, and let $f \in L^2(0, 1)$. Suppose $u, u' \in L^2(0, 1)$ satisfy
$$
\int_0^1 u(x) \varphi'(x) \, dx = -\int_0^1 u'(x) \varphi(x) \, dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(0, 1)$, and suppose that
$$
\int_0^1 p(x) u'(x) v'(x) \, dx + \int_0^1 q(x) u(x) v(x) \, dx = \int_0^1 f(x) v(x) \, dx
$$
for every pair $(v, v')$ of functions in $L^2(0, 1)$ such that $v$ is continuous on $[0, 1]$, $v(0) = v(1) = 0$, and $\int_0^1 v \varphi' = -\int_0^1 v' \varphi$ for all $\varphi \in C_c^1(0, 1)$.

Then there exist functions $u_1', \mathrm{flux}', u'' : \mathbb{R} \to \mathbb{R}$ with the following properties. First, $u_1'$ is continuous on $[0, 1]$, $u' = u_1'$ almost everywhere on $(0, 1)$, and $u_1'$ is a weak derivative of $u$ on $(0, 1)$ against all $\varphi \in C_c^1(0, 1)$. Second, $p u_1' \in L^2(0, 1)$ and $\mathrm{flux}' \in L^2(0, 1)$, $\mathrm{flux}'$ is the weak derivative of $p u_1'$ on $(0, 1)$, and $-\mathrm{flux}'(x) + q(x) u(x) = f(x)$ for almost every $x \in (0, 1)$. Third, $u_1' \in L^2(0, 1)$ and $u'' \in L^2(0, 1)$, $u''$ is the weak derivative of $u_1'$ on $(0, 1)$, and $-(p'(x) u_1'(x) + p(x) u''(x)) + q(x) u(x) = f(x)$ for almost every $x \in (0, 1)$.

## Why it matters

This upgrades any weak $H^1$ solution of the Sturm–Liouville equation to $H^2(0, 1)$, showing both that the flux $p u'$ lies in $H^1(0, 1)$ and that the equation holds pointwise almost everywhere in expanded form. It pairs with [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]] and underpins higher regularity such as [[Interval-Sturm-Liouville-Dirichlet-Classical-Regularity]].

## Proof idea

Testing the weak equation with $\varphi \in C_c^1(0, 1)$ shows that $p u'$ has weak derivative $\mathrm{flux}' = q u - f \in L^2(0, 1)$, so $p u' \in H^1(0, 1)$ has a continuous representative $J$ on $[0, 1]$. Extend $p$ to a globally $C^1$ function $p_{\mathrm{ext}}$ bounded below by $\alpha / 2 > 0$ on $\mathbb{R}$ and agreeing with $p$ on a neighborhood of $[0, 1]$. Applying the one-dimensional Sobolev product rule to $J \in H^1(0, 1)$ and $p_{\mathrm{ext}}^{-1} \in C^1(\mathbb{R})$ yields $u_1' = J / p_{\mathrm{ext}} \in H^1(0, 1) \cap C([0, 1])$ agreeing with $u'$ almost everywhere, with weak derivative $u'' = \mathrm{flux}' / p_{\mathrm{ext}} + J (p_{\mathrm{ext}}^{-1})'$, from which $-(p' u_1' + p u'') + q u = f$ holds almost everywhere on $(0, 1)$.

## Fidelity

This formalizes the $H^2$ regularity paragraph in Brezis (2011), Chapter 8, Section 8.4, Example 2, printed p. 224. As in [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]], Lean assumes global `ContDiff ℝ 1 p` on $\mathbb{R}$ rather than $p \in C^1([0, 1])$, and expresses $H^1(0, 1)$ and $H^2(0, 1)$ membership inline via $L^2(0, 1)$ functions and weak derivative identities against $C_c^1(0, 1)$ test functions. Notably, $q \ge 0$ and boundary values of $u$ are not assumed, since regularity is purely local in $(0, 1)$ once $(u, u')$ satisfies the weak equation against $H_0^1(0, 1)$.

Vacuity check: the hypotheses are satisfiable (any weak solution from [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]] satisfies them, e.g., $p \equiv 1$, $\alpha = 1$, $q \equiv 0$, $f \equiv 0$, $u \equiv 0$, $u' \equiv 0$). `deriv p` is applied only to `ContDiff ℝ 1 p` and `deriv φ` only to `ContDiff ℝ 1 φ`, so all derivatives are classical. All integrands are products of continuous functions on $[0, 1]$ with $L^2(0, 1)$ functions, hence integrable on $[0, 1]$ with no default-zero integrals. No division appears in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.IntervalSturmLiouville`

**Lean:** `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity`, in `PDEBase.Elliptic.IntervalSturmLiouville`

```lean
PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity {p q f u u' : ℝ → ℝ} {α : ℝ}
  (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
  (hq : ContinuousOn q (Set.Icc 0 1))
  (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hu' : MeasureTheory.MemLp u' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)))
  (hu_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ (x : ℝ) in 0..1, u x * deriv φ x = -∫ (x : ℝ) in 0..1, u' x * φ x)
  (hu_sol :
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
                          ∫ (x : ℝ) in 0..1, v x * deriv φ x = -∫ (x : ℝ) in 0..1, v' x * φ x) →
                  (∫ (x : ℝ) in 0..1, p x * u' x * v' x) + ∫ (x : ℝ) in 0..1, q x * u x * v x =
                    ∫ (x : ℝ) in 0..1, f x * v x) :
  ∃ u₁' flux' u'',
    ContinuousOn u₁' (Set.Icc 0 1) ∧
      u' =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] u₁' ∧
        (∀ (φ : ℝ → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ →
                tsupport φ ⊆ Set.Ioo 0 1 →
                  ∫ (x : ℝ) in 0..1, u x * deriv φ x = -∫ (x : ℝ) in 0..1, u₁' x * φ x) ∧
          MeasureTheory.MemLp (fun x => p x * u₁' x) 2
              (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
            MeasureTheory.MemLp flux' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
              (∀ (φ : ℝ → ℝ),
                  ContDiff ℝ 1 φ →
                    HasCompactSupport φ →
                      tsupport φ ⊆ Set.Ioo 0 1 →
                        ∫ (x : ℝ) in 0..1, p x * u₁' x * deriv φ x =
                          -∫ (x : ℝ) in 0..1, flux' x * φ x) ∧
                (fun x => -flux' x + q x * u x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] f ∧
                  MeasureTheory.MemLp u₁' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
                    MeasureTheory.MemLp u'' 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1)) ∧
                      (∀ (φ : ℝ → ℝ),
                          ContDiff ℝ 1 φ →
                            HasCompactSupport φ →
                              tsupport φ ⊆ Set.Ioo 0 1 →
                                ∫ (x : ℝ) in 0..1, u₁' x * deriv φ x =
                                  -∫ (x : ℝ) in 0..1, u'' x * φ x) ∧
                        (fun x =>
                            -(deriv p x * u₁' x + p x * u'' x) +
                              q x * u x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)]
                          f
```

**Proof record:** [[Interval-Sturm-Liouville-Dirichlet-H2-Regularity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
