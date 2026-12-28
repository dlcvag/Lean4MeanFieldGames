---
type: "theorem"
title: "Density drop for subsolutions of the heat equation"
summary: "A bounded piecewise-smooth subsolution that is nonpositive on half of a small ball at the initial time of a parabolic cylinder has its supremum on a smaller later cylinder reduced by a fixed fraction, up to an error proportional to the source bound."
tags: ["pde", "parabolic", "heat-equation", "subsolution", "weak-harnack", "density-drop", "project-lemma"]
aliases: ["parabolic density drop"]
lean: ["PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_density_drop"]
challenge: "Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$. There is $\theta \in (0,1]$, depending only on $n$, such that the following holds. Let $d, R > 0$, $C, M \ge 0$, put $A = (15/16)^2/(n d)$ and let $\tau_0 - \tau_{lo} = A R^2$. Let $f:\mathbb R^n\times\mathbb R\to\mathbb R$ satisfy

* for each $\tau \in [\tau_{lo}, \tau_0]$ the slice $f(\cdot,\tau)$ is $C^2$ on all of $\mathbb R^n$ (a global hypothesis; see Fidelity), and on $\overline{B}_R(x_0) \times [\tau_{lo}, \tau_0]$ the function $f$ and its first and second spatial derivatives are jointly continuous;
* $f$ is piecewise $C^1$ in time with a single possible corner at $\tau = 0$: on the open intervals $(\tau_{lo}, \min(0,\tau_0))$ and $(\max(0,\tau_{lo}), \tau_0)$ it has time derivatives $f_L$ and $f_R$ that extend continuously to the closed intervals;
* $\partial_\tau f - d\,\Delta f \le C$ wherever $f > 0$ (at every point of the closed ball in the open time intervals);
* $f \le M$.

Let $E \subseteq B_{R/32}(x_0)$ be measurable with $|B_{R/32}| \le 2|E|$ and $f(\cdot, \tau_{lo}) \le 0$ on $E$. Then
$$
f(x,\tau) \le (1-\theta) M + C A R^2 \quad\text{for } x \in \overline{B}_{R/4}(x_0),\ \tau \in [\tau_0 - A R^2/8,\ \tau_0].
$$

## Why it matters

This is the oscillation-decay step of the weak Harnack inequality for the heat equation, in the form used to show that a one-sided bounded function with a subsolution property on its positivity set decays toward its sup. Iterated over shrinking cylinders it gives Hölder-type estimates for the barrier arguments in mean field game analysis.

## Proof idea

The positive part $f^+$ is approximated by smooth convex functions of $f$ and the result mollified in time, which gives a smooth subsolution of $\partial_\tau - d\Delta \le C$ on the whole cylinder. After the source term is absorbed by a linear-in-time correction and the cylinder is rescaled to the unit ball, $M$ minus the smoothed function is a nonnegative supersolution of the heat equation that is at least a fixed multiple of $M$ on the set $E$. Two applications of the heat-ball measure step (a nonnegative supersolution at least $a$ on half of $B_{1/32}$ is at least $c_n a$ on $\overline{B}_{1/2}$ a fixed time later, and then on the full ball) give the factor $\theta = c_n^2$; the time step fixes $A = (15/16)^2/(nd)$. Undoing the rescaling gives the bound on $\overline{B}_{R/4} \times [\tau_0 - AR^2/8, \tau_0]$. The heat-ball step is itself proved by a weak maximum principle comparison, first with the heat flow of a continuous bump below the initial data and then with an explicit barrier.

## Fidelity

No printed source states this lemma in this form: it is a project lemma, harvested from a private formalization, where the same statement is used with a structure `PiecewiseParabolicSubsol` packaging the hypotheses (here spelled out in the challenge, so the challenge needs no definition). The Lean statement introduces `A` with the equation `A = (15/16)^2 / (n d)`. The heat-ball measure step is proved here from a weak maximum principle and explicit heat-kernel and barrier estimates, not imported. Conventions: `Laplacian.laplacian` is Mathlib's, applied to the time slice `fun y => f y τ`; time derivatives are explicit functions `ftL`, `ftR` tied by `HasDerivAt`, so `deriv` junk values do not occur. Positive dimension is assumed. The hypotheses are not vacuous: `f ≡ 0` satisfies all of them with `M = C = 0` and `E` the ball. The subsolution inequality is required only where `f > 0`, as in the source; this is weaker than requiring it everywhere, so the statement is the stronger one. **Restricted case (plan.md section 7).** The regularity in space is global: each time slice `fun x => f x τ` is assumed `ContDiff ℝ 2` on the whole of $\mathbb R^n$, not only near $\overline{B}_R(x_0)$, while every other hypothesis concerns the cylinder only. So the statement is about functions on $\mathbb R^n\times\mathbb R$ whose slices are $C^2$ everywhere, and a function given only on the cylinder must first be extended to a $C^2$ function of $x$ on all of $\mathbb R^n$; that extension is not part of this lemma. For example $f(x,\tau)=-|x-2|$ with $n=R=1$, $x_0=0$ has the same data on the cylinder as $x-2$, but only the second satisfies the Lean hypothesis. The conclusion concerns the cylinder only. With this restriction stated, the Lean statement and this one agree.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates`

**Lean:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_density_drop`, in `PDEBase.Parabolic.LocalSubsolutionEstimates`

```lean
PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_density_drop {n : ℕ} (hn : 0 < n) :
  ∃ θ,
    0 < θ ∧
      θ ≤ 1 ∧
        ∀ {d R C M τ_lo τ₀ A : ℝ},
          0 < d →
            0 < R →
              0 ≤ C →
                0 ≤ M →
                  A = (15 / 16) ^ 2 / (↑n * d) →
                    τ₀ - τ_lo = A * R ^ 2 →
                      ∀ (x₀ : EuclideanSpace ℝ (Fin n))
                        (f ftL ftR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
                        ContinuousOn (Function.uncurry f)
                            (Metric.closedBall x₀ R ×ˢ Set.Icc τ_lo τ₀) →
                          (∀ τ ∈ Set.Icc τ_lo τ₀, ContDiff ℝ 2 fun x => f x τ) →
                            ContinuousOn (fun p => fderiv ℝ (fun y => f y p.2) p.1)
                                (Metric.closedBall x₀ R ×ˢ Set.Icc τ_lo τ₀) →
                              ContinuousOn (fun p => fderiv ℝ (fderiv ℝ fun y => f y p.2) p.1)
                                  (Metric.closedBall x₀ R ×ˢ Set.Icc τ_lo τ₀) →
                                ContinuousOn (Function.uncurry ftL)
                                    (Metric.closedBall x₀ R ×ˢ Set.Icc τ_lo (min 0 τ₀)) →
                                  ContinuousOn (Function.uncurry ftR)
                                      (Metric.closedBall x₀ R ×ˢ Set.Icc (max 0 τ_lo) τ₀) →
                                    (∀ x ∈ Metric.closedBall x₀ R,
                                        ∀ τ ∈ Set.Ioo τ_lo (min 0 τ₀),
                                          HasDerivAt (f x) (ftL x τ) τ) →
                                      (∀ x ∈ Metric.closedBall x₀ R,
                                          ∀ τ ∈ Set.Ioo (max 0 τ_lo) τ₀,
                                            HasDerivAt (f x) (ftR x τ) τ) →
                                        (∀ x ∈ Metric.closedBall x₀ R,
                                            ∀ τ ∈ Set.Ioo τ_lo (min 0 τ₀),
                                              0 < f x τ →
                                                ftL x τ -
                                                    d * Laplacian.laplacian (fun y => f y τ) x ≤
                                                  C) →
                                          (∀ x ∈ Metric.closedBall x₀ R,
                                              ∀ τ ∈ Set.Ioo (max 0 τ_lo) τ₀,
                                                0 < f x τ →
                                                  ftR x τ -
                                                      d * Laplacian.laplacian (fun y => f y τ) x ≤
                                                    C) →
                                            (∀ y ∈ Metric.closedBall x₀ R,
                                                ∀ τ ∈ Set.Icc τ_lo τ₀, f y τ ≤ M) →
                                              ∀ (E : Set (EuclideanSpace ℝ (Fin n))),
                                                MeasurableSet E →
                                                  E ⊆ Metric.ball x₀ (R / 32) →
                                                    MeasureTheory.volume (Metric.ball x₀ (R / 32)) ≤
                                                        2 * MeasureTheory.volume E →
                                                      (∀ y ∈ E, f y τ_lo ≤ 0) →
                                                        ∀ x ∈ Metric.closedBall x₀ (R / 4),
                                                          ∀ τ ∈ Set.Icc (τ₀ - A * R ^ 2 / 8) τ₀,
                                                            f x τ ≤ (1 - θ) * M + C * (A * R ^ 2)
```

**Proof record:** [[Parabolic-Density-Drop.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
