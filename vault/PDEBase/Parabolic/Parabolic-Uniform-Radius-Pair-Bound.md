---
type: "theorem"
title: "Uniform-radius pair bound for two subsolutions with a vanishing minimum"
summary: "For two bounded piecewise-smooth subsolutions whose pointwise minimum is nonpositive, there is a radius, independent of the centre and time, below which one of them is small on a parabolic cylinder."
tags: ["pde", "parabolic", "heat-equation", "subsolution", "density-drop", "project-lemma"]
aliases: ["uniform radius pair bound"]
lean: ["PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_uniform_radius_pair_bound"]
challenge: "Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$, $d, R_0, \eta > 0$, $C, M_0 \ge 0$ and $A = (15/16)^2/(n d)$. There is $r \in (0, R_0]$ such that for every $x_0$ and $\tau_0$ and every pair $f_1, f_2 : \mathbb R^n \times \mathbb R \to \mathbb R$, each of whose time slices for $\tau \in [\tau_0 - A R_0^2, \tau_0]$ is $C^2$ on all of $\mathbb R^n$, with, on $\overline{B}_{R_0}(x_0) \times [\tau_0 - A R_0^2, \tau_0]$, the rest of the regularity and the subsolution property of the density-drop lemma (see [[Parabolic-Density-Drop]]), both bounded above by $M_0$ and with $\min(f_1, f_2) \le 0$ pointwise, either $f_1 \le \eta$ on $\overline{B}_r(x_0) \times [\tau_0 - A r^2, \tau_0]$, or $f_2 \le \eta$ there.

## Why it matters

When two quantities cannot both be positive at once (for example the densities of two competing populations), this says that one of them is uniformly small on every small cylinder. The radius does not depend on the centre or the time, which is what an iteration over all cylinders needs.

## Proof idea

Let $\theta$ be the constant of [[Parabolic-Density-Drop]] and choose $R_1 \le R_0$ so small that $C A R_1^2 \le \theta\eta/4$, and $N$ with $(1-\theta)^N M_0 \le \eta/4$. Take $r = R_1/4^{2N}$. Starting from the cylinder of radius $R_1$, shrink the radius by a factor $4$ at each of $2N$ steps. At each step, since $\min(f_1, f_2) \le 0$, one of the two functions is nonpositive on at least half of a small ball at the initial time of the current cylinder, so the density drop lowers the bound on that function from $M$ to $(1-\theta)M + \theta\eta/4$ on the next cylinder. By pigeonhole, after $2N$ steps one of the two functions has been lowered at least $N$ times, and its bound is then at most $\eta$. The number of steps depends only on $\theta, M_0, \eta$, not on $x_0$ and $\tau_0$.

## Fidelity

A project lemma, harvested from a private formalization; no printed source states it. As for [[Parabolic-Density-Drop]], the hypotheses of the piecewise subsolution structure are spelled out in the Lean statement and `A` is introduced by an equation. The conclusion is a disjunction between the two functions, uniform in `x₀` and `τ₀`: the radius `r` is chosen before them. The hypotheses are satisfiable (take `f₁ = f₂ = 0`), and the disjunction is not trivially true, since `η > 0` is arbitrary while the functions may be large near the cylinder's bottom. **Restricted case (plan.md section 7).** As in [[Parabolic-Density-Drop]], the spatial regularity is global: each time slice of $f_1$ and of $f_2$ is assumed `ContDiff ℝ 2` on the whole of $\mathbb R^n$, while the other hypotheses and the conclusion concern the cylinder only. Functions given only on the cylinder must first be extended in $x$, which this lemma does not do; $-|x-2|$ and $x-2$ (with $n=R_0=1$, $x_0=0$) have the same cylinder data, and only the second is admitted. With this restriction stated, the Lean statement and this one agree.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates`

**Lean:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_uniform_radius_pair_bound`, in `PDEBase.Parabolic.LocalSubsolutionEstimates`

```lean
PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_uniform_radius_pair_bound {n : ℕ} (hn : 0 < n)
  {d R₀ C M₀ η A : ℝ} (hd : 0 < d) (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (hη : 0 < η)
  (hA : A = (15 / 16) ^ 2 / (↑n * d)) :
  ∃ r,
    0 < r ∧
      r ≤ R₀ ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ)
          (f₁ ft₁L ft₁R f₂ ft₂L ft₂R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          ContinuousOn (Function.uncurry f₁)
              (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
            (∀ τ ∈ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀, ContDiff ℝ 2 fun x => f₁ x τ) →
              ContinuousOn (fun p => fderiv ℝ (fun y => f₁ y p.2) p.1)
                  (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
                ContinuousOn (fun p => fderiv ℝ (fderiv ℝ fun y => f₁ y p.2) p.1)
                    (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
                  ContinuousOn (Function.uncurry ft₁L)
                      (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) (min 0 τ₀)) →
                    ContinuousOn (Function.uncurry ft₁R)
                        (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (max 0 (τ₀ - A * R₀ ^ 2)) τ₀) →
                      (∀ x ∈ Metric.closedBall x₀ R₀,
                          ∀ τ ∈ Set.Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
                            HasDerivAt (f₁ x) (ft₁L x τ) τ) →
                        (∀ x ∈ Metric.closedBall x₀ R₀,
                            ∀ τ ∈ Set.Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
                              HasDerivAt (f₁ x) (ft₁R x τ) τ) →
                          (∀ x ∈ Metric.closedBall x₀ R₀,
                              ∀ τ ∈ Set.Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
                                0 < f₁ x τ →
                                  ft₁L x τ - d * Laplacian.laplacian (fun y => f₁ y τ) x ≤ C) →
                            (∀ x ∈ Metric.closedBall x₀ R₀,
                                ∀ τ ∈ Set.Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
                                  0 < f₁ x τ →
                                    ft₁R x τ - d * Laplacian.laplacian (fun y => f₁ y τ) x ≤ C) →
                              ContinuousOn (Function.uncurry f₂)
                                  (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
                                (∀ τ ∈ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀, ContDiff ℝ 2 fun x => f₂ x τ) →
                                  ContinuousOn (fun p => fderiv ℝ (fun y => f₂ y p.2) p.1)
                                      (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
                                    ContinuousOn
                                        (fun p => fderiv ℝ (fderiv ℝ fun y => f₂ y p.2) p.1)
                                        (Metric.closedBall x₀ R₀ ×ˢ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀) →
                                      ContinuousOn (Function.uncurry ft₂L)
                                          (Metric.closedBall x₀ R₀ ×ˢ
                                            Set.Icc (τ₀ - A * R₀ ^ 2) (min 0 τ₀)) →
                                        ContinuousOn (Function.uncurry ft₂R)
                                            (Metric.closedBall x₀ R₀ ×ˢ
                                              Set.Icc (max 0 (τ₀ - A * R₀ ^ 2)) τ₀) →
                                          (∀ x ∈ Metric.closedBall x₀ R₀,
                                              ∀ τ ∈ Set.Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
                                                HasDerivAt (f₂ x) (ft₂L x τ) τ) →
                                            (∀ x ∈ Metric.closedBall x₀ R₀,
                                                ∀ τ ∈ Set.Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
                                                  HasDerivAt (f₂ x) (ft₂R x τ) τ) →
                                              (∀ x ∈ Metric.closedBall x₀ R₀,
                                                  ∀ τ ∈ Set.Ioo (τ₀ - A * R₀ ^ 2) (min 0 τ₀),
                                                    0 < f₂ x τ →
                                                      ft₂L x τ -
                                                          d *
                                                            Laplacian.laplacian (fun y => f₂ y τ)
                                                              x ≤
                                                        C) →
                                                (∀ x ∈ Metric.closedBall x₀ R₀,
                                                    ∀ τ ∈ Set.Ioo (max 0 (τ₀ - A * R₀ ^ 2)) τ₀,
                                                      0 < f₂ x τ →
                                                        ft₂R x τ -
                                                            d *
                                                              Laplacian.laplacian (fun y => f₂ y τ)
                                                                x ≤
                                                          C) →
                                                  (∀ y ∈ Metric.closedBall x₀ R₀,
                                                      ∀ τ ∈ Set.Icc (τ₀ - A * R₀ ^ 2) τ₀,
                                                        f₁ y τ ≤ M₀ ∧
                                                          f₂ y τ ≤ M₀ ∧ min (f₁ y τ) (f₂ y τ) ≤ 0) →
                                                    (∀ x ∈ Metric.closedBall x₀ r,
                                                        ∀ τ ∈ Set.Icc (τ₀ - A * r ^ 2) τ₀,
                                                          f₁ x τ ≤ η) ∨
                                                      ∀ x ∈ Metric.closedBall x₀ r,
                                                        ∀ τ ∈ Set.Icc (τ₀ - A * r ^ 2) τ₀,
                                                          f₂ x τ ≤ η
```

**Proof record:** [[Parabolic-Uniform-Radius-Pair-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
