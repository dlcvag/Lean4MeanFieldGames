---
type: "theorem"
title: "Localized mean-value inequality for nonnegative heat subsolutions"
summary: "The value at the top centre of a cylinder of a nonnegative subsolution of the heat equation, with an optional downward jump in time, is bounded by a constant times its integral over the cylinder."
tags: ["pde", "parabolic", "heat-equation", "subsolution", "mean-value", "project-lemma"]
aliases: ["parabolic mean value inequality"]
lean: ["PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_mean_value_inequality"]
challenge: "Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates"
task: "PARABOLIC-MEAN-VALUE-DENSITY-DROP"
sources: []
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $d, r, \rho > 0$. There is a constant $C > 0$, depending only on $n, d, r, \rho$, with the following property. Let $x_0 \in \mathbb{R}^n$, $t_0 \in \mathbb{R}$ and $t_s \in [t_0 - \rho, t_0]$, and write $B = \overline{B}_r(x_0)$ for the closed ball and $B^\circ$ for the open ball. Let $w_L : B \times [t_0 - \rho, t_s] \to \mathbb{R}$ and $w_R : B \times [t_s, t_0] \to \mathbb{R}$ be

* continuous and nonnegative,
* $C^2$ in $x$ on $B^\circ$ for each fixed time,
* differentiable in $t$ on the open time interval at every point of $B$, with time derivatives $\partial_t w_L$, $\partial_t w_R$ that extend continuously to $B \times [t_0 - \rho, t_s]$ and $B \times [t_s, t_0]$ respectively,
* subsolutions: $\partial_t w - d\,\Delta w \le 0$ at every point of $B^\circ$ and every time in the open interval.

Suppose $w_R(\cdot, t_s) \le w_L(\cdot, t_s)$ on $B$ (so a downward jump at $t_s$ is allowed). Then
$$
w_R(x_0, t_0) \le C\left(\int_{t_0-\rho}^{t_s}\!\!\int_{B} w_L\,dy\,ds + \int_{t_s}^{t_0}\!\!\int_{B} w_R\,dy\,ds\right).
$$
The case $t_s = t_0$ has an empty right cylinder and still holds. No hypothesis is hidden: the Lean statement lists exactly these assumptions, and the constant is chosen before $x_0$, $t_0$, $t_s$ and the functions.

## Why it matters

This is the local boundedness half of the parabolic De Giorgi–Nash–Moser and weak Harnack arguments in their simplest form: a nonnegative subsolution is controlled pointwise by its integral. The downward jump lets one apply it to a function that is cut off, or truncated, at a time $t_s$, as in density-drop arguments for the heat equation.

## Proof idea

Choose a cube $Q$ of half-side $L = r/(2\sqrt{n})$ centred at $x_0$, which lies in the ball. Multiply the subsolution inequality by a test function built from the heat kernel run backwards from the top time $t_0$, with a smooth spatial cutoff supported in $Q$ and a causal time cutoff, and integrate over $Q$ and over each time interval. Green's identity on the cube moves the Laplacian onto the test function, with no boundary terms because the cutoff is compactly supported, and the time derivative is integrated by parts, leaving a term at $t_s$ with the right sign (this is where $w_R(\cdot,t_s)\le w_L(\cdot,t_s)$ enters). As the evaluation time approaches $t_0$, the heat kernel acts as an approximate identity at $x_0$ and produces $w_R(x_0, t_0)$. The remaining terms are bounded by the integral of $w$ times a bound on the test function and its derivatives, uniform on the cylinder, and this uniform bound is the constant $C$.

## Fidelity

No printed source states this inequality in this form: it is a project lemma, harvested from a private formalization, and it is not tagged to a book or paper. It is a standard step of local parabolic regularity (compare the mean-value property of subsolutions in Lieberman or in Evans, §2.3), but the version with a jump at $t_s$ and with general $d > 0$ is not printed in a source known to the author.

The Lean statement spells out the two pieces of the piecewise subsolution as separate hypotheses (the structure `ParabolicSubsolPiece` of the proof packages the same data), so the challenge needs no definition. The functions are taken as maps `EuclideanSpace ℝ (Fin n) → ℝ → ℝ` with the space variable first; the Laplacian is Mathlib's `Laplacian.laplacian` of the time slice. The time derivative is given as an explicit function that `HasDerivAt` ties to the function in the open interval, so there is no junk-value use of `deriv`. Positive dimension is assumed (`hn`), since for $n = 0$ the ball is a point. There is no vacuity: the hypotheses hold for example for the constant $w \equiv c \ge 0$ with $\partial_t w = 0$. The integrals are over a bounded closed ball of a continuous function on a compact time interval, so none is a junk value. The Lean statement and this one agree on all points above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.LocalSubsolutionEstimates`

**Lean:** `PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_mean_value_inequality`, in `PDEBase.Parabolic.LocalSubsolutionEstimates`

```lean
PDEBase.Parabolic.LocalSubsolutionEstimates.parabolic_mean_value_inequality {n : ℕ} (hn : 0 < n)
  {d r ρ : ℝ} (hd : 0 < d) (hr : 0 < r) (hρ : 0 < ρ) :
  ∃ C > 0,
    ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ t_s : ℝ),
      t_s ∈ Set.Icc (t₀ - ρ) t₀ →
        ∀ (wL wR wtL wtR : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          ContinuousOn (Function.uncurry wL) (Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - ρ) t_s) →
            ContinuousOn (Function.uncurry wR) (Metric.closedBall x₀ r ×ˢ Set.Icc t_s t₀) →
              (∀ y ∈ Metric.closedBall x₀ r, ∀ t ∈ Set.Icc (t₀ - ρ) t_s, 0 ≤ wL y t) →
                (∀ y ∈ Metric.closedBall x₀ r, ∀ t ∈ Set.Icc t_s t₀, 0 ≤ wR y t) →
                  (∀ t ∈ Set.Icc (t₀ - ρ) t_s,
                      ContDiffOn ℝ 2 (fun y => wL y t) (Metric.ball x₀ r)) →
                    (∀ t ∈ Set.Icc t_s t₀, ContDiffOn ℝ 2 (fun y => wR y t) (Metric.ball x₀ r)) →
                      ContinuousOn (Function.uncurry wtL)
                          (Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - ρ) t_s) →
                        ContinuousOn (Function.uncurry wtR)
                            (Metric.closedBall x₀ r ×ˢ Set.Icc t_s t₀) →
                          (∀ y ∈ Metric.closedBall x₀ r,
                              ∀ t ∈ Set.Ioo (t₀ - ρ) t_s, HasDerivAt (wL y) (wtL y t) t) →
                            (∀ y ∈ Metric.closedBall x₀ r,
                                ∀ t ∈ Set.Ioo t_s t₀, HasDerivAt (wR y) (wtR y t) t) →
                              (∀ y ∈ Metric.ball x₀ r,
                                  ∀ t ∈ Set.Ioo (t₀ - ρ) t_s,
                                    wtL y t - d * Laplacian.laplacian (fun z => wL z t) y ≤ 0) →
                                (∀ y ∈ Metric.ball x₀ r,
                                    ∀ t ∈ Set.Ioo t_s t₀,
                                      wtR y t - d * Laplacian.laplacian (fun z => wR z t) y ≤ 0) →
                                  (∀ y ∈ Metric.closedBall x₀ r, wR y t_s ≤ wL y t_s) →
                                    wR x₀ t₀ ≤
                                      C *
                                        ((∫ (s : ℝ) in t₀ - ρ..t_s,
                                            ∫ (y : EuclideanSpace ℝ (Fin n)) in
                                              Metric.closedBall x₀ r, wL y s) +
                                          ∫ (s : ℝ) in t_s..t₀,
                                            ∫ (y : EuclideanSpace ℝ (Fin n)) in
                                              Metric.closedBall x₀ r, wR y s)
```

**Proof record:** [[Parabolic-Mean-Value-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
