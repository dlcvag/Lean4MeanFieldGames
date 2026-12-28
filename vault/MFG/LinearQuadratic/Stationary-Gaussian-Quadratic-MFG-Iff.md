---
type: "theorem"
title: "Characterization of stationary Gaussian-quadratic MFG solutions"
summary: "A normalized positive Gaussian-quadratic solution exists on ℝᵈ (d ≥ 1) if and only if β < 0, with uniquely determined parameters."
tags: ["mfg", "linear-quadratic", "explicit-solutions", "uniqueness"]
aliases: []
lean: ["MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ be an integer, let $\nu > 0$ and $\sigma > 0$, and let $\beta \in \mathbb{R}$. For real parameters $\alpha, \mu, \overline{H}$, write $u(x) = \alpha \lVert x \rVert^2$ and $m(x) = \mu \exp(-(\alpha/\nu)\lVert x \rVert^2)$ on Euclidean space $\mathbb{R}^d$.

First, there exist $\alpha, \mu, \overline{H} \in \mathbb{R}$ such that $m(x) > 0$ for all $x \in \mathbb{R}^d$, $m$ is Lebesgue integrable on $\mathbb{R}^d$ with $\int_{\mathbb{R}^d} m(x)\,dx = 1$, and
$$
-\nu \Delta u(x) + \frac{1}{2}\lVert \nabla u(x) \rVert^2 + \beta \lVert x \rVert^2 = \sigma \ln m(x) + \overline{H}
$$
for all $x \in \mathbb{R}^d$, if and only if $\beta < 0$.

Second, for any $\alpha, \mu, \overline{H} \in \mathbb{R}$ satisfying these conditions,
$$
\alpha = \frac{-\sigma + \sqrt{\sigma^2 - 8\nu^2\beta}}{4\nu}, \qquad
\mu = \left(\frac{\alpha}{\pi\nu}\right)^{d/2}, \qquad
\overline{H} = -2\nu d\alpha - \sigma \ln \mu.
$$

## Why it matters

This sharpens [[Stationary-Gaussian-Quadratic-MFG-Exists]] into a necessary and sufficient condition on the potential coefficient $\beta$, ruling out normalized Gaussian-quadratic solutions for $\beta \ge 0$ and showing that within the Gaussian-quadratic ansatz the parameters are uniquely fixed.

## Proof idea

For sufficiency, [[Stationary-Gaussian-Quadratic-MFG-Exists]] supplies the solution when $\beta < 0$. For necessity and uniqueness, positivity at $x = 0$ gives $\mu > 0$. If $\alpha \le 0$, then $m(x) \ge \mu$ everywhere on $\mathbb{R}^d$ ($d \ge 1$), contradicting integrability with unit mass by comparison with a wide Gaussian of integral greater than $1$. Thus $\alpha > 0$, and the Gaussian integral fixes $\mu = (\alpha/(\pi\nu))^{d/2}$. Evaluating the Hamilton–Jacobi equation at $x = 0$ determines $\overline{H} = -2\nu d\alpha - \sigma\ln\mu$, and evaluating at a unit basis vector $e_0$ yields $2\alpha^2 + (\sigma/\nu)\alpha + \beta = 0$, which forces $\beta < 0$ and selects the unique positive root for $\alpha$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.3, eq. (2.8), printed p. 16. The source constructs the solution for $\nu = \sigma = 1$; the Lean theorem generalizes to $\nu > 0$, $\sigma > 0$ and proves the sharp equivalence with $\beta < 0$ together with parameter uniqueness within the ansatz. Note that the stationary Fokker–Planck equation is not listed among the hypotheses on $(\alpha, \mu, \overline{H})$ because $m(x) = \mu\exp(-u(x)/\nu)$ satisfies it automatically by [[Gibbs-Boltzmann-Stationary-Fokker-Planck]]; omitting it makes the necessity and uniqueness clauses stronger.

Vacuity checks: $d > 0$ is genuinely required, since for $d = 0$ one has $\lVert x \rVert = 0$ identically and $(\alpha, \mu, \overline{H}) = (0, 1, 0)$ satisfies all conditions for every $\beta \in \mathbb{R}$. Positivity $m(x) > 0$ ensures $\ln m(x)$ and $\ln \mu$ are evaluated on strictly positive arguments, `Integrable m` prevents vacuous mass normalization, $\nu > 0$ prevents division by zero, and $u(x) = \alpha \lVert x \rVert^2$ is smooth so all derivatives are classical.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff {d : ℕ} (hd : 0 < d) {ν σ : ℝ}
  (hν : 0 < ν) (hσ : 0 < σ) (β : ℝ) :
  ((∃ α μ Hbar,
        have u := fun x => α * ‖x‖ ^ 2;
        have m := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2);
        (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
          MeasureTheory.Integrable m MeasureTheory.volume ∧
            ∫ (x : EuclideanSpace ℝ (Fin d)), m x = 1 ∧
              ∀ (x : EuclideanSpace ℝ (Fin d)),
                -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
                      1 / 2 * ‖gradient u x‖ ^ 2 +
                    β * ‖x‖ ^ 2 =
                  σ * Real.log (m x) + Hbar) ↔
      β < 0) ∧
    ∀ (α μ Hbar : ℝ),
      have u := fun x => α * ‖x‖ ^ 2;
      have m := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2);
      (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) →
        MeasureTheory.Integrable m MeasureTheory.volume →
          ∫ (x : EuclideanSpace ℝ (Fin d)), m x = 1 →
            (∀ (x : EuclideanSpace ℝ (Fin d)),
                -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
                      1 / 2 * ‖gradient u x‖ ^ 2 +
                    β * ‖x‖ ^ 2 =
                  σ * Real.log (m x) + Hbar) →
              α = (-σ + √(σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) ∧
                μ = (α / (Real.pi * ν)) ^ (↑d / 2) ∧ Hbar = -2 * ν * ↑d * α - σ * Real.log μ
```

**Proof record:** [[Stationary-Gaussian-Quadratic-MFG-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
