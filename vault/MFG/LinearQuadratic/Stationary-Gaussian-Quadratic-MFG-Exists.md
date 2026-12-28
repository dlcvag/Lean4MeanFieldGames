---
type: "theorem"
title: "Existence of a stationary Gaussian-quadratic MFG solution"
summary: "For confining quadratic potential β < 0, an explicit Gaussian-quadratic triple solves the stationary second-order logarithmic MFG on ℝᵈ."
tags: ["mfg", "linear-quadratic", "explicit-solutions"]
aliases: []
lean: ["MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ be an integer and let $\nu > 0$, $\sigma > 0$, and $\beta < 0$ be real parameters. Define
$$
\alpha = \frac{-\sigma + \sqrt{\sigma^2 - 8\nu^2\beta}}{4\nu}, \qquad
\mu = \left(\frac{\alpha}{\pi\nu}\right)^{d/2}, \qquad
\overline{H} = -2\nu d\alpha - \sigma \ln \mu,
$$
and define $u, m : \mathbb{R}^d \to \mathbb{R}$ on Euclidean space $\mathbb{R}^d$ by
$$
u(x) = \alpha \lVert x \rVert^2, \qquad m(x) = \mu \exp\!\left(-\frac{\alpha}{\nu} \lVert x \rVert^2\right).
$$
Then $\alpha > 0$, $\alpha$ solves the algebraic Riccati equation $2\alpha^2 + (\sigma/\nu)\alpha + \beta = 0$, $u \in C^\infty(\mathbb{R}^d)$, $m \in C^\infty(\mathbb{R}^d)$, $m(x) > 0$ for all $x \in \mathbb{R}^d$, $m$ is Lebesgue integrable on $\mathbb{R}^d$ with $\int_{\mathbb{R}^d} m(x)\,dx = 1$, and $(u, m, \overline{H})$ solves the stationary mean-field game system
$$
-\nu \Delta u(x) + \frac{1}{2}\lVert \nabla u(x) \rVert^2 + \beta \lVert x \rVert^2 = \sigma \ln m(x) + \overline{H},
$$
$$
-\nu \Delta m(x) - \operatorname{div}(m \nabla u)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$.

## Why it matters

This is the benchmark explicit whole-space solution of a stationary second-order mean-field game with logarithmic coupling, providing a concrete test case and showing that confining quadratic potentials ($\beta < 0$) yield normalized Gaussian equilibria. Its converse and parameter uniqueness are given in [[Stationary-Gaussian-Quadratic-MFG-Iff]].

## Proof idea

Since $\nu > 0$, $\sigma > 0$, and $\beta < 0$, the discriminant satisfies $\sigma^2 - 8\nu^2\beta > \sigma^2$, giving $\alpha > 0$ and the quadratic relation $2\alpha^2 + (\sigma/\nu)\alpha + \beta = 0$. The Gaussian integral $\int_{\mathbb{R}^d} \exp(-(\alpha/\nu)\lVert x \rVert^2)\,dx = (\pi\nu/\alpha)^{d/2}$ establishes integrability and unit mass of $m$. Substituting $\nabla u(x) = 2\alpha x$, $\Delta u(x) = 2\alpha d$, and $\ln m(x) = \ln \mu - (\alpha/\nu)\lVert x \rVert^2$ verifies the Hamilton–Jacobi equation pointwise, and [[Gibbs-Boltzmann-Stationary-Fokker-Planck]] gives the Fokker–Planck equation.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.3, eq. (2.8), printed p. 16. The source sets $\nu = 1$ and $\sigma = 1$ and poses the system on $\mathbb{R}^d$ with $d \ge 1$ while printing $\int_{\mathbb{R}} m\,dx = 1$; the Lean theorem generalizes to arbitrary $\nu > 0$ and $\sigma > 0$ and integrates over $\mathbb{R}^d$.

Vacuity checks: $\nu > 0$, $\sigma > 0$, and $\beta < 0$ ensure $\alpha > 0$, $\mu > 0$, and $m(x) > 0$, so there is no division by zero, no nonpositive base in the real power, and no logarithm of a nonpositive number. Both `ContDiff ℝ ∞ u` and `ContDiff ℝ ∞ m` are proved, so all derivatives are classical. `Integrable m` is proved alongside $\int m = 1$, so the mass integral is genuine. Note that the hypothesis $d > 0$ is not used in the existence proof itself (at $d = 0$ the formulas still give $m \equiv 1$ with unit mass), but it matches the source and [[Stationary-Gaussian-Quadratic-MFG-Iff]] where $d > 0$ is essential.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists {d : ℕ} (hd : 0 < d) {ν σ β : ℝ}
  (hν : 0 < ν) (hσ : 0 < σ) (hβ : β < 0) :
  have α := (-σ + √(σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν);
  have μ := (α / (Real.pi * ν)) ^ (↑d / 2);
  have Hbar := -2 * ν * ↑d * α - σ * Real.log μ;
  have u := fun x => α * ‖x‖ ^ 2;
  have m := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2);
  0 < α ∧
    2 * α ^ 2 + σ / ν * α + β = 0 ∧
      ContDiff ℝ (↑⊤) u ∧
        ContDiff ℝ (↑⊤) m ∧
          (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
            MeasureTheory.Integrable m MeasureTheory.volume ∧
              ∫ (x : EuclideanSpace ℝ (Fin d)), m x = 1 ∧
                (∀ (x : EuclideanSpace ℝ (Fin d)),
                    -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
                          1 / 2 * ‖gradient u x‖ ^ 2 +
                        β * ‖x‖ ^ 2 =
                      σ * Real.log (m x) + Hbar) ∧
                  ∀ (x : EuclideanSpace ℝ (Fin d)),
                    -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m) x) -
                        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                          ↑(fderiv ℝ (fun y => m y • gradient u y) x) =
                      0
```

**Proof record:** [[Stationary-Gaussian-Quadratic-MFG-Exists.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
