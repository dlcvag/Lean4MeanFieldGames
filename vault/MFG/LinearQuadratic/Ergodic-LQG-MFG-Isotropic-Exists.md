---
type: "theorem"
title: "Existence of an isotropic ergodic LQG MFG equilibrium"
summary: "For q + κ > 0, an explicit Gaussian-quadratic equilibrium solves the stationary isotropic ergodic LQG mean-field game on ℝᵈ."
tags: ["mfg", "linear-quadratic", "ergodic-lqg", "explicit-solutions"]
aliases: []
lean: ["MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["MR2928378", "BP"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ be an integer, let $\nu > 0$ and $q, \kappa \in \mathbb{R}$ satisfy $q + \kappa > 0$, and let $x_0 \in \mathbb{R}^d$. Define
$$
p = \sqrt{q + \kappa}, \qquad \lambda = \nu d p, \qquad \mu = \left(\frac{p}{2\pi\nu}\right)^{d/2},
$$
and define $u, m : \mathbb{R}^d \to \mathbb{R}$ on Euclidean space $\mathbb{R}^d$ by
$$
u(x) = \frac{p}{2}\lVert x - x_0 \rVert^2, \qquad m(x) = \mu \exp\!\left(-\frac{p}{2\nu}\lVert x - x_0 \rVert^2\right).
$$
Then $u \in C^\infty(\mathbb{R}^d)$, $m \in C^\infty(\mathbb{R}^d)$, $m(x) > 0$ for all $x \in \mathbb{R}^d$, $m$ is Lebesgue integrable on $\mathbb{R}^d$ with $\int_{\mathbb{R}^d} m(x)\,dx = 1$, the first-moment integrand $x \mapsto m(x) x$ is integrable on $\mathbb{R}^d$ with $\int_{\mathbb{R}^d} m(x) x\,dx = x_0$, and $(u, m, \lambda)$ solves the stationary ergodic LQG mean-field game system
$$
-\nu \Delta u(x) + \frac{1}{2}\lVert \nabla u(x) \rVert^2 + \lambda = \frac{q}{2}\lVert x - x_0 \rVert^2 + \frac{\kappa}{2}\left\lVert x - \int_{\mathbb{R}^d} m(y) y\,dy \right\rVert^2,
$$
$$
-\nu \Delta m(x) - \operatorname{div}(m \nabla u)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$.

## Why it matters

This is the canonical explicit equilibrium of an ergodic linear-quadratic-Gaussian mean-field game with nonlocal mean coupling, covering both herding ($\kappa > 0$) and moderate crowd aversion ($-q < \kappa < 0$). Its full classification within the centered Gaussian-quadratic family is given in [[Ergodic-LQG-MFG-Equilibrium-Iff]].

## Proof idea

Since $q + \kappa > 0$ and $\nu > 0$, we have $p > 0$ and $p/(2\nu) > 0$, so $m$ is a normalized Gaussian centered at $x_0$. By translation invariance and oddness of $y \mapsto \exp(-b\lVert y \rVert^2) y$, the first moment $x \mapsto m(x) x$ is integrable with integral $x_0$. Substituting $\nabla u(x) = p(x - x_0)$, $\Delta u(x) = pd$, $p^2 = q + \kappa$, and $\int m(y) y\,dy = x_0$ verifies the Hamilton–Jacobi equation pointwise, while [[Gibbs-Boltzmann-Stationary-Fokker-Planck]] gives the stationary Fokker–Planck equation.

## Fidelity

Sources: Bardi (2012) (`MR2928378`), Section 4, Theorem 4.1 i) (existence of exactly one quadratic-Gaussian solution under $2q+RA^2>0$, $2q+RA^2\ne-\beta$, with the explicit $s$, $\mu$, $\lambda$ of (31)–(32)), printed p. 11 of the HAL version hal-00664442, which was used; Bardi is one-dimensional. Bardi and Priuli (2014) (`BP`), Section 5, Theorem 3(i), printed p. 21, in arbitrary dimension and with matrix coefficients (existence of solutions of the form (46) under (45) if and only if (E$_\infty$) holds); the arXiv preprint arXiv:1401.1421v2 was used, so its numbering may differ from the published version. The Lean theorem specializes to the isotropic scalar-parameter model and does not claim uniqueness (that is in [[Ergodic-LQG-MFG-Equilibrium-Iff]]). Dictionary to the sources' mean-field system, checked by hand: with Bardi–Priuli's (44) and (46)–(49) take $R=I$, $A=0$, diffusion $\nu I$, $H=\Delta=x_0$, $\hat Q=\tfrac{q+\kappa}{2}I$, $\hat B=-\kappa I$, $\hat C=0$, $\hat D=\tfrac{\kappa}{2}I$ (symmetric $\hat B$), so that $\hat V[m](x)=\tfrac q2\lVert x-x_0\rVert^2+\tfrac\kappa2\lVert x-\int m\,y\,dy\rVert^2$; then $\Sigma=(p/\nu)I$, the Riccati equation (48) reads $p^2=q+\kappa$, assumption (45) reads $q+\kappa>0$, equation (49) reads $q\mu=qx_0$ for the mean $\mu$, and the matrix $B_\infty$ of (51) is $\tfrac q2I$, so (U$_\infty$) means $q\ne0$. The same dictionary in dimension one with Bardi's (26)–(31) gives $q_{\rm B}=\tfrac{q+\kappa}2$, $\beta=-\kappa$, $h=r=x_0$, $\gamma=\tfrac\kappa2$, $\eta=0$, $R=1$, $A=0$, with (29) reading $q+\kappa>0$ and $q\ne0$. The full rank condition (E$_\infty$) of Bardi–Priuli was not re-derived here.

Vacuity checks: $\nu > 0$ and $q + \kappa > 0$ ensure $p > 0$, $\mu > 0$, and $m(x) > 0$, with no division by zero or nonpositive real-power base. Both `Integrable m` and `Integrable (fun x => m x • x)` are proved explicitly alongside the mass and first-moment identities, so neither Bochner integral is vacuous. Both $u$ and $m$ are proved $C^\infty$, so all derivatives are classical. Note that $d > 0$ is unused in the existence proof itself (at $d = 0$ the formulas remain valid), matching the $d \ge 1$ convention of the sources and [[Ergodic-LQG-MFG-Equilibrium-Iff]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists {d : ℕ} (hd : 0 < d) {ν q κ : ℝ} (hν : 0 < ν)
  (hqκ : 0 < q + κ) (x₀ : EuclideanSpace ℝ (Fin d)) :
  have p := √(q + κ);
  have lam := ν * ↑d * p;
  have μ := (p / (2 * Real.pi * ν)) ^ (↑d / 2);
  have u := fun x => p / 2 * ‖x - x₀‖ ^ 2;
  have m := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - x₀‖ ^ 2);
  ContDiff ℝ (↑⊤) u ∧
    ContDiff ℝ (↑⊤) m ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
        MeasureTheory.Integrable m MeasureTheory.volume ∧
          ∫ (x : EuclideanSpace ℝ (Fin d)), m x = 1 ∧
            MeasureTheory.Integrable (fun x => m x • x) MeasureTheory.volume ∧
              ∫ (x : EuclideanSpace ℝ (Fin d)), m x • x = x₀ ∧
                (∀ (x : EuclideanSpace ℝ (Fin d)),
                    -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
                          1 / 2 * ‖gradient u x‖ ^ 2 +
                        lam =
                      q / 2 * ‖x - x₀‖ ^ 2 +
                        κ / 2 * ‖x - ∫ (y : EuclideanSpace ℝ (Fin d)), m y • y‖ ^ 2) ∧
                  ∀ (x : EuclideanSpace ℝ (Fin d)),
                    -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m) x) -
                        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                          ↑(fderiv ℝ (fun y => m y • gradient u y) x) =
                      0
```

**Proof record:** [[Ergodic-LQG-MFG-Isotropic-Exists.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
