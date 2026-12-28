---
type: "theorem"
title: "Existence of a second-order torus quadratic-Gibbs MFG solution"
summary: "For any smooth periodic ψ on ℝᵈ and positive ν, σ, an explicit periodic Gibbs triple and matched smooth periodic potential V solve the second-order stationary quadratic MFG."
tags: ["mfg", "linear-quadratic", "torus", "explicit-solutions", "project-lemma"]
aliases: []
lean: ["MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists"]
challenge: "Challenges.MFG.LinearQuadratic.TorusQuadratic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\nu > 0$ and $\sigma > 0$, and let $\psi : \mathbb{R}^d \to \mathbb{R}$ be a $C^\infty$ function on Euclidean space $\mathbb{R}^d$ that is $\mathbb{Z}^d$-periodic in the sense of [[Smooth-Periodic-Function]]. Integrating over the Euclidean unit cell $(0, 1]^d$ of [[Torus-Measure]], define
$$
u(x) = \psi(x) - \int_{(0, 1]^d} \psi(y)\,dy, \qquad
Z = \int_{(0, 1]^d} \exp\!\left(-\frac{\psi(y)}{\nu}\right)dy,
$$
$$
m(x) = Z^{-1}\exp\!\left(-\frac{\psi(x)}{\nu}\right), \qquad
\overline{H} = \sigma \ln Z,
$$
and define the matched potential $V : \mathbb{R}^d \to \mathbb{R}$ by
$$
V(x) = \nu \Delta \psi(x) - \frac{1}{2}\lVert \nabla \psi(x) \rVert^2 - \frac{\sigma}{\nu}\psi(x).
$$
Then $Z > 0$, the functions $u$, $m$, and $V$ are $C^\infty$ and $\mathbb{Z}^d$-periodic, $m(x) > 0$ for all $x \in \mathbb{R}^d$, $\int_{(0, 1]^d} u(x)\,dx = 0$, $\int_{(0, 1]^d} m(x)\,dx = 1$, and $(u, m, \overline{H})$ solves the stationary second-order quadratic mean-field game system
$$
-\nu \Delta u(x) + \frac{1}{2}\lVert \nabla u(x) \rVert^2 + V(x) = \sigma \ln m(x) + \overline{H},
$$
$$
-\nu \Delta m(x) - \operatorname{div}(m \nabla u)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$.

## Why it matters

This manufactures an explicit family of smooth, strictly positive, normalized periodic equilibria for the second-order stationary quadratic mean-field game with logarithmic coupling, providing non-trivial test solutions for [[Torus-Quadratic-MFG-Uniqueness]] and for second-order regularity estimates on the torus.

## Proof idea

Smoothness and periodicity of $\psi$ transfer to $\nabla \psi$, $\Delta \psi$, $u$, $m$, and $V$. Positivity and continuity of $\exp(-\psi/\nu)$ give $Z > 0$, $m > 0$, $\int_{(0, 1]^d} m = 1$, and $\int_{(0, 1]^d} u = 0$. Since $\nabla u = \nabla \psi$ and $\Delta u = \Delta \psi$, substituting the formula for $V$ and $\ln m = -\ln Z - \psi/\nu$ verifies the Hamilton–Jacobi equation pointwise. Writing $m(x) = (Z^{-1}\exp(-\bar{\psi}/\nu))\exp(-u(x)/\nu)$ where $\bar{\psi} = \int_{(0, 1]^d} \psi$, the stationary Fokker–Planck equation follows directly from [[Gibbs-Boltzmann-Stationary-Fokker-Planck]].

## Fidelity

Project lemma: no source prints this theorem. Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.3, printed p. 16, prints only the ansatz $m = \mu e^{-u}$ in a Euclidean Gaussian example, and §6.1, eq. (6.1), printed p. 61, states the torus system; the construction from an arbitrary smooth periodic $\psi$ is the project's own, and the sections are cited as context only. This is an inverse (manufactured-potential) construction: given $\psi$, it produces a matched smooth periodic potential $V$ for which the Gibbs–Boltzmann pair $(u, m, \overline{H})$ solves the second-order periodic system (6.1) with viscosity $\nu > 0$ and logarithmic coupling $\sigma \ln m$.

Vacuity checks: $\nu > 0$ prevents division by zero in $-\psi/\nu$ and $\sigma/\nu$; $Z > 0$ and $m(x) > 0$ are proved, so $Z^{-1}$, $\ln Z$, and $\ln m(x)$ are evaluated only on strictly positive numbers. Smoothness of $\psi, u, m, V$ guarantees classical derivatives and genuine Bochner integrals on $(0, 1]^d$. Note that the hypothesis $\sigma > 0$ is not used in the proof itself (the algebraic identities hold for any $\sigma \in \mathbb{R}$), though $\sigma > 0$ is the monotone-coupling regime of the source.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.TorusQuadratic`

**Lean:** `MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists`, in `MFG.LinearQuadratic.TorusQuadratic`

```lean
MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists {d : ℕ} {ν σ : ℝ} (hν : 0 < ν)
  (hσ : 0 < σ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_smooth : ContDiff ℝ (↑⊤) ψ)
  (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
  have u := fun x =>
    ψ x - ∫ (y : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, ψ y;
  have Z :=
    ∫ (y : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, Real.exp (-ψ y / ν);
  have m := fun x => Z⁻¹ * Real.exp (-ψ x / ν);
  have Hbar := σ * Real.log Z;
  have V := fun x =>
    ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient ψ) x) -
        1 / 2 * ‖gradient ψ x‖ ^ 2 -
      σ / ν * ψ x;
  0 < Z ∧
    ContDiff ℝ (↑⊤) u ∧
      ContDiff ℝ (↑⊤) m ∧
        ContDiff ℝ (↑⊤) V ∧
          AnalysisBase.Domains.IsPeriodic u ∧
            AnalysisBase.Domains.IsPeriodic m ∧
              AnalysisBase.Domains.IsPeriodic V ∧
                (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
                  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u x =
                      0 ∧
                    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x =
                        1 ∧
                      (∀ (x : EuclideanSpace ℝ (Fin d)),
                          -ν *
                                  (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                                    ↑(fderiv ℝ (gradient u) x) +
                                1 / 2 * ‖gradient u x‖ ^ 2 +
                              V x =
                            σ * Real.log (m x) + Hbar) ∧
                        ∀ (x : EuclideanSpace ℝ (Fin d)),
                          -ν *
                                (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                                  ↑(fderiv ℝ (gradient m) x) -
                              (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                                ↑(fderiv ℝ (fun y => m y • gradient u y) x) =
                            0
```

**Proof record:** [[Torus-Second-Order-Quadratic-Gibbs-Exists.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
