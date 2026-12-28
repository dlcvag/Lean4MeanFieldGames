---
type: "theorem"
title: "Existence of a first-order torus quadratic-Gibbs MFG solution"
summary: "For smooth periodic V and ψ on ℝᵈ, an explicit periodic Gibbs triple solves the first-order stationary quadratic MFG with conservative drift ∇ψ."
tags: ["mfg", "linear-quadratic", "torus", "explicit-solutions"]
aliases: []
lean: ["MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists"]
challenge: "Challenges.MFG.LinearQuadratic.TorusQuadratic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, and let $V, \psi : \mathbb{R}^d \to \mathbb{R}$ be $C^\infty$ functions on Euclidean space $\mathbb{R}^d$ that are $\mathbb{Z}^d$-periodic in the sense of [[Smooth-Periodic-Function]]. Integrating over the Euclidean unit cell $(0, 1]^d$ of [[Torus-Measure]], define
$$
u(x) = -\psi(x) + \int_{(0, 1]^d} \psi(y)\,dy, \qquad
Z = \int_{(0, 1]^d} \exp\!\left(V(y) - \frac{1}{2}\lVert \nabla \psi(y) \rVert^2\right)dy,
$$
$$
m(x) = Z^{-1}\exp\!\left(V(x) - \frac{1}{2}\lVert \nabla \psi(x) \rVert^2\right), \qquad
\overline{H} = \ln Z.
$$
Then $Z > 0$, both $u$ and $m$ are $C^\infty$ and $\mathbb{Z}^d$-periodic, $m(x) > 0$ for all $x \in \mathbb{R}^d$, $\int_{(0, 1]^d} u(x)\,dx = 0$, $\int_{(0, 1]^d} m(x)\,dx = 1$, and $(u, m, \overline{H})$ solves the stationary first-order quadratic mean-field game system
$$
\frac{1}{2}\lVert \nabla u(x) \rVert^2 + \langle \nabla \psi(x), \nabla u(x) \rangle + V(x) = \ln m(x) + \overline{H},
$$
$$
-\operatorname{div}\bigl(m(\nabla u + \nabla \psi)\bigr)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$.

## Why it matters

This supplies an explicit family of smooth, strictly positive, normalized periodic equilibria for first-order mean-field games with logarithmic coupling and arbitrary smooth periodic potential $V$ and conservative drift $\nabla \psi$. Combined with [[Torus-Quadratic-MFG-Uniqueness]], it characterizes the unique smooth periodic solution in the conservative-drift case.

## Proof idea

Smoothness and $\mathbb{Z}^d$-periodicity of $V$ and $\psi$ carry over to $\nabla \psi$ and the strictly positive integrand $\exp(V - \frac{1}{2}\lVert \nabla \psi \rVert^2)$, whose integral $Z$ over $(0, 1]^d$ is strictly positive by continuity and periodicity. Shifting $-\psi$ by its cell average gives $\int_{(0, 1]^d} u = 0$, and dividing by $Z$ gives $\int_{(0, 1]^d} m = 1$. Since $\nabla u = -\nabla \psi$ everywhere, the flux $m(\nabla u + \nabla \psi)$ vanishes identically (solving the transport equation), and $\frac{1}{2}\lVert \nabla u \rVert^2 + \langle \nabla \psi, \nabla u \rangle + V = V - \frac{1}{2}\lVert \nabla \psi \rVert^2 = \ln m + \ln Z$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.1, eqs. (2.1)–(2.2), printed p. 15. In the source, eq. (2.1) is displayed in 1D notation where every zero-mean periodic drift $b$ is a derivative $\psi_x$, and the discussion transitions to $\psi : \mathbb{T}^d \to \mathbb{R}$; the Lean theorem states the $d$-dimensional version directly in terms of a smooth $\mathbb{Z}^d$-periodic potential $\psi$ with conservative drift $\nabla \psi$, for all $d \ge 0$.

Vacuity checks: $Z > 0$ and $m(x) > 0$ are proved, so $Z^{-1}$, $\ln Z$, and $\ln m(x)$ are never evaluated on nonpositive numbers. Smoothness of $V, \psi, u, m$ guarantees that all gradients and divergences are classical and that all integrals over the bounded cell $(0, 1]^d$ are genuine Bochner integrals of integrable functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.TorusQuadratic`

**Lean:** `MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists`, in `MFG.LinearQuadratic.TorusQuadratic`

```lean
MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists {d : ℕ}
  {V ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hV_smooth : ContDiff ℝ (↑⊤) V)
  (hV_per : AnalysisBase.Domains.IsPeriodic V) (hψ_smooth : ContDiff ℝ (↑⊤) ψ)
  (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
  have u := fun x =>
    -ψ x + ∫ (y : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, ψ y;
  have Z :=
    ∫ (y : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      Real.exp (V y - 1 / 2 * ‖gradient ψ y‖ ^ 2);
  have m := fun x => Z⁻¹ * Real.exp (V x - 1 / 2 * ‖gradient ψ x‖ ^ 2);
  have Hbar := Real.log Z;
  0 < Z ∧
    ContDiff ℝ (↑⊤) u ∧
      ContDiff ℝ (↑⊤) m ∧
        AnalysisBase.Domains.IsPeriodic u ∧
          AnalysisBase.Domains.IsPeriodic m ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u x = 0 ∧
                ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m x = 1 ∧
                  (∀ (x : EuclideanSpace ℝ (Fin d)),
                      1 / 2 * ‖gradient u x‖ ^ 2 + inner ℝ (gradient ψ x) (gradient u x) + V x =
                        Real.log (m x) + Hbar) ∧
                    ∀ (x : EuclideanSpace ℝ (Fin d)),
                      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                            ↑(fderiv ℝ (fun y => m y • (gradient u y + gradient ψ y)) x) =
                        0
```

**Proof record:** [[Torus-First-Order-Quadratic-Gibbs-Exists.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
