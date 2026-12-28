---
type: "theorem"
title: "Quadratic Hopf–Cole Fokker–Planck reduction on the torus"
summary: "If C² periodic (u, v) solve the coupled semilinear elliptic system, then m = exp((v − u)/2) solves the stationary quadratic HJB–Fokker–Planck system with drift P + ∇u."
tags: ["mfg", "linear-quadratic", "torus", "hopf-cole"]
aliases: []
lean: ["MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction"]
challenge: "Challenges.MFG.LinearQuadratic.TorusQuadratic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $P \in \mathbb{R}^d$, let $V : \mathbb{R}^d \to \mathbb{R}$, and let $u, v \in C^2(\mathbb{R}^d, \mathbb{R})$ be $\mathbb{Z}^d$-periodic in the sense of [[Smooth-Periodic-Function]]. Suppose that for every $x \in \mathbb{R}^d$,
$$
-\Delta u(x) + \frac{1}{2}\lVert P + \nabla u(x) \rVert^2 + V(x) = \frac{v(x) - u(x)}{2},
$$
$$
\Delta v(x) + \frac{1}{2}\lVert P + \nabla v(x) \rVert^2 + V(x) = \frac{v(x) - u(x)}{2}.
$$
Define $m : \mathbb{R}^d \to \mathbb{R}$ by $m(x) = \exp\bigl((v(x) - u(x))/2\bigr)$. Then $m \in C^2(\mathbb{R}^d, \mathbb{R})$, $m$ is $\mathbb{Z}^d$-periodic, $m(x) > 0$ for all $x \in \mathbb{R}^d$, and $(u, m)$ solves
$$
-\Delta u(x) + \frac{1}{2}\lVert P + \nabla u(x) \rVert^2 + V(x) = \ln m(x),
$$
$$
-\Delta m(x) - \operatorname{div}\bigl(m(P + \nabla u)\bigr)(x) = 0
$$
pointwise for every $x \in \mathbb{R}^d$.

## Why it matters

The Hopf–Cole transformation turns the stationary second-order quadratic mean-field game with logarithmic coupling into a symmetric coupled system of semilinear elliptic equations in $(u, v)$, which admits variational and elliptic PDE methods without dealing directly with a transport-diffusion Fokker–Planck equation.

## Proof idea

Setting $w = (v - u)/2$, we have $m = e^w \in C^2$, $m$ is periodic and strictly positive, and $\ln m = w$, immediately yielding the Hamilton–Jacobi equation from the $u$-equation. Using $\nabla m = m \nabla w$ and the product rule $\operatorname{div}(\varphi X) = \langle \nabla \varphi, X \rangle + \varphi \operatorname{div} X$, we expand both $\Delta m$ and $\operatorname{div}(m(P + \nabla u))$. Setting $A = P + \nabla v$ and $B = P + \nabla u$ so $\nabla w = \frac{1}{2}(A - B)$, the quadratic inner-product terms simplify to $\frac{1}{4}m(\lVert A \rVert^2 - \lVert B \rVert^2)$, and the Laplacian terms combine to $\frac{1}{2}m(\Delta v + \Delta u)$. Subtracting the two elliptic equations cancels $V$ and $(v - u)/2$, showing $\Delta v + \Delta u + \frac{1}{2}\lVert A \rVert^2 - \frac{1}{2}\lVert B \rVert^2 = 0$, hence $-\Delta m - \operatorname{div}(m(P + \nabla u)) = 0$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §2.2, eqs. (2.4)–(2.7), printed p. 16. The source includes an ergodic constant $\overline{H}$ in eq. (2.4) and normalizes $\int_{\mathbb{T}^d} m = 1$; in the Lean theorem $\overline{H}$ is absorbed into $V$ and $m = \exp((v - u)/2)$ is not normalized to unit mass. The theorem formalizes the forward reduction from the coupled $(u, v)$ system (2.6) to the HJB–Fokker–Planck system (2.4) with unit viscosity $\nu = 1$ for any $d \ge 0$.

Vacuity checks: `ContDiff ℝ 2 u` and `ContDiff ℝ 2 v` guarantee that $m$ is $C^2$ and that $\nabla u$, $\nabla v$, $\nabla m$, and $m(P + \nabla u)$ are $C^1$, so all gradients, Laplacians, and divergences are classical. Since $m(x) > 0$ everywhere, $\ln m(x)$ is evaluated only on strictly positive arguments. No integrals appear, and no regularity of $V$ is needed because $V$ cancels pointwise. The hypotheses are satisfiable (for instance, $u = v = 0$, $P = 0$, $V = 0$ gives $m \equiv 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.TorusQuadratic`

**Lean:** `MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction`, in `MFG.LinearQuadratic.TorusQuadratic`

```lean
MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction {d : ℕ} (P : EuclideanSpace ℝ (Fin d))
  (V : EuclideanSpace ℝ (Fin d) → ℝ) {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ 2 u)
  (hv_cd : ContDiff ℝ 2 v) (hu_per : AnalysisBase.Domains.IsPeriodic u)
  (hv_per : AnalysisBase.Domains.IsPeriodic v)
  (hu_eq :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
            1 / 2 * ‖P + gradient u x‖ ^ 2 +
          V x =
        (v x - u x) / 2)
  (hv_eq :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient v) x) +
            1 / 2 * ‖P + gradient v x‖ ^ 2 +
          V x =
        (v x - u x) / 2) :
  have m := fun x => Real.exp ((v x - u x) / 2);
  ContDiff ℝ 2 m ∧
    AnalysisBase.Domains.IsPeriodic m ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m x) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)),
            -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
                  1 / 2 * ‖P + gradient u x‖ ^ 2 +
                V x =
              Real.log (m x)) ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)),
            -(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m) x) -
                (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
                  ↑(fderiv ℝ (fun y => m y • (P + gradient u y)) x) =
              0
```

**Proof record:** [[Torus-Quadratic-Hopf-Cole-FP-Reduction.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
