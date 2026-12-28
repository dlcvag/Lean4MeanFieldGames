---
type: "theorem"
title: "Classification of centered ergodic LQG MFG equilibria"
summary: "A centered quadratic-Gaussian pair solves the isotropic ergodic LQG Hamilton–Jacobi equation on ℝᵈ (d ≥ 1) if and only if q + κ > 0, p = √(q + κ), q(c − x₀) = 0, and λ = νdp."
tags: ["mfg", "linear-quadratic", "ergodic-lqg", "uniqueness"]
aliases: []
lean: ["MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff"]
challenge: "Challenges.MFG.LinearQuadratic.StationaryIsotropic"
sources: ["MR2928378", "BP"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ be an integer, let $\nu > 0$, $q, \kappa \in \mathbb{R}$, $x_0, c \in \mathbb{R}^d$, $p > 0$, and $\lambda \in \mathbb{R}$. Set $\mu = (p/(2\pi\nu))^{d/2}$, and define $u, m : \mathbb{R}^d \to \mathbb{R}$ on Euclidean space $\mathbb{R}^d$ by
$$
u(x) = \frac{p}{2}\lVert x - c \rVert^2, \qquad m(x) = \mu \exp\!\left(-\frac{p}{2\nu}\lVert x - c \rVert^2\right).
$$
Then $(u, m, \lambda)$ satisfies the ergodic LQG Hamilton–Jacobi equation
$$
-\nu \Delta u(x) + \frac{1}{2}\lVert \nabla u(x) \rVert^2 + \lambda = \frac{q}{2}\lVert x - x_0 \rVert^2 + \frac{\kappa}{2}\left\lVert x - \int_{\mathbb{R}^d} m(y) y\,dy \right\rVert^2
$$
for all $x \in \mathbb{R}^d$ if and only if
$$
q + \kappa > 0, \qquad p = \sqrt{q + \kappa}, \qquad q(c - x_0) = 0, \qquad \lambda = \nu d p.
$$

## Why it matters

This single equivalence captures all three regimes of the isotropic ergodic LQG mean-field game within the Gaussian-quadratic family: unique centered equilibrium $c = x_0$ when $q \ne 0$ and $q + \kappa > 0$ (as in [[Ergodic-LQG-MFG-Isotropic-Exists]]), a $d$-parameter continuum of shifted equilibria $c \in \mathbb{R}^d$ when $q = 0$ and $\kappa > 0$ (illustrating non-uniqueness for anti-monotone herding in [[Mean-Quadratic-Coupling-Lasry-Lions-Identity]]), and non-existence when $q + \kappa \le 0$.

## Proof idea

Because $p > 0$ and $\nu > 0$, the Gaussian $m$ automatically has unit mass and first moment $\int_{\mathbb{R}^d} m(y) y\,dy = c$. Writing $x = y + c$, the Hamilton–Jacobi equation becomes a quadratic polynomial identity in $y \in \mathbb{R}^d$. Evaluating at $y = 0$ relates $\lambda$ to $\nu dp$ and $(q/2)\lVert c - x_0 \rVert^2$. Comparing the remaining identity at $w$ and $-w$ for $w = q(c - x_0)$ forces $\langle w, w \rangle = 0$, hence $q(c - x_0) = 0$ and $\lambda = \nu dp$. Finally, evaluating at a unit basis vector $e_0$ (using $d \ge 1$) gives $p^2 = q + \kappa$, hence $q + \kappa > 0$ and $p = \sqrt{q + \kappa}$. The converse is a direct algebraic substitution.

## Fidelity

Sources: Bardi (2012) (`MR2928378`), Section 4, Theorem 4.1 (existence of the quadratic-Gaussian solution, with condition $2q+RA^2>0$, $2q+RA^2\ne-\beta$) and Remark 4.2 (the excluded case $\beta=-2q-RA^2$ has a continuum of Gaussian solutions, one for each mean $\mu$, when $2qh=-\beta r$ and none otherwise), printed pp. 11–12 of the HAL version hal-00664442, which was used; Bardi is one-dimensional (the state is in $\mathbb R$). Bardi and Priuli (2014) (`BP`), Section 5, Theorem 3(i) (the system (44) has solutions of the form (46) if and only if condition (E$_\infty$) holds; unique among them if and only if (U$_\infty$) holds), printed p. 21, and Remark 6.4, printed p. 28, which records the continuum of Gaussian solutions when $\hat Q=-\hat B/2$; the arXiv preprint arXiv:1401.1421v2 was used, so its numbering may differ from the published version. Bardi–Priuli work in arbitrary dimension $d$ with matrix coefficients; the Lean theorem specializes to the isotropic scalar-parameter case and characterizes the centered ansatz $(u, m, \lambda)$ directly. Dictionary to the sources' mean-field system, checked by hand: with Bardi–Priuli's (44) and (46)–(49) take $R=I$, $A=0$, diffusion $\nu I$, $H=\Delta=x_0$, $\hat Q=\tfrac{q+\kappa}{2}I$, $\hat B=-\kappa I$, $\hat C=0$, $\hat D=\tfrac{\kappa}{2}I$ (symmetric $\hat B$), so that $\hat V[m](x)=\tfrac q2\lVert x-x_0\rVert^2+\tfrac\kappa2\lVert x-\int m\,y\,dy\rVert^2$; then $\Sigma=(p/\nu)I$, the Riccati equation (48) reads $p^2=q+\kappa$, assumption (45) reads $q+\kappa>0$, equation (49) reads $q\mu=qx_0$ for the mean $\mu$, and the matrix $B_\infty$ of (51) is $\tfrac q2I$, so (U$_\infty$) means $q\ne0$. The same dictionary in dimension one with Bardi's (26)–(31) gives $q_{\rm B}=\tfrac{q+\kappa}2$, $\beta=-\kappa$, $h=r=x_0$, $\gamma=\tfrac\kappa2$, $\eta=0$, $R=1$, $A=0$, with (29) reading $q+\kappa>0$ and $q\ne0$. The full rank condition (E$_\infty$) of Bardi–Priuli was not re-derived here. The stationary Fokker–Planck equation and unit-mass normalization are not needed as hypotheses on the left-hand side because the normalized Gaussian ansatz $m$ with $p > 0$ satisfies them automatically.

Vacuity checks: $d > 0$ is genuinely required, since at $d = 0$ both norms vanish identically and $\lambda = 0$ satisfies the equation for every $p > 0$ and $q, \kappa \in \mathbb{R}$. The hypotheses $\nu > 0$ and $p > 0$ ensure $\mu > 0$, integrability of $m$ and $x \mapsto m(x) x$ (so $\int m(y) y\,dy = c$ is a genuine Bochner integral), and smoothness of $u$ (so $\nabla u$ and $\Delta u$ are classical).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.StationaryIsotropic`

**Lean:** `MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff`, in `MFG.LinearQuadratic.StationaryIsotropic`

```lean
MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
  (q κ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p) (c : EuclideanSpace ℝ (Fin d))
  (lam : ℝ) :
  (have μ := (p / (2 * Real.pi * ν)) ^ (↑d / 2);
    have u := fun x => p / 2 * ‖x - c‖ ^ 2;
    have m := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - c‖ ^ 2);
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u) x) +
            1 / 2 * ‖gradient u x‖ ^ 2 +
          lam =
        q / 2 * ‖x - x₀‖ ^ 2 + κ / 2 * ‖x - ∫ (y : EuclideanSpace ℝ (Fin d)), m y • y‖ ^ 2) ↔
    0 < q + κ ∧ p = √(q + κ) ∧ q • (c - x₀) = 0 ∧ lam = ν * ↑d * p
```

**Proof record:** [[Ergodic-LQG-MFG-Equilibrium-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
