---
type: "theorem"
title: "Classical solutions are viscosity solutions"
summary: "For an open time set I, a function differentiable on I × ℝ^d that satisfies ∂_t u + H(t, x, D_x u) ≤ 0 (resp. ≥ 0, = 0) pointwise is a viscosity subsolution (resp. supersolution, viscosity solution)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical", "PDEBase.HamiltonJacobi.isViscositySupersolution_of_classical", "PDEBase.HamiltonJacobi.isViscositySolution_of_classical"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityClassical"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be open, let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$, and suppose $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ is jointly differentiable at every $(t, x) \in I \times \mathbb{R}^d$.
1. If $\partial_t u(t, x) + H(t, x, D_x u(t, x)) \le 0$ for all $(t, x) \in I \times \mathbb{R}^d$, then $u$ is a [[Viscosity-Subsolution|viscosity subsolution]] on $I \times \mathbb{R}^d$.
2. If $\partial_t u(t, x) + H(t, x, D_x u(t, x)) \ge 0$ for all $(t, x) \in I \times \mathbb{R}^d$, then $u$ is a [[Viscosity-Supersolution|viscosity supersolution]] on $I \times \mathbb{R}^d$.
3. If $\partial_t u(t, x) + H(t, x, D_x u(t, x)) = 0$ for all $(t, x) \in I \times \mathbb{R}^d$, then $u$ is a [[Viscosity-Solution|viscosity solution]] on $I \times \mathbb{R}^d$.

## Why it matters

This is the first half of consistency for viscosity solutions, showing that the viscosity notion genuinely generalizes classical solutions without excluding any smooth solution of the Hamilton–Jacobi equation. Its converse at points of differentiability is [[Viscosity-Solution-Consistency]].

## Proof idea

If $u - \varphi$ has a local extremum relative to $I \times \mathbb{R}^d$ at $(t_0, x_0) \in I \times \mathbb{R}^d$ for $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$, it is an ambient local extremum, since $I \times \mathbb{R}^d$ is open. Both $u$ and $\varphi$ are differentiable at $(t_0, x_0)$, so Fermat's theorem gives $D(u - \varphi)(t_0, x_0) = 0$, hence $D\varphi(t_0, x_0) = Du(t_0, x_0)$. In particular, $D\varphi(t_0, x_0)(1, 0) = \partial_t u(t_0, x_0)$ and $D_x \varphi(t_0, x_0) = D_x u(t_0, x_0)$, so substituting into the pointwise PDE inequality for $u$ immediately gives the required inequality for $\varphi$.

## Fidelity

This formalizes Evans (2010), §10.1.2 (Consistency, classical implies viscosity), printed pp. 583–584. Evans discusses $u \in C^1$ and autonomous $H(Du, x)$; Lean needs only pointwise differentiability `DifferentiableAt ℝ u (t, x)` on $I \times \mathbb{R}^d$ (no continuity of $Du$ or $H$) and covers time-dependent Hamiltonians $H(t, x, p)$ on any open time set $I \subseteq \mathbb{R}$. Openness of $I$ was added on 3 December 2026, when the viscosity definitions changed to test with extrema relative to $I \times \mathbb{R}^d$ (`docs/SPEC_CHANGES.md`): for a time set that isn't open the statement is false. With $I = \{0\}$, $d = 1$, $H \equiv 0$ and $u \equiv 0$, the hypotheses hold, but $\varphi(t, x) = t$ makes $u - \varphi$ constant on $\{0\} \times \mathbb{R}$, so it has a relative maximum at $(0, 0)$, while $\partial_t \varphi + H = 1 > 0$.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $H \equiv 0$, $u \equiv 0$). Joint differentiability `DifferentiableAt ℝ u (t, x)` guarantees that both `deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` are genuine classical partial derivatives everywhere on $I \times \mathbb{R}^d$. No integrals or divisions appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityClassical`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

```lean
PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
  {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hdu : ∀ t ∈ I, ∀ (x : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u (t, x))
  (hpde :
    ∀ t ∈ I,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) ≤ 0) :
  PDEBase.HamiltonJacobi.IsViscositySubsolution I H u
```

**Proof record:** [[Classical-Solution-Is-Viscosity-Solution.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
