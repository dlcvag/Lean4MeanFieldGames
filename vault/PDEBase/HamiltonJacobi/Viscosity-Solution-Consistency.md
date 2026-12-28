---
type: "theorem"
title: "Consistency of viscosity solutions"
summary: "At any interior point where a continuous viscosity subsolution, supersolution, or solution is differentiable, it satisfies the Hamilton–Jacobi inequality or equation classically."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt", "PDEBase.HamiltonJacobi.viscositySupersolution_pde_ge_zero_of_differentiableAt", "PDEBase.HamiltonJacobi.viscositySolution_pde_eq_zero_of_differentiableAt", "PDEBase.HamiltonJacobi.pde_eq_zero_of_contDiffOn_infty_viscosity"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityBasics"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $I \subseteq \mathbb{R}$ be open, let $H : \mathbb{R} \to \mathbb{R}^d \to (\mathbb{R}^d)^* \to \mathbb{R}$, and let $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on $I \times \mathbb{R}^d$. Suppose $(t_0, x_0) \in I \times \mathbb{R}^d$ and $u$ is jointly differentiable at $(t_0, x_0)$.
1. If $u$ is a [[Viscosity-Subsolution|viscosity subsolution]] on $I \times \mathbb{R}^d$, then $\partial_t u(t_0, x_0) + H(t_0, x_0, D_x u(t_0, x_0)) \le 0$.
2. If $u$ is a [[Viscosity-Supersolution|viscosity supersolution]] on $I \times \mathbb{R}^d$, then $\partial_t u(t_0, x_0) + H(t_0, x_0, D_x u(t_0, x_0)) \ge 0$.
3. If $u$ is a [[Viscosity-Solution|viscosity solution]] on $I \times \mathbb{R}^d$, then
   $$
   \partial_t u(t_0, x_0) + H\bigl(t_0, x_0, D_x u(t_0, x_0)\bigr) = 0.
   $$
4. Moreover, if $H$ is continuous on $I \times \mathbb{R}^d \times (\mathbb{R}^d)^*$ and $u$ satisfies the local-maximum inequality $\le 0$ and local-minimum inequality $\ge 0$ against all smooth test functions $\varphi \in C^\infty(I \times \mathbb{R}^d)$, then $\partial_t u(t_0, x_0) + H(t_0, x_0, D_x u(t_0, x_0)) = 0$.

## Why it matters

Together with [[Classical-Solution-Is-Viscosity-Solution]], this establishes full consistency of the viscosity framework: a viscosity solution satisfies the Hamilton–Jacobi PDE classically at every point of differentiability, and in particular every $C^1$ viscosity solution is a classical solution.

## Proof idea

For part 1, modify $u$ outside a small open ball in $I \times \mathbb{R}^d$ around $(t_0, x_0)$ using a cutoff so that it becomes globally continuous while remaining equal to $u$ near $(t_0, x_0)$. Identify $\mathbb{R} \times \mathbb{R}^d$ with $\mathbb{R}^{d+1}$ and apply [[Touching-By-C1-Function]] to obtain $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$ touching $u$ from above at $(t_0, x_0)$. Then $u - \varphi$ has a local maximum at $(t_0, x_0)$, so Fermat's theorem gives $D\varphi(t_0, x_0) = Du(t_0, x_0)$ and the viscosity subsolution inequality yields $\partial_t u(t_0, x_0) + H(t_0, x_0, D_x u(t_0, x_0)) \le 0$. Part 2 is proved identically using touching from below, part 3 combines parts 1 and 2, and part 4 combines part 3 with [[Viscosity-Smooth-Test-Equivalence]].

## Fidelity

This formalizes Evans (2010), §10.1.2, Theorem 1 (*Consistency of viscosity solutions*), printed pp. 585–586. Differences from Evans:
- Evans states Theorem 1 for a bounded, uniformly continuous viscosity solution on $\mathbb{R}^n \times (0, \infty)$ with autonomous $H(Du, x)$; Lean requires only continuity of $u$ on $I \times \mathbb{R}^d$ for an arbitrary open $I \subseteq \mathbb{R}$ and allows time-dependent $H(t, x, p)$.
- Parts 1–3 require no continuity of $H$ because the definition of [[Viscosity-Subsolution]] and [[Viscosity-Supersolution]] already uses $C^1$ test functions; part 4 (`pde_eq_zero_of_contDiffOn_infty_viscosity`) adds continuity of $H$ and matches Evans's $C^\infty$ test-function formulation directly.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $H \equiv 0$, $u \equiv 0$). Joint differentiability `DifferentiableAt ℝ u (t₀, x₀)` ensures `deriv (fun s => u (s, x₀)) t₀` and `fderiv ℝ (fun y => u (t₀, y)) x₀` are genuine classical partial derivatives, and in part 4 openness of $I$ ensures `fderiv ℝ φ (t₀, x₀)` is classical for `ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ)`. No integrals or divisions appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityBasics`

**Lean:** `PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

```lean
PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt {d : ℕ} {I : Set ℝ}
  (hI : IsOpen I) {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
  (hu_sub : PDEBase.HamiltonJacobi.IsViscositySubsolution I H u) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
  {x₀ : EuclideanSpace ℝ (Fin d)} (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
  deriv (fun s => u (s, x₀)) t₀ + H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) ≤ 0
```

**Proof record:** [[Viscosity-Solution-Consistency.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
