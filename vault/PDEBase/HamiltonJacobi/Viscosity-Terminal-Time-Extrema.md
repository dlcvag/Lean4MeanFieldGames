---
type: "theorem"
title: "Viscosity inequalities at the terminal time"
summary: "A viscosity subsolution (supersolution) of the time-dependent Hamilton-Jacobi equation on (0, T) satisfies its test inequality also at local extrema taken relative to (0, T], including the terminal time T."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.viscositySubsolution_terminal_max", "PDEBase.HamiltonJacobi.viscositySupersolution_terminal_min", "PDEBase.HamiltonJacobi.viscositySolution_terminal_extrema"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityTerminal"
sources: ["tranHamiltonJacobiEquationsTheory2021", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, and let $H_0 : (\mathbb{R}^d)^* \times \mathbb{R}^d \to \mathbb{R}$ be jointly continuous. Let $u$ be continuous on $(0, T] \times \mathbb{R}^d$ and a [[Viscosity-Subsolution]] of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T) \times \mathbb{R}^d$. Let $\varphi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be of class $C^1$, let $(t_0, x_0) \in (0, T] \times \mathbb{R}^d$, and suppose $u - \varphi$ has a local maximum at $(t_0, x_0)$ relative to $(0, T] \times \mathbb{R}^d$. Then
$$\partial_t \varphi(t_0, x_0) + H_0(D_x \varphi(t_0, x_0), x_0) \le 0,$$
also when $t_0 = T$. Dually, for a [[Viscosity-Supersolution]] and a local minimum relative to $(0, T] \times \mathbb{R}^d$ the inequality is $\ge 0$; for a [[Viscosity-Solution]] both hold.

## Why it matters

It lets the comparison argument for the Cauchy problem ([[Viscosity-Comparison-Cauchy]]) use the equation at the terminal time of the slab, where the doubling of variables may put its maximum point.

## Proof idea

If $t_0 < T$ the point has a neighbourhood inside the time set $(0, T)$ and the claim is the definition. If $t_0 = T$, perturb the test function to $\varphi_\varepsilon = \varphi + \varepsilon/(T - t)$, which blows up at $T$ and so pushes the local maxima of $u - \varphi_\varepsilon$ to times strictly below $T$ (a time cutoff makes the perturbation globally $C^1$). Strictness is obtained by adding a quadratic term in $(t - T, x - x_0)$, so the maxima $(t_\varepsilon, x_\varepsilon)$ converge to $(T, x_0)$ as $\varepsilon \to 0$. The subsolution inequality at $(t_\varepsilon, x_\varepsilon)$ contains the extra term $\varepsilon/(T - t_\varepsilon)^2 \ge 0$, which can be dropped, and continuity of $H_0$ and of $D\varphi$ gives the inequality in the limit.

## Fidelity

1. Tran (2021), Lemma 1.22 (label `Extrema at terminal time $t=T$`), `chapter1-HJ.tex`, lines 1049–1056, proof from line 1058. The Lean proof follows Evans (2010), Section 10.2, Lemma ("Extrema at a terminal time"), which is the same barrier $\varepsilon / (T - t)$ argument as the book's.
2. Differences from the book:
   - The book asks for a *strict* maximum of $u - \varphi$ over $\mathbb{R}^n \times (0, T]$; the Lean asks for a non-strict *local* maximum relative to $(0, T] \times \mathbb{R}^d$. This is a stronger statement (the strict global maximum is a local one) and it is the form the comparison principle uses.
   - The book has $\varphi \in C^1(\mathbb{R}^n \times [0, T])$; the Lean has $\varphi \in C^1(\mathbb{R} \times \mathbb{R}^d)$ on the whole space. A function that is $C^1$ up to $t = T$ can be extended $C^1$ across $t = T$ (by reflection), and only $\varphi$ near $(t_0, x_0)$ matters, so for use this is the same; the literal book hypothesis (differentiability up to the boundary only) is not formalized.
   - The book's $u$ is a subsolution of the Cauchy problem (it lives on $\mathbb{R}^n \times [0, T]$ with the initial inequality, with the autonomous $H(x, p)$). The Lean takes the time-dependent definition on the open set $(0, T)$, with $H_0$ written momentum first and jointly continuous, $u$ continuous on $(0, T] \times \mathbb{R}^d$; the initial condition plays no role and is not assumed. Boundedness and uniform continuity are not needed.
   - The Lean adds the supersolution and solution versions, which the book leaves to the reader.
   - The gradient in the inequality is that of the test function $\varphi$ (the library's reading of the test, as in the finding `TRAN-DEF-TEST-GRADIENT`).
3. Vacuity check: the hypotheses are satisfiable (for example $u = 0$, $H_0 = 0$, $\varphi = 0$, where every point is a local maximum and the conclusion reads $0 \le 0$). The fderiv of the $C^1$ function $\varphi$ is its true derivative everywhere; no integral or division occurs in the statement.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.22.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityTerminal`

**Lean:** `PDEBase.HamiltonJacobi.viscositySubsolution_terminal_max`, in `PDEBase.HamiltonJacobi.ViscosityTerminal`

```lean
PDEBase.HamiltonJacobi.viscositySubsolution_terminal_max {d : ℕ} {T : ℝ} (hT : 0 < T)
  {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hH₀ : Continuous (Function.uncurry H₀)) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
  (hsub : PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T) (fun x x_1 p => H₀ p x_1) u)
  {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T)
  (x₀ : EuclideanSpace ℝ (Fin d))
  (hmax : IsLocalMaxOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀)) :
  (fderiv ℝ φ (t₀, x₀)) (1, 0) +
      H₀ (fderiv ℝ φ (t₀, x₀) ∘SL ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x₀ ≤
    0
```

**Proof record:** [[Viscosity-Terminal-Time-Extrema.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
