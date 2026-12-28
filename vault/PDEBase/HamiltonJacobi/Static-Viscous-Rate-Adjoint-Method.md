---
type: "theorem"
title: "Rate $\\sqrt{\\varepsilon}$ of the vanishing viscosity approximation of the static problem by the nonlinear adjoint method"
summary: "For a smooth Hamiltonian that is bounded and uniformly continuous for bounded momenta, has |D_xH| ≤ C(1 + |p|) and is superlinear, a smooth bounded solution of u + H(x, Du) = εΔu and a Lipschitz viscosity solution of u + H(x, Du) = 0 differ by at most C√ε, with C independent of ε in (0, 1)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "rate-of-convergence", "adjoint-method"]
aliases: ["Theorem 1.46 of Tran"]
lean: ["PDEBase.HamiltonJacobi.static_vanishing_viscosity_rate_adjoint"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscousRateAdjointMethod"
task: "TRAN-THM-1-46"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy the following.

1. $H$ is $C^\infty$.
2. For every $R > 0$, $H$ is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$.
3. For some $C_x \ge 0$, $\lvert D_xH(x, p)\rvert \le C_x(1 + \lvert p\rvert)$ for all $x, p$.
4. $H$ is superlinear, uniformly in $x$: for every $M \in \mathbb{R}$ there is $R$ with $M\lvert p\rvert \le H(x, p)$ for all $x$ and all $\lvert p\rvert \ge R$.

Then there is $C \ge 0$ such that for every $\varepsilon \in (0, 1)$, every $C^\infty$ function $w$ that is bounded, has bounded gradient and solves
$$
w(x) + H(x, Dw(x)) = \varepsilon\,\Delta w(x) \qquad \text{in } \mathbb{R}^n,
$$
and every Lipschitz [[Static-Viscosity-Solution|viscosity solution]] $u$ of $u(x) + H(x, Du(x)) = 0$ in $\mathbb{R}^n$,
$$
\lvert w(x) - u(x)\rvert \le C\sqrt{\varepsilon} \qquad \text{for all } x \in \mathbb{R}^n.
$$

## Why it matters

It is the second proof of the rate $O(\sqrt\varepsilon)$ of [[Static-Viscous-Rate]] (Theorem 1.42), now by the nonlinear adjoint method instead of the doubling of variables, and it is the first step toward the better rate for uniformly convex $H$ ([[Static-Viscous-Rate-Convex-Averages]]). The adjoint estimate it rests on is [[Static-Viscous-Adjoint-Hessian-Estimate]].

## Proof idea

Differentiate the viscous equation in $\varepsilon$: the derivative $u^\varepsilon_\varepsilon$ satisfies $\mathcal{L}^\varepsilon[u^\varepsilon_\varepsilon] = \Delta u^\varepsilon$, where $\mathcal{L}^\varepsilon$ is the linearization of $u + H(x, Du) - \varepsilon\Delta u$ at $u^\varepsilon$. Integrate against the fundamental solution $\sigma^\varepsilon$ of the adjoint equation $\sigma - \operatorname{div}(D_pH(x, Du^\varepsilon)\sigma) - \varepsilon\Delta\sigma = \delta_{x_0}$, which is positive with total mass $1$: $u^\varepsilon_\varepsilon(x_0) = \int \Delta u^\varepsilon\,\sigma^\varepsilon\,dx$. By Cauchy–Schwarz and the estimate $\varepsilon\int \lvert D^2u^\varepsilon\rvert^2\sigma^\varepsilon \le C$ of [[Static-Viscous-Adjoint-Hessian-Estimate]], $\lvert u^\varepsilon_\varepsilon(x_0)\rvert \le C/\sqrt\varepsilon$. Since $u^\varepsilon \to u$ as $\varepsilon \to 0$, integrating in $\varepsilon$ gives $\lvert u^\varepsilon(x_0) - u(x_0)\rvert \le C\int_0^\varepsilon \delta^{-1/2}\,d\delta = 2C\sqrt\varepsilon$.

## Fidelity

1. Tran (2021), Theorem 1.46 (`Rate of convergence for static problem new`), `chapter1-HJ.tex`, lines 2372–2380; the assumption `Lec11-coercivity of H` at lines 2257–2265; the problems `Lec11S` and `Lec11Svarepsilon` at lines 2248–2255.
2. Differences from the book:
   - **The solutions are quantified.** The book writes "the unique smooth solution $u^\varepsilon$" and "the unique Lipschitz viscosity solution $u$", and takes their existence from Bernstein's method (line 2267) and Corollary 1.28. Here $w$ is any smooth solution that is bounded with bounded gradient, and $u$ any Lipschitz viscosity solution, and the constant $C$ is chosen before them. Since both are unique, this is the book's statement. The existence is not asserted; if there were no such $w$ for some $\varepsilon$, the statement would say nothing for it. The class of $w$ is the uniqueness class used for [[Static-Viscous-Rate]]; the book does not state a class.
   - **$H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$** is read as bounded and uniformly continuous there.
   - **Superlinearity.** The book's $\lim_{\lvert p\rvert\to\infty} H(x, p)/\lvert p\rvert = \infty$ uniformly in $x$ is written with quantifiers, as above. It is stronger than the coercivity of [[Bernstein-Coercivity]] of Theorem 1.42, and the book does not assume $H \in C^3$ with bounded derivatives here.
   - $D_xH$ is `fderiv` in $x$, and $Dw$, $\Delta w$ are Mathlib's `gradient` and `Laplacian.laplacian`: the true derivatives, as $H$ and $w$ are smooth. The viscosity solution is that of Definition 1.9.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \lvert p\rvert^2$ is smooth, superlinear, has $D_xH = 0$, and is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$; then $w = u = 0$. The conclusion is not trivial: it bounds $w - u$ by a multiple of $\sqrt\varepsilon$ for an unbounded class of $H$, and $\sqrt{\varepsilon}$ is of a positive number.
4. No misprint was found in the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousRateAdjointMethod`

**Lean:** `PDEBase.HamiltonJacobi.static_vanishing_viscosity_rate_adjoint`, in `Challenges.PDEBase.HamiltonJacobi.StaticViscousRateAdjointMethod`

```lean
PDEBase.HamiltonJacobi.static_vanishing_viscosity_rate_adjoint {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {Cx : ℝ}
  (hH_smooth : ContDiff ℝ ↑⊤ fun z => H z.1 z.2)
  (hH_bdd : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' Set.univ ×ˢ Metric.ball 0 R))
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_x : ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ (fun y => H y p) x‖ ≤ Cx * (1 + ‖p‖))
  (hH_super : ∀ (M : ℝ), ∃ R, ∀ (x p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → M * ‖p‖ ≤ H x p) :
  ∃ C,
    0 ≤ C ∧
      ∀ (ε : ℝ),
        0 < ε →
          ε < 1 →
            ∀ (w u : EuclideanSpace ℝ (Fin n) → ℝ),
              ContDiff ℝ (↑⊤) w →
                Bornology.IsBounded (Set.range w) →
                  (∃ G, ∀ (x : EuclideanSpace ℝ (Fin n)), ‖gradient w x‖ ≤ G) →
                    (∀ (x : EuclideanSpace ℝ (Fin n)),
                        w x + H x (gradient w x) = ε * Laplacian.laplacian w x) →
                      (∃ K, LipschitzWith K u) →
                        PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                            (fun x r p => r + H x p) u →
                          ∀ (x : EuclideanSpace ℝ (Fin n)), |w x - u x| ≤ C * √ε
```

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->
