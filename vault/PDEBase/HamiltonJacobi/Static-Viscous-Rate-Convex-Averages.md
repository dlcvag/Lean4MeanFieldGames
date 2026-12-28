---
type: "theorem"
title: "Rate $\\varepsilon$ for averages of the vanishing viscosity approximation, uniformly convex case"
summary: "For H smooth, with bounded derivatives on slabs, |D_xH| ≤ C(1 + |p|), uniformly superlinear and uniformly convex in p, the solutions u^ε of u + H(x, Du) = εΔu and the viscosity solution u of u + H(x, Du) = 0 satisfy |∫ (u^ε − u)(x) r(x + y) dx| ≤ C(1 + ‖Dr‖_{L¹})^{1/2} ε for every kernel r ∈ C_c^∞ with r ≥ 0 and ∫ r = 1."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "rate-of-convergence", "adjoint-method"]
aliases: ["Theorem 1.47 of Tran"]
lean: ["PDEBase.HamiltonJacobi.tran_theorem_1_47"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-1-47-CONVEX-RATE"
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

- $H$ is $C^\infty$ on $\mathbb{R}^n \times \mathbb{R}^n$ and is a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]];
- there is $C_1$ with $\lvert D_xH(x, p)\rvert \le C_1(1 + \lvert p\rvert)$ for all $x, p$;
- (uniformly superlinear) for every $K$ there is $R$ with $K\lvert p\rvert \le H(x, p)$ whenever $\lvert p\rvert \ge R$, for all $x$;
- (uniformly convex) there is $\theta > 0$ with $D^2_{pp}H(x, p)(\xi, \xi) \ge \theta\lvert\xi\rvert^2$ for all $x, p, \xi$.

Then:

1. there is a bounded continuous [[Static-Viscosity-Solution|viscosity solution]] of $u + H(x, Du) = 0$ in $\mathbb{R}^n$;
2. for every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$ there is a bounded $C^2$ function $w$ with bounded gradient and $w + H(x, Dw) - \varepsilon\Delta w = 0$ in $\mathbb{R}^n$;
3. there is $C \ge 0$ such that for every $r \in C_c^\infty(\mathbb{R}^n)$ with $r \ge 0$ and $\int r = 1$, every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$, every bounded $C^2$ solution $w$ of $w + H(x, Dw) - \varepsilon\Delta w = 0$ with bounded gradient, every bounded continuous viscosity solution $u$ of $u + H(x, Du) = 0$, and every $y \in \mathbb{R}^n$,
$$
\Bigl\lvert \int_{\mathbb{R}^n} \bigl(w(x) - u(x)\bigr)\, r(x + y)\,dx \Bigr\rvert \le C \Bigl(1 + \int_{\mathbb{R}^n} \lvert Dr(x)\rvert\,dx\Bigr)^{1/2} \varepsilon .
$$

Here $Dw$ is the gradient, $\Delta w = \sum_i \partial_{x_i x_i} w$, and $D^2_{pp}H(x, p)$ is the second derivative of $p \mapsto H(x, p)$.

## Why it matters

In the uniformly convex case the vanishing viscosity approximation converges at the rate $O(\varepsilon)$ in the sense of local averages, better than the pointwise rate $O(\sqrt\varepsilon)$ of [[Static-Viscous-Rate]], which holds without convexity. It is an application of the nonlinear adjoint method, through the estimate [[Static-Viscous-Adjoint-Hessian-Estimate]].

## Proof idea

The book's proof: $\varepsilon \mapsto u^\varepsilon$ is smooth, and differentiating the equation in $\varepsilon$ gives $\mathcal{L}^\varepsilon[\partial_\varepsilon u^\varepsilon] = \Delta u^\varepsilon$, with $\mathcal{L}^\varepsilon[\varphi] = \varphi + D_pH(x, Du^\varepsilon)\cdot D\varphi - \varepsilon\Delta\varphi$ the linearized operator. Multiplying by the solution $\sigma^\varepsilon$ of the adjoint equation with right side $r(\cdot + y)$ and integrating by parts gives $\int \partial_\varepsilon u^\varepsilon(x)\,r(x + y)\,dx = \int \Delta u^\varepsilon\,\sigma^\varepsilon$, which by Cauchy–Schwarz, $\int\sigma^\varepsilon = 1$ and Lemma 1.48 is at most $C(1 + \lVert Dr\rVert_{L^1})^{1/2}$. Integrating in $\varepsilon$ from $0$ gives the claim, since $u^\delta \to u$ as $\delta \to 0$.

## Fidelity

1. Tran (2021), Theorem 1.47, label `Rate of convergence for static problem convex`, `chapter1-HJ.tex`, lines 2419–2428, under `Lec11-coercivity of H` (lines 2256–2262) and `Lec11-convexity of H` (lines 2409–2415); the problems `Lec11S` and `Lec11Svarepsilon`, lines 2247–2254; proof lines 2468–2493.
2. Differences from the book:
   - **[[Bounded-Hamiltonian|Bounded derivatives of order up to 3 on $\mathbb{R}^n \times B(0, R)$]]** in place of the book's "$H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$" and "$D^2_{xx}H, D^2_{xp}H, D^2_{pp}H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$": stronger than the book, the same strengthening as in [[Static-Viscous-Rate]] (Theorem 1.42), by the owner's decision of 30 November 2026 (section 14 of `docs/TRAN2021_PLAN.md`). It implies both of the book's conditions. The book's $C^\infty$, $\lvert D_xH\rvert \le C(1 + \lvert p\rvert)$, uniform superlinearity and uniform convexity are kept as printed.
   - **$\varepsilon n \le 1$** in place of $\varepsilon \in (0, 1)$, as in Theorem 1.42: the viscous solutions and their $\varepsilon$-independent gradient bound are constructed in that range (row 30 of `paper_registry/misprints/Tran2021.md`).
   - **The constant $C$ does not depend on $r$ or $y$.** The book fixes $r$ before $C$; read literally, the factor $(1 + \lVert Dr\rVert_{L^1})^{1/2}$ would then mean nothing. The proof's constant comes from Lemma 1.48, whose constant depends only on $H$ and the bounds on $u^\varepsilon$, so the statement takes $C$ before $r$, which is stronger than the literal reading.
   - The book's $u^\varepsilon$ is "the unique smooth solution" and $u$ "the unique Lipschitz viscosity solution"; here $w$ is any bounded $C^2$ solution with bounded gradient and $u$ any bounded continuous viscosity solution, as in Theorem 1.42, and items 1 and 2 assert that they exist, so that item 3 is not vacuous.
   - $\lVert Dr\rVert_{L^1}$ is $\int \lvert Dr\rvert$ with the Euclidean norm of the gradient (the operator norm of the derivative, the same number).
3. Vacuity check: the hypotheses hold for $H(x, p) = \tfrac12\lvert p\rvert^2$ with $\theta = 1$, where $u = w = 0$. The integrals are of continuous functions with compact support ($r$ and $Dr$, and $(w - u)\,r(\cdot + y)$ with $w - u$ continuous), so they are genuine.
4. Misprints: row 30 of `paper_registry/misprints/Tran2021.md` (the range of $\varepsilon$), read as $\varepsilon n \le 1$.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.tran_theorem_1_47`, in `Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.tran_theorem_1_47 {n : ℕ}
  {H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ} (hn : 0 < n)
  (hH_smooth : ContDiff ℝ (↑⊤) (PDEBase.Parabolic.hamF H))
  (hH : PDEBase.Parabolic.IsBoundedHamiltonian 3 H)
  (hH_dx : ∃ C₁, ∀ (x p : PDEBase.Parabolic.Eucl n), ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : PDEBase.Parabolic.Eucl n), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) {θ : ℝ}
  (hθ : 0 < θ)
  (hH_conv :
    ∀ (x p ξ : PDEBase.Parabolic.Eucl n), θ * ‖ξ‖ ^ 2 ≤ ((fderiv ℝ (fderiv ℝ (H x)) p) ξ) ξ) :
  (∃ u,
      Continuous u ∧
        (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |u x| ≤ C) ∧
          PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
    (∀ (ε : ℝ),
        0 < ε →
          ε * ↑n ≤ 1 →
            ∃ w,
              ContDiff ℝ 2 w ∧
                (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ C) ∧
                  (∃ G, ∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient w x‖ ≤ G) ∧
                    ∀ (x : PDEBase.Parabolic.Eucl n),
                      w x + H x (gradient w x) -
                          ε *
                            ∑ i,
                              ((fderiv ℝ (fderiv ℝ w) x) (EuclideanSpace.single i 1))
                                (EuclideanSpace.single i 1) =
                        0) ∧
      ∃ C,
        0 ≤ C ∧
          ∀ (r : PDEBase.Parabolic.Eucl n → ℝ),
            ContDiff ℝ (↑⊤) r →
              HasCompactSupport r →
                (∀ (x : PDEBase.Parabolic.Eucl n), 0 ≤ r x) →
                  ∫ (x : PDEBase.Parabolic.Eucl n), r x = 1 →
                    ∀ (ε : ℝ),
                      0 < ε →
                        ε * ↑n ≤ 1 →
                          ∀ (w u : PDEBase.Parabolic.Eucl n → ℝ),
                            ContDiff ℝ 2 w →
                              (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ C) →
                                (∃ G, ∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient w x‖ ≤ G) →
                                  (∀ (x : PDEBase.Parabolic.Eucl n),
                                      w x + H x (gradient w x) -
                                          ε *
                                            ∑ i,
                                              ((fderiv ℝ (fderiv ℝ w) x)
                                                  (EuclideanSpace.single i 1))
                                                (EuclideanSpace.single i 1) =
                                        0) →
                                    Continuous u →
                                      (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |u x| ≤ C) →
                                        PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                                            (fun x r p => r + H x p) u →
                                          ∀ (y : PDEBase.Parabolic.Eucl n),
                                            |∫ (x : PDEBase.Parabolic.Eucl n),
                                                  (w x - u x) * r (x + y)| ≤
                                              C *
                                                  √(1 +
                                                      ∫ (x : PDEBase.Parabolic.Eucl n),
                                                        ‖fderiv ℝ r x‖) *
                                                ε
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
