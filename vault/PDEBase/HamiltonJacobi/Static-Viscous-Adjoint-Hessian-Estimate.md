---
type: "theorem"
title: "Hessian estimate against the adjoint solution, uniformly convex case"
summary: "Under the hypotheses of Theorem 1.47, for the solution u^ε of u + H(x, Du) = εΔu and every nonnegative integrable C² solution σ of the adjoint equation σ − div(D_pH(x, Du^ε)σ) − εΔσ = r(· + y), ∫ |D²u^ε|² σ ≤ C(1 + ‖Dr‖_{L¹}) with C independent of ε, r and y."
tags: ["pde", "hamilton-jacobi", "adjoint-method", "a-priori-estimate"]
aliases: ["Lemma 1.48 of Tran"]
lean: ["PDEBase.HamiltonJacobi.tran_lemma_1_48"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-LEM-1-48-ADJOINT-HESSIAN"
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H$ satisfy the hypotheses of [[Static-Viscous-Rate-Convex-Averages]]: $C^\infty$, a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]], $\lvert D_xH(x, p)\rvert \le C_1(1 + \lvert p\rvert)$, uniformly superlinear, and $D^2_{pp}H \ge \theta I$ with $\theta > 0$. Then there is $C \ge 0$ with the following property. Let $r \in C_c^\infty(\mathbb{R}^n)$ with $r \ge 0$ and $\int r = 1$, let $0 < \varepsilon$ with $\varepsilon n \le 1$, let $w$ be a bounded $C^2$ solution of $w + H(x, Dw) - \varepsilon\Delta w = 0$ in $\mathbb{R}^n$ with bounded gradient, let $y \in \mathbb{R}^n$, and let $\sigma$ be a nonnegative integrable $C^2$ function with
$$
\sigma(x) - \operatorname{div}\bigl(D_pH(x, Dw(x))\,\sigma(x)\bigr) - \varepsilon\Delta\sigma(x) = r(x + y) \qquad \text{for all } x \in \mathbb{R}^n .
$$
Then $\lvert D^2 w\rvert^2 \sigma$ is integrable and
$$
\int_{\mathbb{R}^n} \lvert D^2 w(x)\rvert^2 \sigma(x)\,dx \le C\Bigl(1 + \int_{\mathbb{R}^n} \lvert Dr(x)\rvert\,dx\Bigr),
$$
where $\lvert D^2 w\rvert^2 = \sum_{i, j} (\partial_{x_i x_j} w)^2$ and $\operatorname{div} F = \sum_i \partial_{x_i} F_i$.

## Why it matters

It is the key estimate of the nonlinear adjoint method in the uniformly convex case: without convexity one only has $\varepsilon\int\lvert D^2u^\varepsilon\rvert^2\sigma^\varepsilon \le C$ (the book's Lemma 1.44), and convexity removes the factor $\varepsilon$. It gives the rate of [[Static-Viscous-Rate-Convex-Averages]].

## Proof idea

The book's proof: differentiate the equation twice in $x_i$; uniform convexity gives $H_{p_kp_l}u_{x_ix_k}u_{x_ix_l} \ge \theta\lvert Du_{x_i}\rvert^2$, and the mixed term is absorbed, so $\mathcal{L}^\varepsilon[u_{x_ix_i}] + \tfrac\theta2\lvert Du_{x_i}\rvert^2 \le C$, with $\mathcal{L}^\varepsilon$ the linearized operator. Multiply by $\sigma$, integrate by parts using the adjoint equation, which turns $\int \mathcal{L}^\varepsilon[u_{x_ix_i}]\,\sigma$ into $\int u_{x_ix_i}(x)\,r(x + y)\,dx = -\int u_{x_i}(x)\,r_{x_i}(x + y)\,dx$, bounded by $\lVert Du\rVert_\infty\lVert Dr\rVert_{L^1}$; sum over $i$.

## Fidelity

1. Tran (2021), Lemma 1.48, label `lem: new estimate in convex setting`, `chapter1-HJ.tex`, lines 2441–2447, with the adjoint equation `eq: sig-ep convex` at lines 2432–2435; proof lines 2449–2464.
2. Differences from the book:
   - The hypotheses on $H$ and the range $\varepsilon n \le 1$ are those of [[Static-Viscous-Rate-Convex-Averages]], with the same strengthening ([[Bounded-Hamiltonian]] of order 3, by the owner's decision of 30 November 2026) and the same reading of the range of $\varepsilon$.
   - **The adjoint solution.** The book takes "the solution" $\sigma^\varepsilon$ of `eq: sig-ep convex` and records that it is smooth, positive and of mass $1$, without proof. The statement quantifies over every nonnegative integrable $C^2$ classical solution. In that class the solution is unique (pairing the difference of two solutions with solutions of $\mathcal{L}^\varepsilon\varphi = \psi$, cut off at large radii, and using integrability), so the statement is about the book's $\sigma^\varepsilon$; its existence is not asserted, as the book does not prove it.
   - $D_pH(x, Dw(x))$ is the gradient of $p \mapsto H(x, p)$ at $Dw(x)$, and the divergence is the sum of the partial derivatives of the components of $D_pH(x, Dw)\,\sigma$, as Lean's derivative of $z \mapsto \sigma(z)\,\partial_{p_i}H(z, Dw(z))$; this function is $C^1$ when $w$ is $C^2$.
   - **Integrability is part of the conclusion**, so that the inequality is not satisfied by Lean's value $0$ for a non-integrable function.
   - The constant $C$ does not depend on $\varepsilon$, $r$, $y$ or $\sigma$. The book says "independent of $\varepsilon$"; its proof's constant depends only on $H$ and the bounds of $u^\varepsilon$ and $Du^\varepsilon$, and the factor $1 + \lVert Dr\rVert_{L^1}$ carries the dependence on $r$.
   - $\lvert D^2 w\rvert^2$ is the sum of the squares of the second partial derivatives (the Frobenius norm), which bounds the squared operator norm.
3. Vacuity check: for $H(x, p) = \tfrac12\lvert p\rvert^2$ and $w = 0$ the adjoint equation is $\sigma - \varepsilon\Delta\sigma = r(\cdot + y)$, solved by the convolution of $r(\cdot + y)$ with the Bessel kernel of $1 - \varepsilon\Delta$, a nonnegative integrable smooth function; both sides are then finite.
4. Misprints: row 30 of `paper_registry/misprints/Tran2021.md` (the range of $\varepsilon$), read as $\varepsilon n \le 1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.tran_lemma_1_48`, in `PDEBase.HamiltonJacobi.StaticViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.tran_lemma_1_48 {n : ℕ}
  {H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ} (hn : 0 < n)
  (hH_smooth : ContDiff ℝ (↑⊤) (PDEBase.Parabolic.hamF H))
  (hH : PDEBase.Parabolic.IsBoundedHamiltonian 3 H)
  (hH_dx : ∃ C₁, ∀ (x p : PDEBase.Parabolic.Eucl n), ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : PDEBase.Parabolic.Eucl n), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) {θ : ℝ}
  (hθ : 0 < θ)
  (hH_conv :
    ∀ (x p ξ : PDEBase.Parabolic.Eucl n), θ * ‖ξ‖ ^ 2 ≤ ((fderiv ℝ (fderiv ℝ (H x)) p) ξ) ξ) :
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
                      ∀ (w : PDEBase.Parabolic.Eucl n → ℝ),
                        ContDiff ℝ 2 w →
                          (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ C) →
                            (∃ G, ∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient w x‖ ≤ G) →
                              (∀ (x : PDEBase.Parabolic.Eucl n),
                                  w x + H x (gradient w x) -
                                      ε *
                                        ∑ i,
                                          ((fderiv ℝ (fderiv ℝ w) x) (EuclideanSpace.single i 1))
                                            (EuclideanSpace.single i 1) =
                                    0) →
                                ∀ (y : PDEBase.Parabolic.Eucl n) (σ : PDEBase.Parabolic.Eucl n → ℝ),
                                  ContDiff ℝ 2 σ →
                                    (∀ (x : PDEBase.Parabolic.Eucl n), 0 ≤ σ x) →
                                      MeasureTheory.Integrable σ MeasureTheory.volume →
                                        (∀ (x : PDEBase.Parabolic.Eucl n),
                                            σ x -
                                                  ∑ i,
                                                    (fderiv ℝ
                                                        (fun z =>
                                                          σ z *
                                                            (gradient (H z) (gradient w z)).ofLp i)
                                                        x)
                                                      (EuclideanSpace.single i 1) -
                                                ε *
                                                  ∑ i,
                                                    ((fderiv ℝ (fderiv ℝ σ) x)
                                                        (EuclideanSpace.single i 1))
                                                      (EuclideanSpace.single i 1) =
                                              r (x + y)) →
                                          MeasureTheory.Integrable
                                              (fun x =>
                                                (∑ i,
                                                    ∑ j,
                                                      ((fderiv ℝ (fderiv ℝ w) x)
                                                            (EuclideanSpace.single i 1))
                                                          (EuclideanSpace.single j 1) ^
                                                        2) *
                                                  σ x)
                                              MeasureTheory.volume ∧
                                            ∫ (x : PDEBase.Parabolic.Eucl n),
                                                (∑ i,
                                                    ∑ j,
                                                      ((fderiv ℝ (fderiv ℝ w) x)
                                                            (EuclideanSpace.single i 1))
                                                          (EuclideanSpace.single j 1) ^
                                                        2) *
                                                  σ x ≤
                                              C *
                                                (1 +
                                                  ∫ (x : PDEBase.Parabolic.Eucl n), ‖fderiv ℝ r x‖)
```

**Proof record:** [[Static-Viscous-Adjoint-Hessian-Estimate.proof]]

## Lean dependencies

- [[Bounded-Hamiltonian]]
<!-- generated:end -->
