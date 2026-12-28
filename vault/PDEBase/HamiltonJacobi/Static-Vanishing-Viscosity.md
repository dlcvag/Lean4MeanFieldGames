---
type: "theorem"
title: "Lipschitz viscosity solution of the static problem by vanishing viscosity"
summary: "For H of class C³ with bounded derivatives on bounded sets of momenta and coercive in Bernstein's sense, the static viscous equations u + H(x, Du) = εΔu (εn ≤ 1) have unique bounded classical solutions with gradients bounded by one R, and they converge uniformly, as ε → 0, to a bounded R-Lipschitz viscosity solution of u + H(x, Du) = 0, the only bounded continuous one."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: ["Corollary 1.28 of Tran"]
lean: ["PDEBase.HamiltonJacobi.tran_corollary_1_28", "PDEBase.HamiltonJacobi.tran_corollary_1_28_plain"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ be a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]] that is [[Bernstein-Coercivity|coercive in Bernstein's sense]]. Write $M = \sup_{y} \lvert H(y, 0)\rvert$, which is finite. Then there are $R \ge 0$ and $u : \mathbb{R}^n \to \mathbb{R}$ such that:

1. $\lvert u(x)\rvert \le M$ and $\lvert u(x) - u(y)\rvert \le R\,\lvert x - y\rvert$ for all $x, y$;
2. $u$ is a [[Static-Viscosity-Solution|viscosity solution]] of $u + H(x, Du) = 0$ in $\mathbb{R}^n$;
3. every continuous bounded viscosity solution $w$ of $w + H(x, Dw) = 0$ in $\mathbb{R}^n$ equals $u$;
4. for every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$ there is a $C^2$ function $w$ with $\lvert w\rvert \le M$, $\lvert Dw\rvert \le R$ and
$$
w(x) + H\bigl(x, Dw(x)\bigr) - \varepsilon\,\Delta w(x) = 0 \qquad \text{for all } x \in \mathbb{R}^n,
$$
   and every $C^2$ solution $v$ of this equation that is bounded with bounded gradient equals $w$;
5. for every family $(v_\varepsilon)$ such that, for each $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$, $v_\varepsilon$ is a $C^2$ solution of the equation of item 4, bounded with bounded gradient: for every $\delta > 0$ there is $\varepsilon_0 > 0$ with $\lvert v_\varepsilon(x) - u(x)\rvert < \delta$ for all $x$ and all $\varepsilon \le \varepsilon_0$ with $0 < \varepsilon$ and $\varepsilon n \le 1$.

Here $Dw$ is the gradient vector and $\Delta w = \sum_i \partial_{x_i x_i} w$. The second declaration states the same with the definitions of [[Bounded-Hamiltonian]] and [[Bernstein-Coercivity]] written out: $\hat H(x, p) = H(x, p)$ is $C^3$ on $\mathbb{R}^n \times \mathbb{R}^n$, for every $R'$ there is $C$ with $\lVert D^j \hat H(x, p)\rVert \le C$ for $\lvert p\rvert \le R'$ and $j \le 3$, and for every $N$ there is $R' \ge 0$ with $N \le \tfrac12 H(x, p)^2 + D\hat H(x, p)(p, 0)$ for $\lvert p\rvert \ge R'$.

## Why it matters

It is the existence theory for the static problem $u + H(x, Du) = 0$ under the book's coercivity, complementing the comparison principle ([[Static-Viscosity-Comparison-Lipschitz]]). The rate of the convergence in item 5 is Theorem 1.42 ([[Static-Viscous-Rate]]).

## Proof idea

The static viscous equation is not solved by a contraction: its solution is the limit as $t \to \infty$ of the evolution $u_t + u + H(x, Du) = \varepsilon\Delta u$ (the parabolic theory of [[Viscous-HJ-Bernstein-Gradient-Bound]] with $\lambda = 1$). Comparison with constants gives $\lvert w\rvert \le M$, and the static Bernstein bound (the book's exercise `Berstein_method_static`) gives $\lvert Dw\rvert \le R$ with $R$ independent of $\varepsilon$, using $\varepsilon n \le 1$. Uniqueness among bounded $C^2$ solutions with bounded gradient is the comparison principle on the whole space. Arzelà–Ascoli along $\varepsilon_k = 1/(n(k + 2))$ gives a bounded $R$-Lipschitz limit, which is a viscosity solution by stability; comparison for a Lipschitz solution (Remark 1.21, item 3) makes it the only bounded continuous one, and uniqueness of the limit gives convergence of the whole family, uniform on $\mathbb{R}^n$ by the quantitative rate of Theorem 1.42.

## Fidelity

1. Tran (2021), Corollary 1.28 (`Lipschitz of u_varepsilon and u in Bernstein method`), `chapter1-HJ.tex`, lines 1442–1445, from the exercise `Berstein_method_static` (lines 1421–1437) and the paragraph before Theorem 1.42 (lines 2085–2098), which gives uniqueness and convergence of the whole family; the static problem is `Lec5-S` (line 812–814) and its viscous version `1.5 pt1` (line 1431) or `Lec10Svarepsilon` (line 2072).
2. Differences from the book:
   - **$H \in C^3$, stronger than the book's `con:H-static`** ($H \in C^2$, $H, D_pH \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$); see [[Bounded-Hamiltonian]]. This is the owner's decision of 30 November 2026, alternative 3 of section 14 of `docs/TRAN2021_PLAN.md`, the same as for Theorem 1.25. The coercivity is the book's.
   - **$\varepsilon n \le 1$** where the book's exercise and paragraph say $\varepsilon \in (0, 1)$: the static Bernstein computation needs $\varepsilon/n \ge \varepsilon^2$, row 30 of `paper_registry/misprints/Tran2021.md`, the static counterpart of the owner's ruling for Theorem 1.25 (section 16 of `docs/TRAN2021_PLAN.md`). The family of item 5 is indexed by $\varepsilon$ in that range only. For $n = 1$ the ranges agree up to the endpoint.
   - **More than the book's statement.** The corollary states only that a Lipschitz viscosity solution exists. Items 3 to 5 are the paragraph at lines 2085–2098: the existence and uniqueness of $u^\varepsilon$, the $\varepsilon$-independent bounds, and the convergence of the whole family. The book's convergence is locally uniform; here it is uniform on $\mathbb{R}^n$. The existence of $u^\varepsilon$ is proved (owner's decision of 29 November 2026, section 14), and $u^\varepsilon$ is $C^2$, not "smooth"; its uniqueness is among $C^2$ solutions bounded with bounded gradient.
   - The book's uniqueness class for $u$ is the Lipschitz viscosity solutions; here it is the larger class of bounded continuous ones.
   - The bound $\lvert u\rvert \le \sup_y \lvert H(y, 0)\rvert$ is the book's $\lVert u^\varepsilon\rVert_\infty \le C$ made explicit.
   - $n \ge 1$ is assumed.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \lvert p\rvert^2$, where $u = 0$. The supremum $\sup_y \lvert H(y, 0)\rvert$ is of a function bounded by the hypothesis on $H$ with $R = 0$, so it is not the junk value of an unbounded supremum. The derivatives in the equations are those of $C^2$ functions, and $\Phi$ involves the derivative of the $C^3$ function $\hat H$.
4. Misprints: row 30 of `paper_registry/misprints/Tran2021.md` (the range of $\varepsilon$ in the exercise), read as $\varepsilon n \le 1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal`

**Lean:** `PDEBase.HamiltonJacobi.tran_corollary_1_28`, in `PDEBase.HamiltonJacobi.StaticViscousFinal`

```lean
PDEBase.HamiltonJacobi.tran_corollary_1_28 {n : ℕ}
  {H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ} (hn : 0 < n)
  (hH : PDEBase.Parabolic.IsBoundedHamiltonian 3 H) (hΦ : PDEBase.Parabolic.IsCoercivePhi H) :
  ∃ R u,
    0 ≤ R ∧
      (∀ (x : PDEBase.Parabolic.Eucl n), |u x| ≤ ⨆ y, |H y 0|) ∧
        (∀ (x y : PDEBase.Parabolic.Eucl n), |u x - u y| ≤ R * ‖x - y‖) ∧
          PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u ∧
            (∀ (w : PDEBase.Parabolic.Eucl n → ℝ),
                Continuous w →
                  (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ C) →
                    PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
                        (fun x r p => r + H x p) w →
                      w = u) ∧
              (∀ (ε : ℝ),
                  0 < ε →
                    ε * ↑n ≤ 1 →
                      ∃ w,
                        ContDiff ℝ 2 w ∧
                          (∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ ⨆ y, |H y 0|) ∧
                            (∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient w x‖ ≤ R) ∧
                              (∀ (x : PDEBase.Parabolic.Eucl n),
                                  w x + H x (gradient w x) -
                                      ε *
                                        ∑ i,
                                          ((fderiv ℝ (fderiv ℝ w) x) (EuclideanSpace.single i 1))
                                            (EuclideanSpace.single i 1) =
                                    0) ∧
                                ∀ (v : PDEBase.Parabolic.Eucl n → ℝ),
                                  ContDiff ℝ 2 v →
                                    (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |v x| ≤ C) →
                                      (∃ G, ∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient v x‖ ≤ G) →
                                        (∀ (x : PDEBase.Parabolic.Eucl n),
                                            v x + H x (gradient v x) -
                                                ε *
                                                  ∑ i,
                                                    ((fderiv ℝ (fderiv ℝ v) x)
                                                        (EuclideanSpace.single i 1))
                                                      (EuclideanSpace.single i 1) =
                                              0) →
                                          ∀ (x : PDEBase.Parabolic.Eucl n), v x = w x) ∧
                ∀ (v : ℝ → PDEBase.Parabolic.Eucl n → ℝ),
                  (∀ (ε : ℝ),
                      0 < ε →
                        ε * ↑n ≤ 1 →
                          ContDiff ℝ 2 (v ε) ∧
                            (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |v ε x| ≤ C) ∧
                              (∃ G, ∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient (v ε) x‖ ≤ G) ∧
                                ∀ (x : PDEBase.Parabolic.Eucl n),
                                  v ε x + H x (gradient (v ε) x) -
                                      ε *
                                        ∑ i,
                                          ((fderiv ℝ (fderiv ℝ (v ε)) x)
                                              (EuclideanSpace.single i 1))
                                            (EuclideanSpace.single i 1) =
                                    0) →
                    ∀ (δ : ℝ),
                      0 < δ →
                        ∃ ε₀,
                          0 < ε₀ ∧
                            ∀ (ε : ℝ),
                              0 < ε →
                                ε ≤ ε₀ →
                                  ε * ↑n ≤ 1 → ∀ (x : PDEBase.Parabolic.Eucl n), |v ε x - u x| < δ
```

**Proof record:** [[Static-Vanishing-Viscosity.proof]]

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Bounded-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
