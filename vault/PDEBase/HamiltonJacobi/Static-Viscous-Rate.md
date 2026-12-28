---
type: "theorem"
title: "Rate $\\sqrt{\\varepsilon}$ of the vanishing viscosity approximation of the static problem"
summary: "For H of class C³ with bounded derivatives on bounded sets of momenta and coercive in Bernstein's sense, the bounded classical solution of u + H(x, Du) = εΔu and the bounded continuous viscosity solution of u + H(x, Du) = 0 differ by at most (n + L(R + 1))√ε, for εn ≤ 1, with R the ε-independent gradient bound and L a Lipschitz constant of H on ℝⁿ × B(0, R + 1)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "rate-of-convergence"]
aliases: ["Theorem 1.42 of Tran"]
lean: ["PDEBase.HamiltonJacobi.tran_theorem_1_42", "PDEBase.HamiltonJacobi.tran_theorem_1_42_plain"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ be a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]] that is [[Bernstein-Coercivity|coercive in Bernstein's sense]]. Then there is $R \ge 0$ such that:

1. there is a continuous bounded [[Static-Viscosity-Solution|viscosity solution]] $u$ of $u + H(x, Du) = 0$ in $\mathbb{R}^n$;
2. for every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$ there is a bounded $C^2$ function $w$ with $\lvert Dw\rvert \le R$ and $w + H(x, Dw) - \varepsilon\Delta w = 0$ in $\mathbb{R}^n$;
3. there is $L \ge 0$ with $\lvert H(x, p) - H(y, p)\rvert \le L\lvert x - y\rvert$ and $\lvert H(x, p) - H(x, q)\rvert \le L\lvert p - q\rvert$ for all $x, y$ and all $\lvert p\rvert, \lvert q\rvert \le R + 1$;
4. for every such $L \ge 0$, every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n \le 1$, every bounded $C^2$ solution $w$ of $w + H(x, Dw) - \varepsilon\Delta w = 0$ with bounded gradient, and every continuous bounded viscosity solution $u$ of $u + H(x, Du) = 0$ in $\mathbb{R}^n$,
$$
\lvert w(x) - u(x)\rvert \le \bigl(n + L(R + 1)\bigr)\sqrt{\varepsilon} \qquad \text{for all } x \in \mathbb{R}^n.
$$

Here $Dw$ is the gradient vector and $\Delta w = \sum_i \partial_{x_i x_i} w$. The second declaration states the same with the definitions of [[Bounded-Hamiltonian]] and [[Bernstein-Coercivity]] written out, as in [[Static-Vanishing-Viscosity]].

## Why it matters

It quantifies the convergence of [[Static-Vanishing-Viscosity]]: the vanishing viscosity approximation of the static problem converges at the rate $O(\sqrt\varepsilon)$, which the book says is the best known rate in general.

## Proof idea

By [[Static-Vanishing-Viscosity]], $R$ bounds the gradients of all the viscous solutions, and any bounded $C^2$ solution with bounded gradient is the constructed one, so it has $\lvert Dw\rvert \le R$; a bounded continuous viscosity solution is the Lipschitz one. The rate is the book's doubling of variables: maximize $w(x) - u(y) - \lvert x - y\rvert^2/(2\alpha) - \delta(\mu(x) + \mu(y))$, where $\mu$ is smooth, grows like $\lvert x\rvert$ and has $\lvert D\mu\rvert + \lvert D^2\mu\rvert \le 1$, so that a maximum exists; at the maximum point the classical second-order test for $w$ and the viscosity supersolution test for $u$ combine, the Lipschitz bounds of $H$ on $\mathbb{R}^n \times B(0, R + 1)$ control the differences, and $\varepsilon\Delta$ of the penalization gives a term $\varepsilon n/\alpha$ (with $\Delta\mu \le n$); then $\delta \to 0$ and $\alpha = \sqrt\varepsilon$. The other inequality is the same argument for $-w$, $-u$ and $\tilde H(x, p) = -H(x, -p)$.

## Fidelity

1. Tran (2021), Theorem 1.42 (`Rate of convergence for static problem`), `chapter1-HJ.tex`, lines 2113–2122, proof lines 2143–2226, with the assumptions recalled at lines 2076–2098; the problems `Lec10S` and `Lec10Svarepsilon`, lines 2068–2074.
2. Differences from the book:
   - **$H \in C^3$, stronger than the book's `Lec7-coercivity of H`** ($H \in C^2$, $H, D_pH \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$, coercive), as in Theorem 1.25: the owner's decision of 30 November 2026, alternative 3 of section 14 of `docs/TRAN2021_PLAN.md`. See [[Bounded-Hamiltonian]]. The book's extra hypothesis $H \in \mathrm{Lip}(\mathbb{R}^n \times B(0, R))$ for each $R$ follows from it, and item 3 asserts it on the ball that is used.
   - **$\varepsilon n \le 1$** where the book has $\varepsilon \in (0, 1)$: the viscous solutions and their $\varepsilon$-independent gradient bound are constructed in that range only (row 30 of `paper_registry/misprints/Tran2021.md`, the static counterpart of the owner's ruling for Theorem 1.25, section 16 of `docs/TRAN2021_PLAN.md`). For $n \ge 2$ the statement says nothing about $\varepsilon \in (1/n, 1)$. The declaration `tran_theorem_1_42_conditional`, which has no note, gives the same estimate for every $\varepsilon > 0$ and any bounded classical solution with a given gradient bound.
   - The book's $C$ is explicit here, $C = n + L(R + 1)$, with $L$ any Lipschitz constant of $H$ in $x$ and in $p$ on $\mathbb{R}^n \times B(0, R + 1)$; item 3 shows such an $L$ exists.
   - The book's $u^\varepsilon$ is "the unique smooth solution" and $u$ "the unique Lipschitz viscosity solution"; here $w$ is any bounded $C^2$ solution with bounded gradient and $u$ any bounded continuous viscosity solution, a larger class on both sides. Items 1 and 2 assert that they exist, which the book takes from Corollary 1.28 and the literature.
   - $n \ge 1$ is assumed.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \lvert p\rvert^2$, where $u = w = 0$ for every $\varepsilon$. Items 1 and 2 make the universally quantified item 4 non-vacuous. The derivatives are those of $C^2$ functions, $\sqrt{\varepsilon}$ is of a positive number, and no integral or supremum occurs.
4. Misprints: row 30 (the range of $\varepsilon$) is read as $\varepsilon n \le 1$; row 31 of `paper_registry/misprints/Tran2021.md` ($\Delta\mu \le n$ in Step 1, where the book prints $1$) is the reading used, and accounts for the $n$ in the constant.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousFinal`

**Lean:** `PDEBase.HamiltonJacobi.tran_theorem_1_42`, in `PDEBase.HamiltonJacobi.StaticViscousFinal`

```lean
PDEBase.HamiltonJacobi.tran_theorem_1_42 {n : ℕ}
  {H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ} (hn : 0 < n)
  (hH : PDEBase.Parabolic.IsBoundedHamiltonian 3 H) (hΦ : PDEBase.Parabolic.IsCoercivePhi H) :
  ∃ R,
    0 ≤ R ∧
      (∃ u,
          Continuous u ∧
            (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |u x| ≤ C) ∧
              PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
                u) ∧
        (∀ (ε : ℝ),
            0 < ε →
              ε * ↑n ≤ 1 →
                ∃ w,
                  ContDiff ℝ 2 w ∧
                    (∃ C, ∀ (x : PDEBase.Parabolic.Eucl n), |w x| ≤ C) ∧
                      (∀ (x : PDEBase.Parabolic.Eucl n), ‖gradient w x‖ ≤ R) ∧
                        ∀ (x : PDEBase.Parabolic.Eucl n),
                          w x + H x (gradient w x) -
                              ε *
                                ∑ i,
                                  ((fderiv ℝ (fderiv ℝ w) x) (EuclideanSpace.single i 1))
                                    (EuclideanSpace.single i 1) =
                            0) ∧
          (∃ L,
              0 ≤ L ∧
                (∀ (x y p : PDEBase.Parabolic.Eucl n),
                    ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) ∧
                  ∀ (x p q : PDEBase.Parabolic.Eucl n),
                    ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) ∧
            ∀ (L : ℝ),
              0 ≤ L →
                (∀ (x y p : PDEBase.Parabolic.Eucl n),
                    ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) →
                  (∀ (x p q : PDEBase.Parabolic.Eucl n),
                      ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) →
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
                                          ∀ (x : PDEBase.Parabolic.Eucl n),
                                            |w x - u x| ≤ (↑n + L * (R + 1)) * √ε
```

**Proof record:** [[Static-Viscous-Rate.proof]]

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Bounded-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
