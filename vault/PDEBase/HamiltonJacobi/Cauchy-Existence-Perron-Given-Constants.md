---
type: "theorem"
title: "Perron existence for the Cauchy problem with given constants"
summary: "For a continuous Hamiltonian, a C1 datum u0 that is L-Lipschitz, and constants C0, L with |H(x, Du0(x))| ≤ C0 and H(x, p) ≥ C0 for ‖p‖ ≥ L, the Cauchy problem has a viscosity solution on (0, ∞) × ℝ^d that is L-Lipschitz in space and C0-Lipschitz in time, with no boundedness of u0 and no structure condition on H."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$ be continuous. Let $u_0 \in C^1(\mathbb{R}^d)$, and let $C_0 \ge 0$ and $L \ge 0$ be such that

1. $\lvert H(x, Du_0(x))\rvert \le C_0$ for every $x$;
2. $\lvert u_0(x) - u_0(y)\rvert \le L\Vert x - y\Vert$ for all $x, y$;
3. $H(x, p) \ge C_0$ for every $x$ and every $p$ with $\Vert p\Vert \ge L$.

Then there is $U : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ with $U(0, x) = u_0(x)$ for every $x$, which is a [[Viscosity-Solution|viscosity solution]] of $\partial_t U + H(x, D_x U) = 0$ on $(0, \infty) \times \mathbb{R}^d$, and satisfies
$$\lvert U(t, x) - U(s, y)\rvert \le L\Vert x - y\Vert + C_0\lvert t - s\rvert \qquad \text{for all } t, s \ge 0 \text{ and } x, y \in \mathbb{R}^d.$$

## Why it matters

[[Cauchy-Existence-Perron-Lipschitz]] chooses $C_0$ and $L$ itself, so two data get two pairs of constants. Here the caller fixes them, and the solution's Lipschitz constants depend only on $C_0$ and $L$. That is what lets a family of smooth data, all with gradients bounded by the same $K$, give solutions with the same Lipschitz bound, and so pass to a limit: it is the step from $C^1$ data to Lipschitz data in [[Cauchy-Existence-Uniqueness-Lipschitz-Data]]. The datum need not be bounded.

## Proof idea

Perron's method with the barriers $u_0 \mp C_0 t$, as in [[Cauchy-Existence-Perron-Lipschitz]]: take the supremum of the continuous viscosity subsolutions that lie between the barriers and are $L$-Lipschitz in $x$. The first hypothesis makes $u_0 - C_0 t$ a subsolution and $u_0 + C_0 t$ a supersolution; the supremum is a subsolution, and the third hypothesis is the coercivity the Perron bump needs to make it a supersolution: a test function touching from below with $\varphi_t + H < 0$ has $\varphi_t \ge -C_0$, so $H(x, D\varphi) < C_0$ and $\Vert D\varphi\Vert < L$. Time-translation invariance of the family gives the $C_0$ bound in time. Setting $U(0, \cdot) = u_0$ joins the two.

## Fidelity

1. **No printed source states this result; it is a project lemma.** It is related to, but is not, the existence part of Tran (2021), Theorem 1.36 (`chapter1-HJ.tex`, lines 1814–1821, proof 1830–1869), with Theorem 1.34 (Perron's method, lines 1701–1714) and Remark 1.37 (lines 1874–1909). The book never takes $C_0$ and $L$ as given, never works with a merely continuous $H$ or an unbounded $u_0$, and never uses coercivity at a single level. Nor is the argument the book's: its proof of Theorem 1.36 takes $C_0$ from the barriers of Theorem 1.34 (Step 1), gets the time Lipschitz bound from the comparison principle, which needs the structure condition `con:H-Lip` (Step 2), and leaves the spatial Lipschitz bound as an exercise (Step 3, Exercise `exe:step3`), with no constant $L$ and no coercivity threshold. The proof here is the project's own Lipschitz-in-$x$ Perron construction of [[Cauchy-Existence-Perron-Lipschitz]], which uses no comparison principle. The book is cited for the setting and for the barriers $u_0 \mp C_0 t$, which come from its Theorem 1.34.
2. Differences from the book:
   - **The constants are hypotheses.** In the book $C_0 = \Vert H(\cdot, Du_0(\cdot))\Vert_{L^\infty}$ and $L$ comes from coercivity; here any $C_0, L \ge 0$ satisfying 1–3 may be given. Hypothesis 3 is the book's coercivity `con:H-coercive` used only at the level $C_0$.
   - **Weaker hypotheses on $H$ and $u_0$.** The book assumes `con:H-coercive` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R$, $\inf_x H \to \infty$) and `con:u-0-Perron` ($\Vert u_0\Vert_{C^1} < \infty$). Here $H$ is only continuous, and $u_0$ is $C^1$ and Lipschitz but need not be bounded.
   - **No uniqueness.** Only existence is stated; uniqueness among Lipschitz solutions is in [[Cauchy-Existence-Uniqueness-No-Structure]] and needs $H$ bounded and uniformly continuous on slabs.
   - **The route** is the one of [[Cauchy-Existence-Perron-Lipschitz]], which departs from the book (Lipschitz-in-$x$ Perron family instead of the continuity the book assumes, and no comparison principle); see its Fidelity section.
   - The book's $u(x, t)$ is written $U(t, x)$; $p$ is a continuous linear functional; the viscosity definition is the one of [[Viscosity-Solution]] on the open half-line $(0, \infty)$.
3. Vacuity check: the hypotheses are satisfiable and non-trivial, for example $H(x, p) = \Vert p\Vert$, $u_0(x) = \langle a, x\rangle$ with $\Vert a\Vert = 1$, $C_0 = 1$, $L = 1$: then $U(t, x) = \langle a, x\rangle - t$ is the solution. $Du_0$ is the derivative of a $C^1$ function, so $\mathrm{fderiv}$ has no junk value; the conclusion asserts the equation, the initial value and a bound, none of which holds for an arbitrary $U$.
4. Misprints: row 26 of `paper_registry/misprints/Tran2021.md` (the upper barrier in Step 1 of Theorem 1.36, printed $u_0 - C_0 t$) is read as $u_0 + C_0 t$, as here. No new misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`

**Lean:** `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants`, in `PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`

```lean
PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_cont : Continuous (Function.uncurry H)) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
  (hH_u₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), |H x (fderiv ℝ u₀ x)| ≤ C₀)
  (hLip : ∀ (x y : EuclideanSpace ℝ (Fin d)), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
  (hLcoer :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), L ≤ ‖p‖ → C₀ ≤ H x p) :
  ∃ U,
    (∀ (x : EuclideanSpace ℝ (Fin d)), U (0, x) = u₀ x) ∧
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0) (fun x x_1 p => H x_1 p) U ∧
        ∀ (t : ℝ),
          0 ≤ t →
            ∀ (s : ℝ),
              0 ≤ s →
                ∀ (x y : EuclideanSpace ℝ (Fin d)),
                  |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|
```

**Proof record:** [[Cauchy-Existence-Perron-Given-Constants.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
