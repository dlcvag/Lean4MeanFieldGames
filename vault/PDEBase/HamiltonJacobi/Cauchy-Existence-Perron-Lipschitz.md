---
type: "theorem"
title: "Existence of a Lipschitz viscosity solution of the Cauchy problem by Perron's method"
summary: "For a continuous coercive Hamiltonian bounded on bounded sets of momenta and a C1 initial datum with bounded values and derivative, the Cauchy problem has a bounded, uniformly continuous, jointly Lipschitz viscosity solution lying between u0 - C0 t and u0 + C0 t, with no Lipschitz structure condition on H."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$ be continuous, bounded on $\mathbb{R}^d \times \{\Vert p\Vert  \le R\}$ for every $R$, and coercive: for every $M$ there is $R$ with $H(x, p) \ge M$ whenever $\Vert p\Vert  \ge R$. Let $u_0 \in C^1(\mathbb{R}^d)$ be bounded with $\Vert Du_0\Vert  \le L_0$. Then there are $C_0 \ge 0$ and $U : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ such that

1. $U(0, x) = u_0(x)$ for all $x$, and $u_0(x) - C_0 t \le U(t, x) \le u_0(x) + C_0 t$ for all $t \ge 0$ and $x$;
2. $U$ is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ for every $T > 0$;
3. $U$ is a [[Viscosity-Solution]] of $\partial_t U + H(x, D_x U) = 0$ on $(0, T) \times \mathbb{R}^d$ for every $T > 0$;
4. there is $L \ge 0$ with $\lvert U(t, x) - U(s, y)\rvert  \le L\Vert x - y\Vert  + C_0\lvert t - s\rvert $ for all $t, s \ge 0$ and $x, y$.

No Lipschitz structure condition on $H$ is assumed.

## Why it matters

It is the existence half of Tran's Theorem 1.36 (and of Theorem 1.38, where the structure condition is dropped): the solution of the Cauchy problem is built, and is automatically Lipschitz in space and time. Combined with [[Cauchy-Lipschitz-Bounded-Data]] it gives the unique solution of [[Cauchy-Existence-Uniqueness-Lipschitz]].

## Proof idea

Put $C_0 = \max(0, \sup\{|H(x, p)| : \|p\| \le L_0\})$ and choose $L$ at least $L_0$ and at least the coercivity radius for the level $C_0$. Consider the family of continuous viscosity subsolutions between the barriers $u_0 \mp C_0 t$ that are $L$-Lipschitz in $x$, and let $u$ be their supremum (the Perron function). (i) The family is closed under time shifts after taking the maximum with the lower barrier, so by maximality $|u(t + h, x) - u(t, x)| \le C_0 h$. (ii) $u$ is $L$-Lipschitz in $x$, hence jointly continuous. (iii) $u$ is a subsolution by the supremum property [[Viscosity-Subsolution-Supremum]], and a supersolution by the Perron bump: if a test function touches $u$ from below with $\varphi_t + H < 0$ there, then $\varphi_t \ge -C_0$ gives $H(x_0, D\varphi) < C_0$, hence $\|D\varphi\| < L$ by coercivity, and $\max(u, \varphi + \varepsilon)$ is a larger member of the family, a contradiction. Setting $U(0, \cdot) = u_0$ gives the joint Lipschitz bound and uniform continuity on slabs.

## Fidelity

1. Tran (2021), Theorem 1.34 (Perron's method for the Cauchy problem, lines 1701–1714, proof 1727–1772), Remark 1.35 (lines 1774–1784) and the existence part of Theorem 1.36 (lines 1814–1821, proof 1830–1869).
2. Differences from the book:
   - **The route departs from the book.** The book proves Theorem 1.34 assuming that the Perron supremum is continuous (line 1728) and takes continuity from Remark 1.35, which says that the upper envelope $u^*$ is a subsolution, the lower envelope $u_*$ a supersolution, and comparison gives $u^* \le u_*$. That needs a comparison principle for bounded semicontinuous functions, which the book does not prove and the library does not have; and Step 2 of the proof of Theorem 1.36 gets the time Lipschitz bound by comparison. The Lean uses neither: continuity comes from restricting the Perron family to functions that are $L$-Lipschitz in $x$ (so $u$ is $L$-Lipschitz in $x$), the time Lipschitz bound from time-translation invariance of the family and maximality, and the supersolution property from the bump argument above. The result is also stronger on one point: no structure condition is used, only continuity and coercivity.
   - The book's Perron function is the supremum of all continuous subsolutions between the barriers. The Lean's is the supremum over those that are in addition $L$-Lipschitz in $x$ for a suitable fixed $L$; the two agree under the book's hypotheses, but the Lean does not prove that.
   - The book's hypotheses (`con:H-coercive`, `con:u-0-Perron`): $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$, $\lim_{|p| \to \infty}\inf_x H = +\infty$, $u_0 \in C^1$ with finite $C^1$ norm. The Lean uses continuity and boundedness of $H$ on $\mathbb{R}^d \times \{\|p\| \le R\}$ (uniform continuity is not used) and coercivity in the form above; $\|u_0\|_{C^1} < \infty$ is stated as $u_0$ bounded with bounded derivative.
   - The book's Theorem 1.34 describes $u$ only for $t > 0$ and does not prove $u(\cdot, 0) = u_0$. The Lean defines $U(0, \cdot) = u_0$ and proves the barriers on $t \ge 0$, boundedness and uniform continuity up to $t = 0$ (from the Lipschitz bound).
   - The constant $C_0$ here is $\max(0, \sup_{\|p\| \le L_0}|H|)$, which is at least the book's $\sup_x|H(x, Du_0(x))|$.
   - Momentum-last notation $H(x, p)$ with $p$ a continuous linear functional; the Hamiltonian is time-independent; the viscosity definition is the one of [[Viscosity-Solution]] on the open interval $(0, T)$.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|$, $u_0 = 0$, $L_0 = 0$ (continuous, bounded on balls, coercive); then $C_0 = 0$ and $U = 0$ is a solution with all four properties. The supremum $\sup\{|H|: \|p\| \le L_0\}$ is bounded by hypothesis, so $C_0$ is not a junk value; the Perron supremum is over a set of reals that is nonempty (it contains the lower barrier) and bounded above by the upper barrier. Derivatives are those of the $C^1$ function $u_0$ and of test functions; the conclusion is not trivial, since it asserts the equation and the initial value.
4. Misprints: none concern this statement; row 26 of `paper_registry/misprints/Tran2021.md` (the sign of the upper barrier in Step 1 of Theorem 1.36) is read as $u_0 + C_0 t$, as here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistence`

**Lean:** `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy`, in `PDEBase.HamiltonJacobi.PerronCauchyExistence`

```lean
PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_cont : Continuous (Function.uncurry H))
  (hcoer :
    ∀ (M : ℝ),
      ∃ R,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          R ≤ ‖p‖ → M ≤ H x p)
  (hH_bdd :
    ∀ (R : ℝ),
      ∃ C,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          ‖p‖ ≤ R → |H x p| ≤ C)
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
  (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin d)), |u₀ x| ≤ M) {L₀ : ℝ}
  (hDu₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), ‖fderiv ℝ u₀ x‖ ≤ L₀) :
  ∃ C₀ U,
    0 ≤ C₀ ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)), U (0, x) = u₀ x) ∧
        (∀ (t : ℝ),
            0 ≤ t →
              ∀ (x : EuclideanSpace ℝ (Fin d)),
                u₀ x - C₀ * t ≤ U (t, x) ∧ U (t, x) ≤ u₀ x + C₀ * t) ∧
          (∀ (T : ℝ), 0 < T → Bornology.IsBounded (U '' Set.Icc 0 T ×ˢ Set.univ)) ∧
            (∀ (T : ℝ), 0 < T → UniformContinuousOn U (Set.Icc 0 T ×ˢ Set.univ)) ∧
              (∀ (T : ℝ),
                  0 < T →
                    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
                      (fun x x_1 p => H x_1 p) U) ∧
                ∃ L,
                  0 ≤ L ∧
                    ∀ (t : ℝ),
                      0 ≤ t →
                        ∀ (s : ℝ),
                          0 ≤ s →
                            ∀ (x y : EuclideanSpace ℝ (Fin d)),
                              |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|
```

**Proof record:** [[Cauchy-Existence-Perron-Lipschitz.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
