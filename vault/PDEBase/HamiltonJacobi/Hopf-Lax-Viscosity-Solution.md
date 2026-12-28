---
type: "theorem"
title: "The Hopf–Lax formula gives the viscosity solution, for Lipschitz initial data"
summary: "For H convex and superlinear with Legendre transform L, and a Lipschitz initial datum g, the Hopf-Lax function satisfies the viscosity tests for u_t + H(Du) = 0 on (0, infinity) x R^n and equals g at time 0; if g is also bounded, every viscosity solution Lipschitz in space and time with u(0) = g equals the Hopf-Lax minimum."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySolution_eq_hopfLax_of_lipschitz", "PDEBase.HamiltonJacobi.hopfLax_isViscositySolution", "PDEBase.HamiltonJacobi.hopfLax_isViscositySolution_of_lagrangian", "PDEBase.HamiltonJacobi.hopfLax_isViscositySubsolution", "PDEBase.HamiltonJacobi.hopfLax_isViscositySupersolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $K \ge 0$, and let $g : \mathbb{R}^n \to \mathbb{R}$ be $K$-Lipschitz.

1. (Hamiltonian first.) Let $H : \mathbb{R}^n \to \mathbb{R}$ be convex with [[Superlinear-Growth|superlinear growth]], and let $L(v) = \sup_p ( v \cdot p - H(p) )$ be its [[Fenchel-Conjugate|Legendre transform]], as a real number. Then the [[Hopf-Lax-Function]] $u(x, t)$ of $L$ and $g$ is a [[Viscosity-Solution]] of
$$
u_t + H(D_x u) = 0 \qquad \text{in } (0, \infty) \times \mathbb{R}^n,
$$
and $u(x, 0) = g(x)$ for every $x$.

2. (Lagrangian first.) Let $L : \mathbb{R}^n \to \mathbb{R}$ be convex with superlinear growth, and let $H(p) = \sup_v ( p \cdot v - L(v) )$ be its Legendre transform, as a real number. Then the Hopf–Lax function of $L$ and $g$ is a [[Viscosity-Subsolution]] and a [[Viscosity-Supersolution]], hence a viscosity solution, of $u_t + H(D_x u) = 0$ in $(0, \infty) \times \mathbb{R}^n$.

For $t > 0$, $u(x, t) = \inf_y \{ t L((x - y)/t) + g(y) \}$, and the infimum is attained ([[Hopf-Lax-Minimizer-Exists]]).

3. (The book's direction.) In the setting of part 1, suppose $g$ is also bounded, and let $u : [0, \infty) \times \mathbb{R}^n \to \mathbb{R}$ be a viscosity solution of $u_t + H(D_x u) = 0$ in $(0, \infty) \times \mathbb{R}^n$ with $u(0, x) = g(x)$, Lipschitz in space and time on $[0, \infty) \times \mathbb{R}^n$ (there are $A, B \ge 0$ with $|u(t, x) - u(s, y)| \le A \Vert x - y \Vert + B |t - s|$ for $s, t \ge 0$). Then for every $t > 0$ and $x$,
$$
u(x, t) = \min_{y \in \mathbb{R}^n} \Bigl\{ t L\Bigl( \frac{x - y}{t} \Bigr) + g(y) \Bigr\},
$$
the minimum being attained.

## Why it matters

It identifies the Hopf–Lax formula as a solution of the Cauchy problem in the viscosity sense, not only almost everywhere ([[Hopf-Lax-Ae-Solution]]). The Hopf–Lax function is also Lipschitz on $[0, \infty) \times \mathbb{R}^n$ ([[Hopf-Lax-Ae-Solution]]), so it is continuous. It need not be bounded, so it need not be a solution in the book's class $\mathrm{BUC}$: for $n = 1$, $H(p) = p^2/2$ and $g(y) = y$, it is $u(x, t) = x - t/2$. When $g$ is also bounded, $\inf g + t \min L \le u(x, t) \le g(x) + t L(0)$, so $u$ is bounded on each $[0, T] \times \mathbb{R}^n$ and is a solution in the book's class there.

## Proof idea

The Hopf–Lax function satisfies the semigroup property $u(x, t) = \min_y \{ h L((x - y)/h) + u(y, t - h) \}$ for $0 < h < t$, the dynamic programming principle of this setting. Subsolution: for a $C^1$ function $\varphi$ touching $u$ from above at $(t_0, x_0)$ and any $v$, take $y = x_0 - h v$ and let $h \to 0^+$, which gives $\varphi_t + D\varphi \cdot v \le L(v)$; the supremum over $v$ is $\varphi_t + H(D\varphi) \le 0$, since $H = L^*$. Supersolution: take a minimizer $z_h$ for the semigroup at step $h$; the velocities $(x_0 - z_h)/h$ are bounded, and comparing $u - \varphi$ at $(t_0 - h, z_h)$ and $(t_0, x_0)$ gives $\varphi_t + H(D\varphi) \ge 0$ in the limit. Part 1 follows from part 2 with the Legendre transform of $H$, using $L^* = H$ for convex superlinear $H$. Part 3: the Hopf–Lax function is Lipschitz in space and time when $g$ is (Evans, Section 3.3.2, Lemma 2), and is a solution by part 1; two Lipschitz solutions with the same bounded initial values coincide ([[Cauchy-Existence-Uniqueness-No-Structure]], the book's Theorem 1.38), and the minimum is attained ([[Hopf-Lax-Minimizer-Exists]]).

## Fidelity

1. Tran (2021), Theorem 2.26, label `thm: The Hopf--Lax formula`, `chapter2-HJ.tex`, lines 880–894, under the assumption `Hopf-Lax H` (lines 865–878).
2. Differences from the book:
   - **Restricted: Lipschitz initial data.** The book takes $u_0 \in \mathrm{BUC}(\mathbb{R}^n)$ and states that "the" viscosity solution is given by the Hopf–Lax formula, with the infimum attained. Part 3 is that statement for $u_0$ bounded and Lipschitz, with "the" solution read as the solution in the class where the book proves uniqueness for a superlinear $H$: Lipschitz solutions with data in $\mathrm{BUC} \cap \mathrm{Lip}$ (Theorem 1.38 and the remark after it, `chapter1-HJ.tex`, lines 1911–1918). The book's comparison principle for $\mathrm{BUC}$ solutions (Theorem 1.23) assumes $H$ Lipschitz, which a superlinear $H$ is not, so for $u_0 \in \mathrm{BUC}$ not Lipschitz the book's statement rests on a uniqueness result that neither the book nor the library proves. That case remains open. Parts 1 and 2 are the converse direction, that the formula gives a solution, for Lipschitz $g$. The data classes of parts 1 and 2 and of the book overlap without either containing the other: $g(y) = y$ is Lipschitz and unbounded, so it is covered by parts 1 and 2 and not by the book, and $g(y) = \min(1, \sqrt{\lvert y \rvert})$ is bounded and uniformly continuous but not Lipschitz, so it is covered by the book and not here.
   - The book's assumption `Hopf-Lax H` asks $H$ convex and superlinear, and notes that $L = H^*$ is then convex and superlinear; part 1 has exactly these hypotheses on $H$, and part 2 the corresponding ones on $L$.
   - The equation is written with time first and the spatial gradient as a linear functional, converted to a vector by the Riesz isomorphism, as in [[Viscosity-Solution]]; continuity is not part of the predicate, and is supplied by [[Hopf-Lax-Ae-Solution]].
3. Vacuity check: the hypotheses are satisfiable, for example $H(p) = \frac{1}{2} \Vert p \Vert^2$ and $g = 0$. Junk values: the Legendre transforms are genuine suprema since the functions transformed are convex and superlinear; the Hopf–Lax infimum is genuine and attained for Lipschitz $g$ ([[Hopf-Lax-Function]]).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.26.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxViscosity`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySolution_eq_hopfLax_of_lipschitz`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`

```lean
PDEBase.HamiltonJacobi.isViscositySolution_eq_hopfLax_of_lipschitz {n : ℕ} {K : NNReal}
  {H g : EuclideanSpace ℝ (Fin n) → ℝ} (hH : ConvexOn ℝ Set.univ H)
  (hs : PDEBase.HamiltonJacobi.Superlinear H) (hg : LipschitzWith K g)
  (hg_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin n)), |g x| ≤ M) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_lip :
    ∃ A B,
      0 ≤ A ∧
        0 ≤ B ∧
          ∀ (t : ℝ),
            0 ≤ t →
              ∀ (s : ℝ),
                0 ≤ s →
                  ∀ (x y : EuclideanSpace ℝ (Fin n)),
                    |u (t, x) - u (s, y)| ≤ A * ‖x - y‖ + B * |t - s|)
  (hu_sol :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 D => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D)) u)
  (hu_init : ∀ (x : EuclideanSpace ℝ (Fin n)), u (0, x) = g x) :
  have L := fun v => (AnalysisBase.Convex.conjugate (fun p => ↑(H p)) ((innerSL ℝ) v)).toReal;
  ∀ (t : ℝ),
    0 < t →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        u (t, x) = PDEBase.HamiltonJacobi.hopfLax L g x t ∧
          IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (u (t, x))
```

**Proof record:** [[Hopf-Lax-Viscosity-Solution.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
