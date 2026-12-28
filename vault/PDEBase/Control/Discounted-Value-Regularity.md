---
type: "theorem"
title: "Bounds and Hölder regularity of the discounted value function"
summary: "For a compact control set and b continuous, bounded and Lipschitz in x (or whenever trajectories exist), the discounted value function satisfies |u| <= C/lambda, and with lambda_0 the Lipschitz constant of b in space it is Lipschitz if lambda > lambda_0, alpha-Hölder for every alpha < 1 if lambda = lambda_0, (lambda/lambda_0)-Hölder if lambda < lambda_0, and uniformly continuous in all cases."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.abs_discountedValue_le_of_compact", "PDEBase.Control.discountedValue_lipschitz_of_gt_of_compact", "PDEBase.Control.discountedValue_holder_of_eq_of_compact", "PDEBase.Control.discountedValue_holder_of_lt_of_compact", "PDEBase.Control.discountedValue_uniformContinuous_of_compact", "PDEBase.Control.abs_discountedValue_le", "PDEBase.Control.discountedValue_lipschitz_of_gt", "PDEBase.Control.discountedValue_holder_of_eq", "PDEBase.Control.discountedValue_holder_of_lt", "PDEBase.Control.discountedValue_uniformContinuous"]
challenge: "Challenges.PDEBase.Control.DiscountedValueRegularity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $V$ be a nonempty metric space with its Borel $\sigma$-algebra. Let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$, let $C \ge 0$, and let $f : \mathbb{R}^n \times V \to \mathbb{R}$ be continuous with
$$
\lvert f(z, a) \rvert \le C, \qquad \lvert f(z_1, a) - f(z_2, a) \rvert \le C \Vert z_1 - z_2 \Vert
$$
for all $z, z_1, z_2 \in \mathbb{R}^n$ and $a \in V$. Assume either (the book's assumptions) that $V$ is compact and $b$ is continuous with $\Vert b(z, a) \Vert \le C$, or that for every $x \in \mathbb{R}^n$ and every measurable $v : \mathbb{R} \to V$ there is a [[Controlled-Trajectory|trajectory]] of $y' = b(y, v)$ from $x$. In the first case, for item 1, assume also $\Vert b(z_1, a) - b(z_2, a) \Vert \le C \Vert z_1 - z_2 \Vert$. For $\lambda > 0$ let $u_\lambda$ be the [[Discounted-Value-Function]] with discount $\lambda$.

1. For every $\lambda > 0$ and $x \in \mathbb{R}^n$, $|u_\lambda(x)| \le C/\lambda$. (For this bound, $f$ need only be continuous and bounded by $C$, and $C$ need not be nonnegative.)

Suppose moreover that $\lambda_0 \ge 0$ and $\Vert b(z_1, a) - b(z_2, a) \Vert \le \lambda_0 \Vert z_1 - z_2 \Vert$ for all $z_1, z_2, a$.

2. If $\lambda > \lambda_0$, then $u_\lambda$ is Lipschitz with constant $C/(\lambda - \lambda_0)$.
3. If $\lambda = \lambda_0 > 0$, then for every $0 < \alpha < 1$, $u_\lambda$ is $\alpha$-Hölder continuous with constant $\frac{2C}{\lambda_0} \bigl( 1 + \frac{1}{1 - \alpha} \bigr)$: $|u_\lambda(x) - u_\lambda(z)| \le \frac{2C}{\lambda_0} \bigl( 1 + \frac{1}{1 - \alpha} \bigr) \Vert x - z \Vert^\alpha$.
4. If $0 < \lambda < \lambda_0$, then $u_\lambda$ is $(\lambda/\lambda_0)$-Hölder continuous with constant $2C \bigl( \frac{1}{\lambda_0 - \lambda} + \frac{1}{\lambda} \bigr)$.
5. For every $\lambda > 0$, $u_\lambda$ is uniformly continuous on $\mathbb{R}^n$.

## Why it matters

The bound and uniform continuity put $u$ in $\mathrm{BUC}(\mathbb{R}^n)$, the class in which the static equation has a comparison principle ([[Static-Viscosity-Comparison]]), so that $u$ is the unique solution of $\lambda u + H(x, Du) = 0$ there ([[Discounted-Value-Viscosity-Solution]]).

## Proof idea

The bound is $|J| \le C \int_0^\infty e^{-\lambda s}\, ds$. For the regularity, compare the dynamic programming principle ([[Discounted-Value-DPP]]) at $x$ and $z$ with the same control: by the Grönwall estimate the trajectories satisfy $\Vert y_x(s) - y_z(s) \Vert \le e^{\lambda_0 s} \Vert x - z \Vert$, so the costs on $[0, t]$ differ by at most $C \Vert x - z \Vert \int_0^t e^{(\lambda_0 - \lambda) s} ds$, and the remainders by at most $\frac{2C}{\lambda} e^{-\lambda t}$. Take $t = \infty$ when $\lambda > \lambda_0$, and otherwise choose $t$ in terms of $\Vert x - z \Vert$ to balance the two terms.

## Fidelity

1. Tran (2021), Theorem 2.9, label `Regularity of the value function based on DPP`, `chapter2-HJ.tex`, lines 322–333; proof in Appendix H, solution of the exercise `regularity_using_DPP`, `appendix-HJ-problems.tex`, lines 330–467.
2. Differences from the book:
   - The book's form is the five theorems with suffix `_of_compact`: $V$ compact and $b$ continuous and bounded by $C$, with the existence of trajectories discharged by `isControlledTrajectory_exists` ([[Controlled-ODE-Existence-Uniqueness]]). The five without the suffix ask instead that every measurable control have a trajectory from every point, and nothing else of $V$ or of the size of $b$. The book also assumes $b$ $C$-Lipschitz in $x$; the Lean uses only its Lipschitz constant $\lambda_0$.
   - The book sets $\lambda_0 = \Vert D_x b \Vert_{L^\infty}$. The Lean takes $\lambda_0$ to be a Lipschitz constant of $b$ in $x$, uniform in the control. For $b$ Lipschitz in $x$ the best such constant is $\Vert D_x b \Vert_{L^\infty}$, so the cases $\lambda > \lambda_0$, $= \lambda_0$, $< \lambda_0$ are the book's when $\lambda_0$ is taken optimal; with a larger $\lambda_0$, parts 2 to 4 are still true but weaker.
   - The book's constant $C$ is the one of its standing assumptions on $f$ (and $b$), which the statement doesn't recall; the inventory records this as imprecise. The Lean uses $C$ as a bound for $|f|$ and as a Lipschitz constant of $f$ in $x$, and gives explicit Hölder and Lipschitz constants, which the book doesn't.
   - The book's $C^{0,1}$ and $C^{0,\alpha}$ include boundedness, which is part 1. Its closing remark that $u \in \mathrm{BUC}$ in all cases is parts 1 and 5.
   This is the book's theorem, in the forms with suffix `_of_compact`.
3. Vacuity check: the hypotheses are satisfiable, for example $V$ a single point, $b = 0$, $\lambda_0 = 0$, $f = 0$, $C = 0$. Junk values: as in [[Discounted-Value-DPP]], every cost is a genuine integral and every infimum is over a nonempty set bounded below. The Hölder exponents and constants are real numbers with nonnegative values, as the statements require.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.9.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedValueRegularity`

**Lean:** `PDEBase.Control.abs_discountedValue_le_of_compact`, in `PDEBase.Control.DiscountedValue`

```lean
PDEBase.Control.abs_discountedValue_le_of_compact.{u_1} {n : ℕ} {V : Type u_1} [Nonempty V]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {lam C : ℝ} (hlam : 0 < lam)
  (hb_cont : Continuous (Function.uncurry b))
  (hb_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z a‖ ≤ C)
  (hb_lip : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
  {f : EuclideanSpace ℝ (Fin n) → V → ℝ} (hf_cont : Continuous (Function.uncurry f))
  (hf_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), |f z a| ≤ C)
  (x : EuclideanSpace ℝ (Fin n)) : |PDEBase.Control.discountedValue b lam f x| ≤ C / lam
```

**Proof record:** [[Discounted-Value-Regularity.proof]]

## Lean dependencies

- [[Controlled-Trajectory]]
- [[Discounted-Value-Function]]
<!-- generated:end -->
