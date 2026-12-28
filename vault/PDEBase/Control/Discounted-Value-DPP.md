---
type: "theorem"
title: "Dynamic programming principle for the discounted value function"
summary: "For a compact control set, b continuous, bounded and Lipschitz in x, lambda > 0, continuous bounded running cost and t >= 0, u(x) is the infimum over controls and trajectories of the cost on [0, t] plus exp(-lambda t) u(y(t)); the same holds for any b once every measurable control has a trajectory from every point."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.discountedValue_dpp_of_compact", "PDEBase.Control.discountedValue_dpp"]
challenge: "Challenges.PDEBase.Control.DiscountedValue"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $V$ be a nonempty metric space with its Borel $\sigma$-algebra. Let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$, let $\lambda > 0$ and $C \in \mathbb{R}$, and let $f : \mathbb{R}^n \times V \to \mathbb{R}$ be continuous with $|f(z, a)| \le C$ for all $z, a$. Assume that for every $x \in \mathbb{R}^n$ and every measurable $v : \mathbb{R} \to V$ there is a [[Controlled-Trajectory|trajectory]] of $y' = b(y, v)$ from $x$. Let $u$ be the [[Discounted-Value-Function]]. Then for every $x \in \mathbb{R}^n$ and $t \ge 0$,
$$
u(x) = \inf \Bigl\{ \int_0^t e^{-\lambda s} f(y(s), v(s))\, ds + e^{-\lambda t} u(y(t)) \Bigr\},
$$
the infimum over all pairs of a measurable control $v : \mathbb{R} \to V$ and a trajectory $y$ of $y' = b(y, v)$ from $x$.

The existence assumption holds, and so the principle, when $V$ is moreover compact and $b$ is continuous with $\Vert b(z, a) \Vert \le C$ and $\Vert b(z_1, a) - b(z_2, a) \Vert \le C \Vert z_1 - z_2 \Vert$ for all $z, z_1, z_2, a$, which are the book's assumptions. More generally a trajectory exists for every measurable control when $V$ is compact and $b$ is continuous, bounded and Lipschitz in $z$ uniformly in $a$, with any constants ([[Controlled-ODE-Existence-Uniqueness]]).

## Why it matters

The dynamic programming principle is the tool from which the regularity of $u$ ([[Discounted-Value-Regularity]]) and the equation $\lambda u + H(x, Du) = 0$ ([[Discounted-Value-Viscosity-Solution]]) are derived.

## Proof idea

Split the cost of a control at time $t$: by a change of variables, the cost on $[t, \infty)$ is $e^{-\lambda t}$ times the cost of the shifted control along the shifted trajectory, which starts at $y(t)$ and is at least $u(y(t))$; this gives $u(x) \ge$ the right side. Conversely, follow a control up to time $t$ and then glue on a nearly optimal control from $y(t)$; the glued control is measurable and the glued curve is a trajectory, which gives the other inequality up to $\varepsilon$.

## Fidelity

1. Tran (2021), Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines 230–301. Standing assumptions of Section 2.1 at lines 51–64 and 115–123.
2. Differences from the book:
   - The book's form is `discountedValue_dpp_of_compact`: $V$ compact and $b$ continuous, bounded by $C$ and $C$-Lipschitz in $x$, with the same $C$ as for $f$, as in the book, and no other hypothesis. Existence of trajectories is discharged there by `isControlledTrajectory_exists`, which applies the existence theorem of [[Controlled-ODE-Existence-Uniqueness]]. The second form, `discountedValue_dpp`, asks only that every measurable control have a trajectory from every point, and nothing else of $b$ or of $V$.
   - The book takes the infimum over controls $v$, the trajectory being the unique one; the Lean takes it over pairs $(v, y)$. With uniqueness these are the same numbers.
   - The book states the principle for $t > 0$; the Lean states it for $t \ge 0$. At $t = 0$ the right side is the infimum of $u(y(0)) = u(x)$ over the pairs, which exist by the hypothesis, so the case is trivial.
   - $f$ is assumed continuous and bounded but not Lipschitz in $x$, which the proof does not need.
   This is the book's theorem, in the first form.
3. Vacuity check: the hypotheses are satisfiable, for example $V$ a single point, $b = 0$, $f = 0$, $C = 0$, where constant curves are trajectories. Junk values: with $\lambda > 0$ and $f$ continuous and bounded, every cost is a genuine integral bounded by $C/\lambda$ and every infimum is over a nonempty set bounded below (`PDEBase.Control.integrableOn_discountedCost`, `PDEBase.Control.discountedValue_bddBelow`). The integral over $[0, t]$ is of a bounded measurable function along a continuous curve, hence genuine.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.6.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedValue`

**Lean:** `PDEBase.Control.discountedValue_dpp_of_compact`, in `PDEBase.Control.DiscountedValue`

```lean
PDEBase.Control.discountedValue_dpp_of_compact.{u_1} {n : ℕ} {V : Type u_1} [Nonempty V]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {lam C : ℝ} (hlam : 0 < lam)
  (hb_cont : Continuous (Function.uncurry b))
  (hb_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z a‖ ≤ C)
  (hb_lip : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
  {f : EuclideanSpace ℝ (Fin n) → V → ℝ} (hf_cont : Continuous (Function.uncurry f))
  (hf_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), |f z a| ≤ C) (x : EuclideanSpace ℝ (Fin n))
  {t : ℝ} (ht : 0 ≤ t) :
  PDEBase.Control.discountedValue b lam f x =
    sInf
      {r |
        ∃ v y,
          Measurable v ∧
            PDEBase.Control.IsControlledTrajectory b x v y ∧
              r =
                (∫ (s : ℝ) in 0..t, Real.exp (-lam * s) * f (y s) (v s)) +
                  Real.exp (-lam * t) * PDEBase.Control.discountedValue b lam f (y t)}
```

**Proof record:** [[Discounted-Value-DPP.proof]]

## Lean dependencies

- [[Controlled-Trajectory]]
- [[Discounted-Value-Function]]
<!-- generated:end -->
