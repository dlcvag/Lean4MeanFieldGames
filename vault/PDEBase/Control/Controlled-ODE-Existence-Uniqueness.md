---
type: "theorem"
title: "Existence and uniqueness for a controlled ODE with a measurable control"
summary: "For b continuous, bounded by C and C-Lipschitz in space and a measurable control v with values in a compact metric space, the controlled ODE y' = b(y, v), y(0) = x, has a solution continuous on [0, infinity), it is C-Lipschitz in time, and it is the only continuous solution."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.controlledODE_exists", "PDEBase.Control.controlledODE_exists_unique_lipschitz"]
challenge: "Challenges.PDEBase.Control.ControlledODEExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a compact metric space with its Borel $\sigma$-algebra, let $C \in \mathbb{R}$, and let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ be continuous with
$$
\Vert b(z, a) \Vert \le C, \qquad \Vert b(z_1, a) - b(z_2, a) \Vert \le C\, \Vert z_1 - z_2 \Vert
$$
for all $z, z_1, z_2 \in \mathbb{R}^n$ and $a \in V$. Let $v : \mathbb{R} \to V$ be measurable and let $x \in \mathbb{R}^n$. Then there is a curve $y : \mathbb{R} \to \mathbb{R}^n$ such that

1. $y$ is continuous on $[0, \infty)$ and $y(t) = x + \int_0^t b(y(s), v(s))\, ds$ for every $t \ge 0$;
2. $\Vert y(t) - y(s) \Vert \le C |t - s|$ for all $t, s \ge 0$;
3. every curve $z : \mathbb{R} \to \mathbb{R}^n$ that is continuous on $[0, \infty)$ and satisfies $z(t) = x + \int_0^t b(z(s), v(s))\, ds$ for every $t \ge 0$ agrees with $y$ on $[0, \infty)$.

The first declaration gives item 1 alone; the second gives all three.

## Why it matters

The book asserts this, with no proof, to define the trajectory $y_{x,v}$ of every control, on which the discounted cost and value function are built ([[Discounted-Value-Function]]). Mathlib's Picard–Lindelöf theorem needs a vector field continuous in time, which a measurable control does not give. The theorem discharges the existence hypothesis of [[Discounted-Value-DPP]] and [[Discounted-Value-Regularity]] under the book's assumptions, and is used in [[Discounted-Value-Viscosity-Solution]].

## Proof idea

Picard iteration. Let $P y(t) = x + \int_0^t b(y(s), v(s))\, ds$. The iterates $y_k = P^k(x)$ are continuous on $[0, \infty)$ and satisfy $\Vert y_{k+1}(t) - y_k(t) \Vert \le (Ct)^{k+1}/(k+1)!$, so they converge at every $t \ge 0$. The limit is $C$-Lipschitz, hence continuous, and dominated convergence (the integrand is bounded by $C$) passes to the limit in $y_{k+1} = P y_k$. Uniqueness is the Grönwall estimate of [[Controlled-ODE-Trajectory-Estimates]] with $x = z$.

## Fidelity

1. Tran (2021), Section 2.1, `chapter2-HJ.tex`, lines 66–72: "the ODE has a unique solution", with the integral form of a solution at line 71, under the assumptions at lines 51–64. The book gives no proof. Part 2 is Lemma 2.2(a) for this solution.
2. Differences from the book:
   - The control is a measurable map on $\mathbb{R}$ rather than on $[0, \infty)$; only its restriction to $[0, \infty)$ matters, and any measurable control on $[0, \infty)$ extends to one on $\mathbb{R}$.
   - Uniqueness is among curves continuous on $[0, \infty)$, which every solution in the book's sense is, by the integral identity.
   - The book takes $C > 0$; the Lean takes any real $C$, and a negative $C$ makes the hypotheses unsatisfiable (a norm is nonnegative) unless $V$ is empty, in which case there is no measurable $v$.
   This is the full statement of the book's claim.
3. Vacuity check: the hypotheses are satisfiable, for example $V$ a single point, $b = 0$, $C = 0$. The integrals in the conclusion are genuine: the integrand is bounded and measurable along a continuous curve (`PDEBase.Control.intervalIntegrable_controlled_rhs`), and the theorem produces the curve.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Section 2.1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.ControlledODEExistence`

**Lean:** `PDEBase.Control.controlledODE_exists`, in `PDEBase.Control.ControlledODEExistence`

```lean
PDEBase.Control.controlledODE_exists.{u_1} {n : ℕ} {V : Type u_1} [MetricSpace V] [CompactSpace V]
  [MeasurableSpace V] [BorelSpace V] {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
  {C : ℝ} {v : ℝ → V} (hb_cont : Continuous (Function.uncurry b))
  (hb_bound : ∀ (z : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z a‖ ≤ C)
  (hb_lip : ∀ (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (a : V), ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
  (hv : Measurable v) (x : EuclideanSpace ℝ (Fin n)) :
  ∃ y, ContinuousOn y (Set.Ici 0) ∧ ∀ (t : ℝ), 0 ≤ t → y t = x + ∫ (τ : ℝ) in 0..t, b (y τ) (v τ)
```

**Proof record:** [[Controlled-ODE-Existence-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
