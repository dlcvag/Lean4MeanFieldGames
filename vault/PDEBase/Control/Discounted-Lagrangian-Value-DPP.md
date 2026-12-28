---
type: "theorem"
title: "Dynamic programming principle for the discounted Lagrangian value function"
summary: "For lambda > 0 and L bounded below, an admissible velocity splits at any t >= 0 into its action on [0, t] plus exp(-lambda t) times the action of the shifted velocity, and u(x) is the infimum over admissible velocities of the integral on [0, t] plus exp(-lambda t) u(gamma(t))."
tags: ["pde", "control", "hamilton-jacobi", "calculus-of-variations", "project-lemma"]
aliases: []
lean: ["PDEBase.Control.discountedLagrangianAction_split", "PDEBase.Control.discountedLagrangianValue_le_segment", "PDEBase.Control.discountedLagrangianValue_dpp"]
challenge: "Challenges.PDEBase.Control.DiscountedLagrangianValue"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. Let $J$ be the discounted action and $u$ the value function of [[Discounted-Lagrangian-Value]] for the discount $\lambda$. For a velocity $\omega$ write $\gamma(s) = x + \int_0^s \omega$, the [[Velocity-Path|path]] from $x$.

1. (Splitting) For every $\lambda \in \mathbb{R}$, $t \ge 0$ and admissible $\omega$ from $x$, the shifted velocity $s \mapsto \omega(s + t)$ is admissible from $\gamma(t)$, and
$$
J(x, \omega) = \int_0^t e^{-\lambda s} L\bigl(\gamma(s), -\omega(s)\bigr)\, ds + e^{-\lambda t} J\bigl(\gamma(t), \omega(\cdot + t)\bigr).
$$
2. (Upper half) Let $\lambda > 0$ and $L \ge c_L$. For $t \ge 0$ and any velocity $\omega_1$ integrable on $[0, t]$ whose integrand $e^{-\lambda s} L(\gamma_1(s), -\omega_1(s))$ is integrable on $[0, t]$,
$$
u(x) \le \int_0^t e^{-\lambda s} L\bigl(\gamma_1(s), -\omega_1(s)\bigr)\, ds + e^{-\lambda t} u(\gamma_1(t)).
$$
3. (Dynamic programming principle) Let $\lambda > 0$ and $L \ge c_L$. For every $x$ and $t \ge 0$,
$$
u(x) = \inf \Bigl\{ \int_0^t e^{-\lambda s} L\bigl(\gamma(s), -\omega(s)\bigr)\, ds + e^{-\lambda t} u(\gamma(t)) \;:\; \omega \text{ admissible from } x \Bigr\}.
$$

## Why it matters

The dynamic programming principle is the step from the definition of $u$ to the equation $\lambda u + H(x, Du) = 0$ ([[Discounted-Lagrangian-Value-Viscosity-Solution]]) and to the Lipschitz bound ([[Discounted-Lagrangian-Value-Lipschitz]]).

## Proof idea

Part 1: the path of the shifted velocity from $\gamma(t)$ is $s \mapsto \gamma(s + t)$, so the change of variable $s \mapsto s + t$ on $(t, \infty)$ splits the integral at $t$, and the shifted integrand is integrable. Part 2: take a nearly optimal velocity from $\gamma_1(t)$ (it exists, since the actions are bounded below, [[Discounted-Lagrangian-Value-Bounds]]) and glue it after $\omega_1$ at time $t$; the glued velocity is admissible, and part 1 computes its action. Part 3: write $I$ for the infimum on the right. Part 1 together with $u(\gamma(t)) \le J(\gamma(t), \omega(\cdot + t))$ shows that $I \le J(x, \omega)$ for every admissible $\omega$, hence $I \le u(x)$. Part 2 applied to an admissible $\omega$ (its restriction to $[0, t]$ is integrable with integrable integrand) shows that $u(x)$ is at most each expression in $I$, hence $u(x) \le I$.

## Fidelity

1. Tran (2021), Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines 230–301. The book states it for the control problem of Section 2.1 ([[Discounted-Value-DPP]]); this is its Lagrangian form, for the control problem of Remark 2.19 (`chapter2-HJ.tex`, lines 670–685), which has control set $\mathbb{R}^n$, not compact, so the book's standing assumptions do not apply and it is not a case of that theorem.
2. Differences from the book:
   - The book states it for $t > 0$; the Lean allows $t \ge 0$, where it is trivial.
   - The infimum is over admissible velocities in the sense of [[Discounted-Lagrangian-Value]], not over the book's controls; and the discounted integrand is integrable on $(0, \infty)$ for them. For $L$ bounded below, $\lambda > 0$ and a discounted integrand that is measurable along every locally absolutely continuous path (as for continuous $L$, the book's case) this excludes only paths of infinite cost. Without measurability that fails: for a non-Lebesgue-measurable $A \subset (0, 1)$, $L(z, v) = 1_A(z)$, $\lambda = 1$, $x = 0$ and $\omega \equiv 1$ the integrand $e^{-s} 1_A(s)$ is bounded by an integrable function but has no integral, so the velocity is excluded without having infinite cost. The statements here are about the admissible velocities only and do not depend on this. This is a project lemma (tag `project-lemma`): the book proves the dynamic programming principle for compact controls, and this Lagrangian form is not printed.
   - Parts 1 and 2 are the two halves of the book's proof (lines 230–252 and 256–300) stated separately; the Lean needs the bound $L \ge c_L$ in parts 2 and 3 only.
3. Vacuity check: satisfiable, for example $L = 0$, $c_L = 0$, where $u = 0$ and both sides are $0$. Junk values: all integrals are over admissible velocities or over $[0, t]$ with integrable integrand; $u$ is a genuine infimum by [[Discounted-Lagrangian-Value-Bounds]].
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.6; for the reading of admissible paths see row 87.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedLagrangianValue`

**Lean:** `PDEBase.Control.discountedLagrangianAction_split`, in `PDEBase.Control.DiscountedLagrangianValue`

```lean
PDEBase.Control.discountedLagrangianAction_split {n : ℕ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
  {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) {ω : ℝ → EuclideanSpace ℝ (Fin n)}
  (hω : PDEBase.Control.DiscountedLagrangianAdmissible L lam x ω) :
  (PDEBase.Control.DiscountedLagrangianAdmissible L lam (PDEBase.Control.path x 0 ω t) fun s =>
      ω (s + t)) ∧
    PDEBase.Control.discountedLagrangianAction L lam x ω =
      (∫ (s : ℝ) in 0..t, Real.exp (-(lam * s)) * L (PDEBase.Control.path x 0 ω s) (-ω s)) +
        Real.exp (-(lam * t)) *
          PDEBase.Control.discountedLagrangianAction L lam (PDEBase.Control.path x 0 ω t) fun s =>
            ω (s + t)
```

**Proof record:** [[Discounted-Lagrangian-Value-DPP.proof]]

## Lean dependencies

- [[Discounted-Lagrangian-Value]]
- [[Velocity-Path]]
<!-- generated:end -->
