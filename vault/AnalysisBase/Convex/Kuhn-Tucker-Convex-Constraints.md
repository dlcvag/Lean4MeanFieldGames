---
type: "theorem"
title: "Kuhn–Tucker theorem for convex inequality constraints"
summary: "Under Slater's condition, a point solves a finitely constrained convex program if and only if it is feasible and minimizes a nonnegative-multiplier Lagrangian with complementary slackness."
tags: ["analysis", "convex-analysis", "duality", "kuhn-tucker"]
aliases: []
lean: ["AnalysisBase.Convex.kuhn_tucker"]
challenge: "Challenges.AnalysisBase.Convex.ConeConstraints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a real normed space, let $m \ge 0$ be an integer, let $A \subseteq V$ be convex, and let $J : V \to \mathbb{R}$ and $B_1, \dots, B_m : V \to \mathbb{R}$ be convex functions on $A$.
Assume Slater's condition: there exists $u_0 \in A$ such that $B_i(u_0) < 0$ for all $i \in \{1, \dots, m\}$.
Then for any $\bar{u} \in A$, the following are equivalent:
- $B_i(\bar{u}) \le 0$ for all $i$, and $J(\bar{u}) \le J(u)$ for every $u \in A$ satisfying $B_i(u) \le 0$ for all $i$;
- there exist multipliers $\lambda_1, \dots, \lambda_m \in \mathbb{R}$ such that $\lambda_i \ge 0$, $B_i(\bar{u}) \le 0$, and $\lambda_i B_i(\bar{u}) = 0$ for all $i$, and
$$
J(\bar{u}) + \sum_{i=1}^m \lambda_i B_i(\bar{u}) \le J(u) + \sum_{i=1}^m \lambda_i B_i(u) \qquad \text{for all } u \in A.
$$

## Why it matters

The Kuhn–Tucker theorem gives necessary and sufficient first-order optimality conditions for convex programs with finitely many inequality constraints, linking constrained minimization to unconstrained Lagrangian minimization on $A$ with nonnegative multipliers.

## Proof idea

For the forward implication, apply [[Cone-Slater-Stability]] with the nonnegative orthant $K = [0, \infty)^m \subseteq \mathbb{R}^m$ and $B_{\mathrm{vec}}(u) = (B_i(u))_i$; the subgradient $p^* \in \partial h(0)$ yields $\bar{q} = -p^* \in K^*$, whose coordinate evaluations $\lambda_i := \bar{q}(e_i) \ge 0$ give Lagrangian optimality and $\sum_i \lambda_i B_i(\bar{u}) = 0$, hence $\lambda_i B_i(\bar{u}) = 0$ for each $i$ since every term is nonpositive. The converse is immediate: for any feasible $u \in A$, $\sum_i \lambda_i B_i(u) \le 0 = \sum_i \lambda_i B_i(\bar{u})$, so $J(\bar{u}) \le J(u)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §5, Theorem III.5.2 (*Kuhn–Tucker Theorem*), printed p. 69 (eqs. (5.33)–(5.37)) and footnote (1) on printed p. 68.

Lean generalizes the domain from $V = \mathbb{R}^n$ to any real normed space $V$ (including $m = 0$), uses nonnegative multipliers $\lambda_i = -\bar{p}_i \ge 0$ per footnote (1) on p. 68 (also correcting the printed `∀ p ≥ 0` typo in (5.36)), and includes explicit primal feasibility `∀ i, B i u_bar ≤ 0` on the right-hand side of the equivalence (necessary when the saddle condition (5.36) is expanded into complementary slackness $\lambda_i B_i(\bar{u}) = 0$, since otherwise an infeasible unconstrained minimizer with $\lambda = 0$ would satisfy the right-hand side).

Vacuity check: all quantities are real-valued with no division, integrals, or `fderiv`; the `↔` holds non-vacuously at every $\bar{u} \in A$. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConeConstraints`

**Lean:** `AnalysisBase.Convex.kuhn_tucker`, in `AnalysisBase.Convex.ConeConstraints`

```lean
AnalysisBase.Convex.kuhn_tucker.{u_1} {V : Type u_1} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m : ℕ} {A : Set V} (hA_conv : Convex ℝ A) (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
  (B : Fin m → V → ℝ) (hB_conv : ∀ (i : Fin m), ConvexOn ℝ A (B i))
  (hslater : ∃ u₀ ∈ A, ∀ (i : Fin m), B i u₀ < 0) {u_bar : V} (hu_bar : u_bar ∈ A) :
  ((∀ (i : Fin m), B i u_bar ≤ 0) ∧ ∀ u ∈ A, (∀ (i : Fin m), B i u ≤ 0) → J u_bar ≤ J u) ↔
    ∃ lam,
      (∀ (i : Fin m), 0 ≤ lam i) ∧
        (∀ (i : Fin m), B i u_bar ≤ 0) ∧
          (∀ (i : Fin m), lam i * B i u_bar = 0) ∧
            ∀ u ∈ A, J u_bar + ∑ i, lam i * B i u_bar ≤ J u + ∑ i, lam i * B i u
```

**Proof record:** [[Kuhn-Tucker-Convex-Constraints.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
