---
type: "theorem"
title: "Effective Hamiltonian for a potential depending on one variable: splitting formula and no flat part"
summary: "For V(y_1, y_2) = V_0(y_1), Hbar(p_1, p_2) = Kbar(p_1) + p_2^2/2, so Hbar has no flat part at its minimum; and the trapping hypothesis of Theorem 4.23 fails when V_0(1/2) = 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_fst", "PDEBase.HamiltonJacobi.not_hasFlatPartAtMin_half_sq_sub_fst", "PDEBase.HamiltonJacobi.not_trap_half_sq_sub_fst"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts"
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---
## Statement

Let $V_0 : \mathbb{R} \to \mathbb{R}$, and assume that $K(y_1, p_1) = \frac12 \lvert p_1 \rvert^2 - V_0(y_1)$ on $\mathbb{R} \times \mathbb{R}$ and $H(y, p) = \frac12 \lvert p \rvert^2 - V_0(y_1)$ on $\mathbb{R}^2 \times \mathbb{R}^2$ are [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonians]], with [[Effective-Hamiltonian|effective Hamiltonians]] $\overline{K}$ and $\overline{H}$.

1. $\overline{H}(p_1, p_2) = \overline{K}(p_1) + \frac12 p_2^2$ for all $(p_1, p_2)$.
2. If $V_0$ is continuous, $V_0 \ge 0$ and $V_0(t_0) = 0$ for some $t_0$, then $\overline{H}$ has no [[Flat-Part-At-Minimum|flat part at its minimum]].
3. If $V_0(1/2) = 0$, the trapping hypothesis of [[Effective-Hamiltonian-Flat-Part]] fails for $V(y) = V_0(y_1)$: the zero $(1/2, 0)$ of $V$ in $[0, 1]^2$ is not in $(0, 1)^2$.

## Why it matters

It shows that the trapping hypothesis of Theorem 4.23 cannot simply be dropped: a potential whose wells form lines, not points, gives an $\overline{H}$ that is strictly convex in the direction of the lines.

## Proof idea

For item 1, a periodic solution $w$ of the one-dimensional cell problem at $p_1$ lifts to $v(y) = w(y_1)$, which solves the two-dimensional cell problem at $(p_1, p_2)$ with constant $\overline{K}(p_1) + \frac12 p_2^2$, since sub- and superdifferentials of $v$ have second component $0$; uniqueness of the cell constant gives the formula. For item 2, $\overline{K} \ge 0 = \overline{H}(0)$ and $\overline{H}(0, p_2) = \overline{K}(0) + \frac12 p_2^2 > 0$ for $p_2 \ne 0$, so no ball around a minimum point consists of minimum points. Item 3 is a direct check.

## Fidelity

Tran (2021), Example 4.25, `chapter-periodic.tex`, lines 1348–1366. Differences: the book takes $\tilde V$ with $\{\tilde V = 0\} = \{1/2\}$ in a cell and writes "it is clear" for the formula; here the formula holds for any $V_0$ for which both Hamiltonians are periodic and coercive, and the absence of a flat part for any continuous $V_0 \ge 0$ with a zero, which is more general. The name $V_0$ replaces $\tilde V$. Item 3 records the book's remark that the example does not satisfy the hypothesis of Theorem 4.23.

Vacuity check: the hypotheses can be met ($V_0(t) = 1 - \cos(2\pi t)$ shifted to vanish at $1/2$). No junk value occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_fst`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_fst {V₀ : ℝ → ℝ}
  (hK :
    PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => 1 / 2 * ‖p‖ ^ 2 - V₀ (y.ofLp 0))
  (hH :
    PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => 1 / 2 * ‖p‖ ^ 2 - V₀ (y.ofLp 0))
  (p : EuclideanSpace ℝ (Fin 2)) :
  PDEBase.HamiltonJacobi.effectiveHamiltonian hH p =
    PDEBase.HamiltonJacobi.effectiveHamiltonian hK (EuclideanSpace.single 0 (p.ofLp 0)) +
      1 / 2 * p.ofLp 1 ^ 2
```

**Proof record:** [[Effective-Hamiltonian-Split-No-Flat-Part.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Flat-Part-At-Minimum]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->
