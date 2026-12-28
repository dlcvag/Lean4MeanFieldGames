---
type: "theorem"
title: "Completion of squares for the quadratic Hamiltonian"
summary: "½|a|² + p·a = -½|p|² + ½|a+p|², so the minimum over a is -½|p|², attained only at a = -p."
tags: ["mfg", "linear-quadratic", "hamilton-jacobi", "project-lemma"]
aliases: ["Optimal feedback a = -p"]
lean: ["MFG.LinearQuadratic.hamiltonian_completion_of_squares"]
challenge: "Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $p\in\mathbb R^d$ (Euclidean space). For all $a\in\mathbb R^d$,
$$
\tfrac12\|a\|^2+\langle p,a\rangle=-\tfrac12\|p\|^2+\tfrac12\|a+p\|^2 .
$$
Hence $-\tfrac12\|p\|^2\le\tfrac12\|a\|^2+\langle p,a\rangle$ for all $a$, and equality holds if and only if $a=-p$.

## Why it matters

The minimum over controls $a$ of $\tfrac12\|a\|^2+\langle p,a\rangle$ with $p=\nabla_xV$ is the quadratic Hamiltonian of a linear-quadratic control problem, of the same shape as the term $\tfrac12\|\nabla_xV\|^2$ in the Hamilton-Jacobi equation of [[Quadratic-HJB-Ansatz-Coefficient-ODEs]]; the minimizer $a=-p$ is the optimal feedback. The identity is also the step of a verification theorem that bounds the cost of any other control from below by completing the square.

## Proof idea

Expand $\|a+p\|^2=\|a\|^2+2\langle a,p\rangle+\|p\|^2$. The bound follows from $\|a+p\|^2\ge0$, and equality holds iff $\|a+p\|=0$.

## Fidelity

No printed source states it: it is a project lemma, the elementary completion of squares in an inner-product space (here `EuclideanSpace ℝ (Fin d)`, for every $d$ including $0$). The statement is exactly the identity, the lower bound, and the characterization of the equality case; nothing is assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz`

**Lean:** `MFG.LinearQuadratic.hamiltonian_completion_of_squares`, in `MFG.LinearQuadratic.QuadraticHJBAnsatz`

```lean
MFG.LinearQuadratic.hamiltonian_completion_of_squares {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
  (∀ (a : EuclideanSpace ℝ (Fin d)),
      1 / 2 * ‖a‖ ^ 2 + inner ℝ p a = -(1 / 2 * ‖p‖ ^ 2) + 1 / 2 * ‖a + p‖ ^ 2) ∧
    (∀ (a : EuclideanSpace ℝ (Fin d)), -(1 / 2 * ‖p‖ ^ 2) ≤ 1 / 2 * ‖a‖ ^ 2 + inner ℝ p a) ∧
      ∀ (a : EuclideanSpace ℝ (Fin d)), 1 / 2 * ‖a‖ ^ 2 + inner ℝ p a = -(1 / 2 * ‖p‖ ^ 2) ↔ a = -p
```

**Proof record:** [[Hamiltonian-Completion-Of-Squares.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
