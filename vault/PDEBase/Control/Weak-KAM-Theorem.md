---
type: "theorem"
title: "The weak KAM theorem (Fathi)"
summary: "For a periodic Tonelli Lagrangian there are a continuous periodic function v and a constant c with T_t v + ct = v for all t >= 0 (Tran, Theorem 7.5); the constant is the effective Hamiltonian at 0."
tags: ["pde", "hamilton-jacobi", "weak-kam", "homogenization", "optimal-control"]
aliases: ["Theorem 7.5 of Tran", "Fathi's weak KAM theorem", "backward weak KAM solution"]
lean: ["PDEBase.Control.exists_weakKAM_solution"]
challenge: "Challenges.PDEBase.Control.WeakKAM"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, and let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$. There exist a continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] function $v : \mathbb{R}^n \to \mathbb{R}$ and a real number $c$ such that, for the [[Lax-Oleinik-Semigroup]] $T_t^-$ of $L$,
$$
T_t^- v + c\, t = v \qquad \text{for all } t \ge 0 .
$$

## Why it matters

Such a $v$ is a backward weak KAM solution. It is the starting point of Chapter 7 of the book: its backward characteristics ([[Backward-Characteristics]]) are the calibrated curves along which it is differentiable ([[Backward-Characteristic-Differentiability]]), and they lead to the Aubry and Mather sets.

## Proof idea

Take a continuous periodic solution $v$ of the cell problem $H(x, Dv) = \overline{H}(0)$, which exists by [[Cell-Problem-Existence]] since the Hamiltonian of a periodic Tonelli Lagrangian is periodic and coercive, and put $c = \overline{H}(0)$. Then $T_t^- v + c t = v$ by [[Lax-Oleinik-Cell-Solution]]. Fathi's own proof finds a fixed point of the semigroup by a compactness argument ([[Lax-Oleinik-Semigroup-Properties]]); the book derives the theorem from the cell problem, and so does the library.

## Fidelity

1. Tran (2021), Theorem 7.5, label `thm: weak KAM theorem`, `chapter-weakkam.tex`, lines 196–214, with its proof at lines 207–214.
2. Differences from the book:
   - The book assumes `eq: H weak KAM` of $H$ and derives conditions on $L$; the library assumes the corresponding conditions of $L$ ([[Periodic-Tonelli-Lagrangian]]) and takes the Hamiltonian of [[Tonelli-Legendre-Hamiltonian]].
   - The book's $v_- \in C(\mathbb{T}^n)$ is a continuous $\mathbb{Z}^n$-periodic function on $\mathbb{R}^n$, and the infimum in $T_t^-$ is over curves in $\mathbb{R}^n$ ([[Lax-Oleinik-Semigroup]]).
   - The statement leaves $c$ existential, as the book's statement does. The proof gives $c = \overline{H}(0)$ ([[Effective-Hamiltonian]]), and the Lean proof uses that value, but the target states only that some $c$ exists.
3. Vacuity check: the conclusion is not trivial, since for a non-constant $v$ it asks that the infimum over curves defining $T_t^- v$ equal $v - ct$ exactly; and it is not satisfied by arbitrary $(v, c)$: for $L(x, v) = \frac12 \lvert v \rvert^2$ with $v = 0$ it needs $c = 0$. The infimum is real-valued (the admissible class is nonempty and the action is bounded below for a Tonelli Lagrangian), so no junk value enters.
4. Misprints: none. The proof's "$v = v(x, 0)$" is read as the cell solution $v(x)$; this is notation and changes nothing, so it is not entered in `paper_registry/misprints/Tran2021.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.WeakKAM`

**Lean:** `PDEBase.Control.exists_weakKAM_solution`, in `PDEBase.Control.WeakKAM`

```lean
PDEBase.Control.exists_weakKAM_solution {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) :
  ∃ v c,
    Continuous v ∧
      AnalysisBase.Domains.IsPeriodic v ∧
        ∀ (t : ℝ),
          0 ≤ t →
            ∀ (x : EuclideanSpace ℝ (Fin n)),
              PDEBase.Control.laxOleinikSemigroup L t v x + c * t = v x
```

**Proof record:** [[Weak-KAM-Theorem.proof]]

## Lean dependencies

- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
