---
type: "theorem"
title: "A Lipschitz Hamiltonian as a sup-inf of affine functions on a ball"
summary: "If H(x, p) is C-Lipschitz in p, then for |p| <= R, H(x, p) is the supremum over a in the closed ball of radius R of the infimum over b in the closed unit ball of H(x, a) + C (p - a) . b."
tags: ["pde", "hamilton-jacobi", "differential-games"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lipschitz_hamiltonian_eq_max_min"]
challenge: "Challenges.PDEBase.HamiltonJacobi.IsaacsHamiltonians"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $C \ge 0$ and $R \ge 0$, and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy $\lvert H(x, p) - H(x, q) \rvert \le C \lvert p - q \rvert$ for all $x, p, q$. Then for every $x \in \mathbb{R}^n$ and every $p$ with $\lvert p \rvert \le R$,
$$
H(x, p) = \sup_{\lvert a \rvert \le R} \ \inf_{\lvert b \rvert \le 1} \ \bigl( H(x, a) + C (p - a) \cdot b \bigr).
$$
The inner infimum is over a nonempty set bounded below by $H(x, a) - C \lvert p - a \rvert$ and equals it, and the outer supremum is over a nonempty set bounded above by $H(x, p)$, so both are genuine.

## Why it matters

It writes a Lipschitz Hamiltonian, convex or not, as the lower Hamiltonian of a game with $A = \bar B(0, R)$, $B = \bar B(0, 1)$, $f(x, a, b) = C b$ and $h(x, a, b) = H(x, a) - C a \cdot b$, at least for $\lvert p \rvert \le R$. This is the step behind the representation of solutions as lower values of games ([[Terminal-Solution-Game-Representation]], [[Initial-Solution-Game-Representation]]).

## Proof idea

$\inf_{\lvert b \rvert \le 1} (p - a) \cdot b = -\lvert p - a \rvert$, so the right side is $\sup_{\lvert a \rvert \le R} (H(x, a) - C \lvert p - a \rvert)$. Each term is at most $H(x, p)$ by the Lipschitz bound, and $a = p$ gives $H(x, p)$.

## Fidelity

1. Tran (2021), Lemma 3.10, label `lem:H-max-min`, `chapter3-HJ.tex`, lines 548–556; proof lines 558–567.
2. Differences from the book:
   - The book assumes all of (3.20) (lines 532–539): $\lvert H(x, 0) \rvert \le C$, joint Lipschitz continuity in $(x, p)$ and coercivity. Only the Lipschitz bound in $p$ is used, and only it is assumed here, which is more general. The book takes $R > 0$; here $R \ge 0$.
   - **Max and min.** The book writes $\max_{a \in A} \min_{b \in B}$. The statement here has a supremum and an infimum. Both are attained (the supremum at $a = p$, the infimum at $b = -(p - a)/\lvert p - a \rvert$, or any $b$ when $a = p$), but the Lean statement does not say so: in that respect it proves less than the book, and the attainment is the elementary remark above.
3. Vacuity check: satisfiable, for example by $H(x, p) = \lvert p \rvert$ with $C = 1$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 3.10.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.IsaacsHamiltonians`

**Lean:** `PDEBase.HamiltonJacobi.lipschitz_hamiltonian_eq_max_min`, in `PDEBase.HamiltonJacobi.IsaacsHamiltonians`

```lean
PDEBase.HamiltonJacobi.lipschitz_hamiltonian_eq_max_min {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hLip : ∀ (x p q : EuclideanSpace ℝ (Fin n)), |H x p - H x q| ≤ C * ‖p - q‖)
  (x : EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.closedBall 0 R) :
  H x p = ⨆ a, ⨅ b, H x ↑a + C * inner ℝ (p - ↑a) ↑b
```

**Proof record:** [[Lipschitz-Hamiltonian-Max-Min.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
