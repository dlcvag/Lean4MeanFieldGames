---
type: "theorem"
title: "Nonnegativity of the separated Lasry–Lions Hamiltonian term"
summary: "Convexity of the Hamiltonian in momentum and nonnegativity of the densities imply nonnegativity of the separated Lasry–Lions cross-term."
tags: ["mfg", "uniqueness", "monotonicity", "convexity"]
aliases: []
lean: ["MFG.Uniqueness.bregman_lasryLions_nonneg"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMonotone"
sources: ["GPV", "FeGoTa21"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$. Assume that for all $x, p, q \in \mathbb{R}^d$,
$$
0 \le H_0(x, q) - H_0(x, p) - \sum_{i=1}^d (D_p H_0(x, p))_i (q_i - p_i).
$$
Then for all $x, p_1, p_2 \in \mathbb{R}^d$ and all $m_1, m_2 \in \mathbb{R}$ with $m_1 \ge 0$ and $m_2 \ge 0$,
$$
0 \le \bigl(-H_0(x, p_1) + H_0(x, p_2)\bigr)(m_1 - m_2)
+ \sum_{i=1}^d \bigl(m_1 (D_p H_0(x, p_1))_i - m_2 (D_p H_0(x, p_2))_i\bigr)(p_{1,i} - p_{2,i}).
$$

## Why it matters

This pointwise sign estimate is the Hamiltonian half of the Lasry–Lions uniqueness argument for both stationary and time-dependent separated mean-field game systems.

## Proof idea

Apply [[Bregman-Lasry-Lions-Identity]] to rewrite the right-hand side as a sum of two nonnegative products.

## Fidelity

Sources: generalizes Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, equation (1.24), printed p. 13; Ferreira, Gomes, and Tada (2021), Proposition 5.4.

Convexity of $H_0(x, \cdot)$ is encoded directly by the first-order supporting-hyperplane inequality with respect to the supplied vector field $D_p H_0(x, \cdot)$, without assuming differentiability of $H_0$. Vacuity check: no `fderiv`, integral, or division occurs; the hypotheses are satisfiable (for example, $H_0(x, p) = \frac{1}{2}|p|^2$ with $D_p H_0(x, p) = p$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMonotone`

**Lean:** `MFG.Uniqueness.bregman_lasryLions_nonneg`, in `MFG.Uniqueness.LasryLionsMonotone`

```lean
MFG.Uniqueness.bregman_lasryLions_nonneg {d : ℕ}
  (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hconv :
    ∀ (x p q : EuclideanSpace ℝ (Fin d)),
      0 ≤ H₀ x q - H₀ x p - ∑ i, (DpH₀ x p).ofLp i * (q.ofLp i - p.ofLp i))
  (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
  0 ≤
    (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
      ∑ i, (m₁ * (DpH₀ x p₁).ofLp i - m₂ * (DpH₀ x p₂).ofLp i) * (p₁.ofLp i - p₂.ofLp i)
```

**Proof record:** [[Bregman-Lasry-Lions-Nonnegativity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
