---
type: "theorem"
title: "Bregman–Lasry–Lions algebraic identity"
summary: "The separated Lasry–Lions Hamiltonian cross-term equals the density-weighted sum of the two first-order Bregman remainders."
tags: ["mfg", "uniqueness", "monotonicity"]
aliases: []
lean: ["MFG.Uniqueness.bregman_lasryLions_identity"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMonotone"
sources: ["GPV", "FeGoTa21"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, and let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$. Then for all $x, p_1, p_2 \in \mathbb{R}^d$ and all $m_1, m_2 \in \mathbb{R}$,
$$
\begin{aligned}
&\bigl(-H_0(x, p_1) + H_0(x, p_2)\bigr)(m_1 - m_2)
+ \sum_{i=1}^d \bigl(m_1 (D_p H_0(x, p_1))_i - m_2 (D_p H_0(x, p_2))_i\bigr)(p_{1,i} - p_{2,i}) \\
&\quad = m_1 \Bigl(H_0(x, p_2) - H_0(x, p_1) - \sum_{i=1}^d (D_p H_0(x, p_1))_i (p_{2,i} - p_{1,i})\Bigr) \\
&\qquad + m_2 \Bigl(H_0(x, p_1) - H_0(x, p_2) - \sum_{i=1}^d (D_p H_0(x, p_2))_i (p_{1,i} - p_{2,i})\Bigr).
\end{aligned}
$$

## Why it matters

It reduces the separated Lasry–Lions Hamiltonian pairing to a density-weighted sum of Bregman divergences, directly giving both nonnegativity under convexity and strict positivity under strict convexity.

## Proof idea

Expand the products and distribute $m_1$ and $m_2$ into the coordinate sums, rewriting $(p_{1,i} - p_{2,i}) = -(p_{2,i} - p_{1,i})$ in the first sum; both sides agree term by term.

## Fidelity

Sources: generalizes Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, equation (1.24), printed p. 13 (from the quadratic Hamiltonian $H_0(p) = \frac{1}{2} |p|^2$ to an arbitrary pair $(H_0, D_p H_0)$); Ferreira, Gomes, and Tada (2021), Proposition 5.4.

The Lean statement is a pure algebraic identity requiring no differentiability, convexity, or sign assumptions on $H_0$, $D_p H_0$, $m_1$, or $m_2$. Vacuity check: no `fderiv`, integral, division, or restrictive hypotheses appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMonotone`

**Lean:** `MFG.Uniqueness.bregman_lasryLions_identity`, in `MFG.Uniqueness.LasryLionsMonotone`

```lean
MFG.Uniqueness.bregman_lasryLions_identity {d : ℕ}
  (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ) :
  (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
      ∑ i, (m₁ * (DpH₀ x p₁).ofLp i - m₂ * (DpH₀ x p₂).ofLp i) * (p₁.ofLp i - p₂.ofLp i) =
    m₁ * (H₀ x p₂ - H₀ x p₁ - ∑ i, (DpH₀ x p₁).ofLp i * (p₂.ofLp i - p₁.ofLp i)) +
      m₂ * (H₀ x p₁ - H₀ x p₂ - ∑ i, (DpH₀ x p₂).ofLp i * (p₁.ofLp i - p₂.ofLp i))
```

**Proof record:** [[Bregman-Lasry-Lions-Identity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
