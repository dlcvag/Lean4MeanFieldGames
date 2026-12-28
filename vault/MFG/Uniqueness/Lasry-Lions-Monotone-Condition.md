---
type: "definition"
title: "Lasry–Lions monotonicity condition"
summary: "Pointwise Lasry–Lions inequality, at every point and positive density, for a Hamiltonian paired with an arbitrary supplied drift field."
tags: ["mfg", "uniqueness", "monotonicity"]
aliases: []
lean: ["MFG.Uniqueness.IsLasryLionsMonotone"]
sources: ["ferreiraSolvingMeanFieldGames2025", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number, where $\mathbb{R}^d$ carries its Euclidean structure. Let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be any function, and let $D_p H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be any vector field, supplied separately: the definition does not require $D_p H$ to be the gradient of $H$ in $p$, nor $H$ to be differentiable. The pair $(H, D_p H)$ satisfies the pointwise Lasry–Lions monotonicity condition if for every $x \in \mathbb{R}^d$, all $p_1, p_2 \in \mathbb{R}^d$ and all real $m_1 > 0$, $m_2 > 0$,
$$
\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2)
+ \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0,
$$
where $\cdot$ is the Euclidean dot product. Values at $m \le 0$ play no role.

The condition is not, by itself, the sources' monotonicity assumption, even when $D_p H$ is the actual gradient of $H$ in $p$ and $H$ is periodic in $x$. Three things separate them: it is required at every $x$ rather than almost every $x$, which is stronger (a restriction this project makes for classical uniqueness theorems); it asks nothing of the regularity of $H$ or $D_p H$, whereas both sources assume them continuous in $(p, m)$ for almost every $x$; and it omits the density $m = 0$, which one source includes. So FGU's assumption is the inequality above with $D_p H = \partial_p H$, for almost every $x$, together with FGU's standing measurability of $H$ and continuity of $H$ and $D_p H$ in $(p, m)$; GU's adds a time variable and $m = 0$. See Fidelity.

Even for a field $D_p H$ unrelated to $H$, the condition constrains $H$: taking $p_1 = p_2$ makes the momentum term vanish and leaves $\bigl(H(x, p, m_2) - H(x, p, m_1)\bigr)(m_1 - m_2) \ge 0$, so $m \mapsto H(x, p, m)$ is nonincreasing on $(0, \infty)$ for every $x$ and $p$, whatever $D_p H$ is. What the condition does not do, when $D_p H$ is unrelated to $H$, is make $D_p H$ a gradient of $H$ or make $H$ convex in $p$.

## Why it matters

It is the structural hypothesis behind uniqueness for non-separated mean-field game systems in this chapter, where $D_p H$ enters as the drift of the Fokker–Planck equation. With $D_p H$ the true momentum gradient, it combines convexity of $H$ in $p$ with monotonicity in the density. For any supplied field it yields that $H$ is nonincreasing in $m$ ([[Lasry-Lions-Antitone-In-Density]]) and that $p \mapsto D_p H(x, p, m)$ is a monotone map ([[Lasry-Lions-Momentum-Gradient-Monotone]]); the latter gives convexity of $H$ in $p$ only when $D_p H$ is its gradient.

## Behaviour

The Lean theorems `lasryLions_antitone_in_m` and `lasryLions_dpH_monotone_in_p` derive the two consequences above from the condition, taking $p_1 = p_2$ and $m_1 = m_2$ respectively. There is no Lean example of a pair satisfying it.

Vacuity check: the definition involves no derivative, integral or division, so no Lean convention changes its meaning, and it is satisfiable. For $H(x, p, m) = \tfrac12 |p|^2 - m$ with its true gradient $D_p H(x, p, m) = p$, the left-hand side equals $(m_1 - m_2)^2 + \tfrac12 (m_1 + m_2) |p_1 - p_2|^2 \ge 0$, by direct computation (not a Lean example). It is not equivalent to the sources' assumption, for three separate reasons.

- *The field need not be the gradient.* In dimension one take $H = 0$ and $D_p H(x, p, m) = p/m$ for $m > 0$ (any value for $m \le 0$). Then $m\, D_p H = p$ and the left-hand side is $(p_1 - p_2)^2 \ge 0$, so the pair satisfies the condition, though $D_p H$ is not the derivative of $H$, which is $0$.
- *Every $x$ is stronger than almost every $x$.* Take $D_p H = 0$, which is the true gradient, and $H(x, p, m) = m$ for $x \in \mathbb{Z}^d$, $H(x, p, m) = -m$ otherwise. This $H$ is periodic, measurable, and continuous in $(p, m)$ for each $x$. Off the null set $\mathbb{Z}^d$ the left-hand side is $(m_1 - m_2)^2 \ge 0$, so $H$ satisfies the sources' a.e. assumption; at $x = 0$, $m_1 = 2$, $m_2 = 1$ it is $-1$, so the pointwise condition fails. In particular the condition is not invariant under changing $H$ on a null set of $x$. (This example needs $d \ge 1$: for $d = 0$ the lattice is the whole one-point space.)
- *No regularity is required.* In dimension one take $D_p H = 0$ and $H(x, p, m) = 0$ for $m \le 1$, $H(x, p, m) = -1$ for $m > 1$. This $H$ is independent of $x$ and $p$, so it is periodic and $D_p H$ is its true gradient in $p$, and it is nonincreasing in $m$, so the left-hand side, $\bigl(H(m_2) - H(m_1)\bigr)(m_1 - m_2)$, is nonnegative at every $x$. But $H$ is discontinuous in $m$ at $m = 1$, so it violates the sources' standing continuity in $(p, m)$. The condition also says nothing about $m = 0$: with $D_p H = 0$, $H = -m$ for $m > 0$ and $H = -100$ at $m = 0$, it holds, while the inequality at $m_1 = 1$, $m_2 = 0$ would be $-99$.

## Fidelity

Sources: Ferreira–Gomes–Üçer, Assumption `onH.monotone`, inequality `hmon`; in the local copy `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.pdf` (a review manuscript) it is Assumption 2.2, equation (2.1), printed p. 5. Gomes–Üçer (2026), Assumption 1 (Monotonicity of the Hamiltonian), equation (2.1), printed p. 5 of the local `literature/papers/GomesUcer2026/main.pdf`; the arXiv source has the same assumption.

Differences from the sources:

- **Gradient.** In both sources $D_p H$ is the gradient of $H$ in $p$. Here $D_p H$ is an arbitrary supplied field and the condition is on the pair; see the first counterexample. The condition still forces $H$ to be nonincreasing in positive density, whatever $D_p H$ is, but it does not make $D_p H$ a gradient or $H$ convex in $p$.
- **Regularity.** FGU's standing hypothesis (H1) makes $H$ measurable and $H$ and $D_p H$ continuous in $(p, m)$ for a.e. $x$, and GU's Problem 1 (p. 1 of the local copy) assumes the same for a.e. $(t, x)$. The condition here asks for no measurability or continuity at all, so even with the true gradient, periodicity and every $x$ it is weaker than the sources' assumption in this respect; see the third counterexample. A theorem that uses this definition must assume the regularity it needs separately.
- **Every point.** The sources require the inequality for almost every $x \in \mathbb{T}^d$ (FGU) or almost every $(t, x) \in (0, T) \times \mathbb{T}^d$ (GU). Here it is required at every $x \in \mathbb{R}^d$, which is stronger; see the second counterexample. For an $H$ periodic in $x$, every $x \in \mathbb{R}^d$ is the same as every point of the torus. This is a deliberate restriction for the chapter's classical uniqueness theorems, where $H$ is continuous.
- **Densities.** FGU takes $m_1, m_2 > 0$, as here. GU takes $m_1, m_2 \ge 0$; the condition here omits $m = 0$ and so is weaker there, an omission that continuity in $m$ removes.
- **Time.** GU's Hamiltonian depends on $t$; this definition has no time variable, and corresponds to GU's condition for an $H$ independent of $t$ (or at one fixed $t$).

In Lean the dot product is written as the coordinate sum $\sum_{i} (\cdot)_i (p_{1,i} - p_{2,i})$. The definition is in `MFG.Spec.Uniqueness.Basic`. Its docstring cites FGU Assumption 2.2, eq. (2.1), p. 5, and GU Assumption 1, eq. (2.1), p. 5, matching the local copies; those references were corrected on 5 December 2026 (`docs/SPEC_CHANGES.md`, entry on `lean/MFG/Spec/FiniteState/Basic.lean` and `lean/MFG/Spec/Uniqueness/Basic.lean`, docstrings only).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Uniqueness.IsLasryLionsMonotone`, in `MFG.Spec.Uniqueness.Basic`

```lean
MFG.Uniqueness.IsLasryLionsMonotone {d : ℕ}
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
