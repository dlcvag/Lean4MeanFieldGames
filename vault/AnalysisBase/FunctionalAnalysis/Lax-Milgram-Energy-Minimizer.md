---
type: "theorem"
title: "Symmetric Lax–Milgram energy minimization"
summary: "For a continuous coercive symmetric bilinear form on a real Hilbert space, the unique Lax–Milgram solution is equivalently the unique minimizer of the associated quadratic energy."
tags: ["analysis", "functional-analysis", "hilbert-space", "variational-methods"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real Hilbert space, let $a : H \times H \to \mathbb{R}$ be a continuous coercive symmetric bilinear form, and let $\varphi \in H'$. Then there exists a unique $u \in H$ such that
$$
a(u, v) = \varphi(v) \qquad \text{for all } v \in H.
$$
Moreover, an element $u \in H$ satisfies $a(u, v) = \varphi(v)$ for all $v \in H$ if and only if
$$
\frac{1}{2} a(u, u) - \varphi(u) \le \frac{1}{2} a(v, v) - \varphi(v) \qquad \text{for all } v \in H.
$$

## Why it matters

This variational principle connects weak formulations of symmetric elliptic PDEs with minimization of strictly convex quadratic energy functionals.

## Proof idea

Existence and uniqueness of $u_0$ follow from Mathlib's Lax–Milgram equivalence (`IsCoercive.continuousLinearEquivOfBilin`) applied to the Riesz representative of $\varphi$. Using symmetry of $a$ and the equation $a(u_0, w) = \varphi(w)$, expanding the energy difference gives
$$
\left(\frac{1}{2} a(v, v) - \varphi(v)\right) - \left(\frac{1}{2} a(u_0, u_0) - \varphi(u_0)\right) = \frac{1}{2} a(v - u_0, v - u_0),
$$
which is nonnegative by coercivity and vanishes only when $v = u_0$.

## Fidelity

This is Brezis (2011), Corollary 5.8, printed p. 140, in the symmetric case (the non-symmetric part of Corollary 5.8 is already covered by Mathlib's `IsCoercive.continuousLinearEquivOfBilin` and `AnalysisBase.Monotone.existsUnique_stampacchia`). Coercivity is expressed with Mathlib's `IsCoercive a` and the linear functional as `φ : StrongDual ℝ H`, matching `AnalysisBase.Monotone.existsUnique_stampacchia`.

Vacuity check: any real Hilbert space $H$ with `a` the inner product (`IsCoercive` with constant $1$) and any continuous linear functional `φ` satisfies all hypotheses; no partial operations (`fderiv`, integrals, or division by zero) appear in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertProjection`

**Lean:** `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer`, in `AnalysisBase.FunctionalAnalysis.HilbertProjection`

```lean
AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a : H →L[ℝ] H →L[ℝ] ℝ}
  (ha : IsCoercive a) (hsym : ∀ (u v : H), (a u) v = (a v) u) (φ : StrongDual ℝ H) :
  (∃! u, ∀ (v : H), (a u) v = φ v) ∧
    ∀ (u : H), (∀ (v : H), (a u) v = φ v) ↔ ∀ (v : H), 1 / 2 * (a u) u - φ u ≤ 1 / 2 * (a v) v - φ v
```

**Proof record:** [[Lax-Milgram-Energy-Minimizer.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
