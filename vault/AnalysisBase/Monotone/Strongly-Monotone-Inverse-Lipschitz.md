---
type: "theorem"
title: "Lipschitz inverse of a strongly monotone operator"
summary: "A strongly monotone Lipschitz operator on a real Hilbert space is bijective and has a Lipschitz inverse controlled by its monotonicity constant."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz"]
challenge: "Challenges.AnalysisBase.Monotone.BrowderMinty"
sources: ["brezisFunctionalAnalysisSobolev2010", "evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $H$ be a real Hilbert space, let $A : H\to H$, and let $c,L\ge0$ with $c>0$. Suppose that for every $u,v\in H$,
$$
c\|u-v\|^2\le\langle Au-Av,u-v\rangle
\qquad\text{and}\qquad
\|Au-Av\|\le L\|u-v\|,
$$
where $\langle\cdot,\cdot\rangle$ is the real inner product. Then $A$ is bijective, and there exists $B : H\to H$ such that
$$
B(Au)=u\quad(u\in H),\qquad A(Bf)=f\quad(f\in H),
$$
and
$$
\|Bf-Bg\|\le c^{-1}\|f-g\|\qquad(f,g\in H).
$$

## Why it matters

Strong monotonicity provides both unique solvability for every right-hand side and quantitative stability: changing the data by $\delta$ changes the solution by at most $\delta/c$. This is useful when comparing solutions or controlling approximations of nonlinear equations.

## Proof idea

Strong monotonicity and Cauchy–Schwarz give $c\|u-v\|\le\|Au-Av\|$, hence injectivity and the eventual inverse estimate. To prove surjectivity, fix $f\in H$ and set $M=L^2+c^2$, $\rho=c/M$ and $T(u)=u-\rho(Au-f)$. Expanding the squared norm of $T(u)-T(v)$ and applying the two hypotheses gives a contraction factor at most $\sqrt{L^2/M}<1$. Completeness gives a fixed point of $T$, and $\rho>0$ makes it a solution of $Au=f$. The inverse of the resulting bijection satisfies the displayed estimate by the lower bound already proved.

## Fidelity

Brezis (2011), Section 5.3, Theorem 5.6, printed p. 138, with equations (12)–(15) and the contraction argument on printed p. 139, proves Stampacchia's theorem for a continuous coercive bilinear form on a real Hilbert space and a nonempty closed convex set. Lean adapts this contraction argument to a possibly nonlinear strongly monotone, globally Lipschitz map on the whole Hilbert space, so no projection or constraint set is needed. Brezis's Remark 8(a,b), printed p. 140, discusses injectivity and a norm lower bound for the linear operator representing that form. Lean uses a difference estimate for the nonlinear operator and packages the conclusion as bijectivity and an explicit two-sided inverse with Lipschitz constant $c^{-1}$.

Brezis, Problem 31, Part B, Question 4, printed p. 484, gives bijectivity of $I+A$ for a continuous monotone operator on a real Hilbert space. This is a related surjectivity result, not the literal statement formalized here; it does not state the displayed inverse estimate. Evans (2010), Section 9.1, condition (20), printed p. 532, and Theorem 4, printed p. 533, use a uniform quadratic monotonicity bound to prove uniqueness for a nonlinear Dirichlet problem. They do not state this abstract bijectivity and inverse estimate. The formalized result is a nonlinear quantitative adaptation of these arguments, rather than a verbatim restatement of a numbered source theorem.

Lean's Hilbert-space assumptions include completeness explicitly. The constants $c,L$ are nonnegative real numbers, with $c>0$ stated separately; the theorem also permits $L=0$. The notation `LipschitzWith` expresses exactly the global norm inequalities in the Statement. Positivity of $c$ makes the reciprocal an ordinary inverse, with no division-by-zero case. No linearity, symmetry or differentiability of $A$ is assumed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.BrowderMinty`

**Lean:** `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz`, in `AnalysisBase.Monotone.BrowderMinty`

```lean
AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → H} {c L : NNReal}
  (hc : 0 < c) (hstrong : ∀ (u v : H), ↑c * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
  (hlip : LipschitzWith L A) :
  Function.Bijective A ∧
    ∃ B, Function.LeftInverse B A ∧ Function.RightInverse B A ∧ LipschitzWith c⁻¹ B
```

**Proof record:** [[Strongly-Monotone-Inverse-Lipschitz.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
