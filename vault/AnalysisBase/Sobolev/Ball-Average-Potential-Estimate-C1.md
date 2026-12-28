---
type: "theorem"
title: "Ball-average potential estimate for $C^1$ functions"
summary: "The average oscillation from the center of a ball is bounded by a Riesz potential of the derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.ball_average_potential_estimate_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.MorreyC1"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

For every integer $n\ge 0$ there is a constant $C=C(n)>0$ with the following property.
Let $x\in\mathbb R^n$, let $r>0$, and let $u:\mathbb R^n\to\mathbb R$ be of class $C^1$
in a neighborhood of each point of the closed Euclidean ball $\overline B(x,r)$.
Then
$$
\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)-u(x)|\,dy
\le C\int_{B(x,r)}\|Du(y)\|\,\|y-x\|^{1-n}\,dy.
$$
Here $B(x,r)$ is the open ball, $|B(x,r)|$ is its Lebesgue measure, and $\|Du(y)\|$
is the operator norm of the Fréchet derivative, equivalently the Euclidean norm of the
gradient. All integrals use Lebesgue measure. At $y=x$, the kernel $\|y-x\|^{1-n}$
is interpreted as $1$ if $n=1$ and as $0$ otherwise.

## Why it matters

This potential estimate supplies the local oscillation bound used in
[[Morrey-Inequality-C1]]. Its version based at any point of the ball also yields
[[Ball-Poincare-C1]].

## Proof idea

For positive dimension, apply the fundamental theorem of calculus along segments in
the ball. Integrate the resulting derivative bound and change variables along the
segments to obtain the kernel $\|y-x\|^{1-n}$. The scaling formula for ball volume
cancels the radius in the coefficient. The proof takes $C=1/(n\omega_n)$, where
$\omega_n=|B(0,1)|$. In dimension zero the space is a singleton and both sides vanish.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.6.2, Step 1 of the proof
of Theorem 4, equation (21), printed p. 281, gives this averaged potential estimate
for a globally $C^1$ function. Lean only assumes $C^1$ regularity near the closed ball,
which suffices for that argument. Evans–Gariepy, *Measure Theory and Fine Properties
of Functions*, revised edition, §4.5.2, Lemma 4.1, printed p. 164, gives an
unnormalized potential estimate for every finite $p\ge 1$ and every comparison
point in the ball. The present statement specializes to $p=1$ and the ball center,
then divides by the ball volume.

The ambient space is Mathlib's Euclidean space with Lebesgue measure. The formal
derivative is `fderiv ℝ u`, whose operator norm equals the Euclidean gradient norm;
the average is Mathlib's set average. The regularity hypothesis is
`∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y`. It ensures differentiability
throughout the closed ball, boundedness of the derivative there, and integrability
of the displayed expressions, including the locally integrable potential kernel.
Thus neither the derivative nor the Bochner integral uses its undefined-case zero
value. The real power assigns the stated value at the center; in positive dimension
this single point does not affect the integral. Lean also includes dimension zero,
where the estimate is trivial. The signature asserts existence of a positive
dimensional constant, without specifying its value. No project-specific definition
occurs in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.MorreyC1`

**Lean:** `AnalysisBase.Sobolev.ball_average_potential_estimate_c1`, in `AnalysisBase.Sobolev.MorreyC1`

```lean
AnalysisBase.Sobolev.ball_average_potential_estimate_c1 (n : ℕ) :
  ∃ C,
    0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ},
        0 < r →
          ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
            (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
              ⨍ (y : EuclideanSpace ℝ (Fin n)) in Metric.ball x r, |u y - u x| ≤
                C *
                  ∫ (y : EuclideanSpace ℝ (Fin n)) in Metric.ball x r,
                    ‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - ↑n)
```

**Proof record:** [[Ball-Average-Potential-Estimate-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
