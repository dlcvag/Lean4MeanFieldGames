---
type: "theorem"
title: "Poincaré's inequality on balls for $C^1$ functions"
summary: "On a ball, the Lp norm of a C¹ function minus its mean is controlled by the radius times the Lp norm of its derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.ball_poincare_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.MorreyC1"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\ge 0$ be an integer and let $p$ be an extended exponent with $1\le p\le\infty$.
There is a constant $C=C(n,p)>0$ such that for every $x\in\mathbb R^n$, every
$r>0$, and every function $u:\mathbb R^n\to\mathbb R$ of class $C^1$ in a
neighborhood of each point of the closed Euclidean ball $\overline B(x,r)$,
$$
\|u-u_{x,r}\|_{L^p(B(x,r))}
\le Cr\|Du\|_{L^p(B(x,r))},
\qquad
u_{x,r}=\frac{1}{|B(x,r)|}\int_{B(x,r)}u(z)\,dz.
$$
Here $B(x,r)$ is the open ball, $|B(x,r)|$ is its Lebesgue measure, and $\|Du(y)\|$
is the operator norm of the Fréchet derivative, equivalently the Euclidean norm
of the gradient. The $L^p$ quantities use Lebesgue measure restricted to the ball. For $p<\infty$,
$$
\|f\|_{L^p(B(x,r))}
=\left(\int_{B(x,r)}\|f(y)\|^p\,dy\right)^{1/p}.
$$
For $p=\infty$, the norm is the essential supremum of $\|f\|$ on the ball.
The inequality is interpreted in $[0,\infty]$; these quantities are finite under
the stated regularity assumption. Dimension zero is included.

## Why it matters

Subtracting the average removes the constant functions that the derivative cannot
detect. The explicit radius factor makes this estimate useful under rescaling and
in local Sobolev estimates.

## Proof idea

For finite $p$, bound the deviation from the mean by the average of pointwise differences. Use the
potential estimate based at any point of the ball, as in the argument for
[[Ball-Average-Potential-Estimate-C1]], with distance at most $2r$. The kernel
$\|y-z\|^{1-n}$ has integral bounded by a dimensional constant times $r$ in
each variable. A weighted integral estimate, using Jensen's inequality and
Tonelli's theorem, gives the $L^p$ bound, including $p=1$. For positive dimension
the finite-exponent proof chooses $C=2^{n+1}$.

At $p=\infty$, continuity of $Du$ turns its essential-supremum bound into a
pointwise bound on the open ball. The mean value inequality along segments in
the convex ball gives
$|u(y)-u(z)|\le \|Du\|_{L^\infty(B)}|y-z|\le 2r\|Du\|_{L^\infty(B)}$.
Averaging in $z$ and taking the essential supremum in $y$ proves the endpoint
with $C=2$. In dimension zero the function equals its mean for every exponent.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.8.1, Theorem 2,
printed p. 291, gives Poincaré's inequality on a ball for $W^{1,p}$ functions and
$1\le p\le\infty$. Lean covers this full exponent range, restricted to ambient
functions that are $C^1$ near the closed ball. The formal hypothesis is
`∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y`; it implies differentiability
and continuity of the derivative throughout the closed ball, so the mean and
the displayed norms are finite. The $p=\infty$ proof is a project proof of this
$C^1$ case, using the mean value inequality and averaging with constant $2$;
Evans instead reduces to the preceding theorem by scaling. The finite-$p$
potential-estimate proof is unchanged.

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
§4.5.2, Theorem 4.9, printed p. 165, states a Sobolev–Poincaré inequality with
$L^{p^*}$ on the left and $1\le p<n$. The corresponding $L^p$ Poincaré estimate
for $C^1$ functions is the intermediate estimate $(\star)$ in Step 1 of its proof,
printed p. 166. The present result does not assert the $L^{p^*}$ conclusion.

The formal derivative is `fderiv ℝ u` with its operator norm, which equals the
Euclidean gradient norm. The mean is Mathlib's set average and both norms are
`eLpNorm` values for restricted Lebesgue measure. The signature fixes both $n$
and $p$ before choosing $C$, so it permits dependence on both parameters even
though for positive dimension the proof supplies $C=2^{n+1}$ at finite $p$
and $C=2$ at $p=\infty$. It also includes the trivial dimension-zero case. No
project-specific definition occurs in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.MorreyC1`

**Lean:** `AnalysisBase.Sobolev.ball_poincare_c1`, in `AnalysisBase.Sobolev.MorreyC1`

```lean
AnalysisBase.Sobolev.ball_poincare_c1 {n : ℕ} {p : ENNReal} (hp : 1 ≤ p) :
  ∃ C,
    0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ},
        0 < r →
          ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
            (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) →
              MeasureTheory.eLpNorm
                  (fun y => u y - ⨍ (z : EuclideanSpace ℝ (Fin n)) in Metric.ball x r, u z) p
                  (MeasureTheory.volume.restrict (Metric.ball x r)) ≤
                ENNReal.ofReal C * ENNReal.ofReal r *
                  MeasureTheory.eLpNorm (fderiv ℝ u) p
                    (MeasureTheory.volume.restrict (Metric.ball x r))
```

**Proof record:** [[Ball-Poincare-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
