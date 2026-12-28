---
type: "theorem"
title: "Ball potential estimate for $C^1$ functions"
summary: "The $L^p$ oscillation of a $C^1$ function on a closed ball from any basepoint in the ball is controlled by a Riesz potential of its derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.ball_potential_estimate_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.BallPotentialEstimate"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 0$ be an integer and let $p \in \mathbb{R}$ satisfy $p \ge 1$.
Then there exists a constant $C > 0$, depending only on $n$ and $p$, such that for every $x \in \mathbb{R}^n$, every $r > 0$, every $z \in \overline{B}(x, r)$, and every function $f : \mathbb{R}^n \to \mathbb{R}$ that is of class $C^1$ in a neighborhood of each point of the closed Euclidean ball $\overline{B}(x, r)$,
$$
\int_{\overline{B}(x, r)} \lvert f(y) - f(z) \rvert^p \, dy
\le C r^{n + p - 1} \int_{\overline{B}(x, r)} \lVert Df(y) \rVert^p \lVert y - z \rVert^{1 - n} \, dy.
$$
Here $\lVert Df(y) \rVert$ denotes the operator norm of the Fréchet derivative of $f$ at $y$, and all integrals are with respect to $n$-dimensional Lebesgue measure. At $y = z$, the real power $\lVert y - z \rVert^{1 - n}$ is interpreted as $1$ if $n = 1$ and $0$ otherwise.

## Why it matters

This general $L^p$ potential estimate at arbitrary basepoints $z \in \overline{B}(x, r)$ extends [[Ball-Average-Potential-Estimate-C1]] (which treats $p = 1$ and $z = x$) and directly yields Poincaré's inequality on balls for $W^{1,p}$ functions.

## Proof idea

In dimension $n = 0$, the space is a singleton and both integrals vanish. For $n \ge 1$, apply the fundamental theorem of calculus along the segment from $z$ to $y$ in the convex ball $\overline{B}(x, r)$ and Jensen's (or Hölder's) inequality on $[0, 1]$ to bound $\lvert f(y) - f(z) \rvert^p$ by the segment integral of $\lVert Df(z + t(y - z)) \rVert^p \lVert y - z \rVert^p$. Integrate over $y \in \overline{B}(x, r)$, apply Tonelli's theorem, change variables $w = z + t(y - z)$ (noting the image lies in $\overline{B}(x, r) \cap B(z, 3 r t)$), and evaluate the resulting tail integral in $t$ to obtain the factor $C r^{n + p - 1} \lVert w - z \rVert^{1 - n}$ with $C = 3^{n + p - 1} / (n + p - 1)$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §4.5.2, Lemma 4.1, printed p. 164.

In Evans–Gariepy (p. 294), $C^1(\overline{B}(x, r))$ means $C^1$ on the open ball with continuous extensions of $f$ and $Df$ to the closed ball; Lean uses the hypothesis `∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y` (matching `MorreyC1.lean`), which requires $C^1$ regularity in a neighborhood of each point of the closed ball. Lean also includes $n = 0$ (where the inequality is trivial) and quantifies over all real $p \ge 1$ (since $p \in \mathbb{R}$, $p < \infty$ is automatic).

Vacuity check: `fderiv ℝ f y` is evaluated only on `Metric.closedBall x r`, where `f` is `ContDiffAt ℝ 1`, so `fderiv` never falls back to its non-differentiable default. Both Bochner integrals are proved `IntegrableOn` on `Metric.closedBall x r` (see `integrableOn_closedBall_riesz_rpow` for $n \ge 1$, and identically zero integrands for $n = 0$), so neither integral silently defaults to $0$ by non-integrability. The single point $y = z$ has Lebesgue measure zero for $n \ge 1$. No project-specific definition occurs in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BallPotentialEstimate`

**Lean:** `AnalysisBase.Sobolev.ball_potential_estimate_c1`, in `AnalysisBase.Sobolev.BallPotentialEstimate`

```lean
AnalysisBase.Sobolev.ball_potential_estimate_c1 (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
  ∃ C,
    0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ},
        0 < r →
          ∀ {z : EuclideanSpace ℝ (Fin n)},
            z ∈ Metric.closedBall x r →
              ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
                (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y) →
                  ∫ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r, |f y - f z| ^ p ≤
                    C * r ^ (↑n + p - 1) *
                      ∫ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r,
                        ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - ↑n)
```

**Proof record:** [[Ball-Potential-Estimate-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
