---
type: "theorem"
title: "Local Fréchet derivative bound for convex functions by $L^1$ averages"
summary: "At every point of differentiability in $\\overline{B}(x, r / 2)$, the Fréchet derivative of a convex function on $\\mathbb{R}^n$ is bounded in operator norm by $(C(n) / r)$ times the average of $\\lvert f \\rvert$ on $\\overline{B}(x, r)$."
tags: ["analysis", "convexity", "differentiability", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn"]
challenge: "Challenges.AnalysisBase.Convex.ConvexGradientBound"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

For every dimension $n \in \mathbb{N}$, there exists a constant $C \ge 0$ depending only on $n$ such that for every convex function $f : \mathbb{R}^n \to \mathbb{R}$, every center $x \in \mathbb{R}^n$, every radius $r > 0$, every point $z \in \overline{B}(x, r / 2)$, and every continuous linear functional $f' : \mathbb{R}^n \to \mathbb{R}$ that is the Fréchet derivative of $f$ at $z$,
$$
\Vert f' \Vert \le \frac{C}{r} \cdot \frac{1}{\mathcal{L}^n(\overline{B}(x, r))} \int_{\overline{B}(x, r)} \lvert f(y) \rvert \, dy.
$$

## Why it matters

Gives the pointwise derivative form of Evans and Gariepy's gradient estimate on $\overline{B}(x, r / 2)$ (including boundary points), combining with Rademacher's theorem to yield $\operatorname{ess\,sup}_{\overline{B}(x, r / 2)} \Vert Df \Vert \le (C / r) \, \mathrm{avg}_{\overline{B}(x, r)} \lvert f \rvert$.

## Proof idea

Since the internal helper proves Lipschitz continuity on the strictly larger ball $\overline{B}(x, 5r / 8)$, every $z \in \overline{B}(x, r / 2)$ lies in the interior of $\overline{B}(x, 5r / 8)$ (with neighborhood $B(z, r / 8)$), so `HasFDerivAt.le_of_lipschitzOn` yields the operator norm bound on $f'$.

## Fidelity

This is Evans and Gariepy (2015), Chapter 6, Section 6.3, Theorem 6.7(ii) (second inequality, derivative form), printed p. 267. Differentiability at $z$ is passed via an explicit `HasFDerivAt f f' z` witness rather than totalized `fderiv`.

Vacuity check: `HasFDerivAt` avoids totalized `fderiv`; convex functions on $\mathbb{R}^n$ are continuous and almost-everywhere differentiable (in particular every $C^1$ convex function satisfies `HasFDerivAt` everywhere), and the ball average is genuine for all $r > 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConvexGradientBound`

**Lean:** `AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn`, in `AnalysisBase.Convex.ConvexGradientBound`

```lean
AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn (n : ℕ) :
  ∃ C,
    0 ≤ C ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ConvexOn ℝ Set.univ f →
          ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
            0 < r →
              ∀ z ∈ Metric.closedBall x (r / 2),
                ∀ (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
                  HasFDerivAt f f' z →
                    ‖f'‖ ≤ C / r * ⨍ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r, |f y|
```

**Proof record:** [[Convex-Local-Derivative-Average-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
