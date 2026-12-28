---
type: "theorem"
title: "Local Lipschitz bound for convex functions by $L^1$ averages"
summary: "Every convex function on $\\mathbb{R}^n$ is Lipschitz on $\\overline{B}(x, r / 2)$ with constant $(C(n) / r)$ times the average of $\\lvert f \\rvert$ on $\\overline{B}(x, r)$."
tags: ["analysis", "convexity", "lipschitz", "fine-properties"]
aliases: []
lean: ["AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn"]
challenge: "Challenges.AnalysisBase.Convex.ConvexGradientBound"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

For every dimension $n \in \mathbb{N}$, there exists a constant $C \ge 0$ depending only on $n$ such that for every convex function $f : \mathbb{R}^n \to \mathbb{R}$, every center $x \in \mathbb{R}^n$, and every radius $r > 0$, the function $f$ is Lipschitz on the closed Euclidean ball $\overline{B}(x, r / 2)$ with Lipschitz constant
$$
L = \frac{C}{r} \cdot \frac{1}{\mathcal{L}^n(\overline{B}(x, r))} \int_{\overline{B}(x, r)} \lvert f(y) \rvert \, dy.
$$

## Why it matters

Provides a quantitative local Lipschitz estimate for convex functions purely in terms of their local $L^1$ average, used in compactness and second-derivative regularity arguments (Alexandrov's theorem).

## Proof idea

Apply `exists_const_abs_le_average_of_convexOn` on shifted balls $\overline{B}(w, r / 4) \subseteq \overline{B}(x, r)$ for $w \in \overline{B}(x, 3r / 4)$ to bound $\sup_{\overline{B}(x, 3r / 4)} \lvert f \rvert \le 4^n C_0 \cdot \mathrm{avg}_{\overline{B}(x, r)} \lvert f \rvert$, then use the convex secant-ray comparison to obtain the Lipschitz bound on $\overline{B}(x, 5r / 8) \supseteq \overline{B}(x, r / 2)$.

## Fidelity

This is Evans and Gariepy (2015), Chapter 6, Section 6.3, Theorem 6.7(ii) (second inequality, Lipschitz form), printed p. 267, proof pp. 268–270. Closed balls `Metric.closedBall x r` match the book's $B(x, r)$, and `0 ≤ C` guarantees $(C / r) \cdot \mathrm{avg} \ge 0$ so `Real.toNNReal` performs no clamping.

Vacuity check: any convex function on $\mathbb{R}^n$ is continuous (hence integrable on every closed ball $\overline{B}(x, r)$), and $\mathcal{L}^n(\overline{B}(x, r)) > 0$ for all $r > 0$ and $n \in \mathbb{N}$, so the set average `⨍ y in closedBall x r, |f y|` is a genuine integral average.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConvexGradientBound`

**Lean:** `AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn`, in `AnalysisBase.Convex.ConvexGradientBound`

```lean
AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn (n : ℕ) :
  ∃ C,
    0 ≤ C ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ConvexOn ℝ Set.univ f →
          ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
            0 < r →
              LipschitzOnWith
                (C / r * ⨍ (y : EuclideanSpace ℝ (Fin n)) in Metric.closedBall x r, |f y|).toNNReal
                f (Metric.closedBall x (r / 2))
```

**Proof record:** [[Convex-Local-Lipschitz-Average-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
