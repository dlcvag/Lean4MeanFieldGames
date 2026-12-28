---
type: "theorem"
title: "The distance to a compact set has gradient of norm one off the set"
summary: "For a nonempty compact set K in R^n and d(x) the distance from x to K, d is differentiable at almost every point outside K and its derivative there has norm 1."
tags: ["analysis", "geometric-measure", "distance-function", "rademacher", "lipschitz"]
aliases: ["Eikonal equation for the distance function"]
lean: ["AnalysisBase.GeometricMeasure.ae_differentiableAt_and_norm_fderiv_infDist_eq_one"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.DistanceLevelSets"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be a natural number, let $K \subseteq \mathbb{R}^n$ be nonempty and compact, and let $d(x) := \operatorname{dist}(x, K)$. Then for $\mathcal{L}^n$-almost every $x \in \mathbb{R}^n \setminus K$, $d$ is differentiable at $x$ and $|Dd(x)| = 1$, where $|Dd(x)|$ is the operator norm of the derivative (the length of the gradient).

## Why it matters

It is the first three steps of the proof of Theorem 3.14 ([[Distance-Level-Sets-Measure]]), and the only place where the geometry of the distance function enters. With it the Jacobian of $d$ is $1$ almost everywhere off $K$, so the coarea formula applied to $\{a \le d \le b\} \subseteq \mathbb{R}^n \setminus K$ gives the measure of that set as an integral of $\mathcal{H}^{n-1}(\{d = t\})$.

## Proof idea

The Lean proof is the book's three steps, in this order.

1. $d$ is $1$-Lipschitz (a fact of Mathlib; the book's argument with a nearest point $c$ also gives it), so differentiable almost everywhere by Rademacher's theorem, and $|Dd| \le 1$ at points of differentiability.
2. Let $x \notin K$ be a point of differentiability and $c \in K$ a nearest point to $x$ (it exists as $K$ is compact), so $|x - c| = d(x) > 0$. For $0 \le s \le 1$, $d(c + s(x - c)) = s\,d(x)$ (`infDist_segment_eq`): "$\le$" because $c$ is within $s\,|x-c|$ of the point, and "$\ge$" because $d(x) \le d(p) + |x - p|$ for $p$ on the segment. Differentiate at $s = 1$ along the segment $[0,1]$ (the derivative within $[0,1]$ of a function differentiable at $1$ is its derivative): $d(x) = Dd(x)(x - c) \le |Dd(x)|\,|x - c|$, hence $|Dd(x)| \ge 1$. The book writes the same, and this is correct: the function $s \mapsto d(c + s(x - c))$ is $s\,d(x)$ only for $s \le 1$, but the derivative at $s = 1$ of a function that is differentiable there is the one-sided derivative from the left.
3. Together $|Dd| = 1$ at every point of differentiability off $K$.

## Fidelity

This is steps 1 to 3 of the proof of Theorem 3.14, printed pp. 141 to 142, checked against the PDF; the book states the conclusion as "$|Dd| = 1$ $\mathcal{L}^n$-a.e. in $\mathbb{R}^n - K$" and does not state it as a separate result. The formal statement differs as follows:

- **Differentiability is part of the statement.** The book says "$Dd$ exists almost everywhere" in step 1 and then "$|Dd| = 1$". In Lean `fderiv` is $0$ where $d$ is not differentiable, so $|Dd(x)| = 1$ already forces differentiability; differentiability is listed as a separate conjunct to make this visible.
- **$K$ nonempty is needed.** For $K = \emptyset$, `Metric.infDist x ∅ = 0`, so $d = 0$ and $|Dd| = 0$ everywhere, and the statement would be false. For $n = 0$ and $K$ nonempty, $K$ is the point and $\mathbb{R}^0 \setminus K$ is empty, so the statement is trivially true.
- **Compactness is used only for a nearest point.** The proof uses only that $K$ is closed (a nearest point to $x$ exists in $\mathbb{R}^n$), so the same proof gives the statement for nonempty closed $K$; the book assumes compact and so does the formal statement.
- **Restriction to $\mathbb{R}^n \setminus K$.** The statement is for the measure `volume.restrict Kᶜ`, which is what "a.e. in $\mathbb{R}^n - K$" means. On $K$ the statement is false when $\mathcal{L}^n(K) > 0$: at a point of $K$ where $d$ is differentiable, $d \ge 0 = d(x)$ has a minimum, so $Dd(x) = 0$.
- **Examples (non-vacuity).** For $K = \{0\}$, $d(x) = |x|$ and $Dd(x) = x/|x|$ has norm $1$ for all $x \ne 0$. For $n = 1$ and $K = [0, 1]$, $d(x) = \max(-x, x - 1, 0)$ has derivative $\mp 1$ off $K$. For $K = \{0, 1\}\subset\mathbb{R}$, $d$ is not differentiable at $1/2$ (a single point), which is why the statement is almost everywhere.

## References

- [@evansgariepy2015, proof of Theorem 3.14, steps 1 to 3, pp. 141-142] variant: the three steps of the book's proof stated as a separate result, with differentiability as part of the conclusion. Anchor: "Level sets of distance functions".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.DistanceLevelSets`

**Lean:** `AnalysisBase.GeometricMeasure.ae_differentiableAt_and_norm_fderiv_infDist_eq_one`, in `AnalysisBase.GeometricMeasure.DistanceLevelSets`

```lean
AnalysisBase.GeometricMeasure.ae_differentiableAt_and_norm_fderiv_infDist_eq_one {n : ℕ}
  {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hne : K.Nonempty) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict Kᶜ,
    DifferentiableAt ℝ (fun y => Metric.infDist y K) x ∧
      ‖fderiv ℝ (fun y => Metric.infDist y K) x‖ = 1
```

**Proof record:** [[Distance-Function-Gradient-Norm-One.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
