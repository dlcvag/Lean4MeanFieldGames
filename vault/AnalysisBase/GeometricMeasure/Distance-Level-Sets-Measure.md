---
type: "theorem"
title: "Level sets of distance functions and the measure of a shell"
summary: "For a nonempty compact set K in R^n and 0 < a < b, the integral over t in (a, b) of the (n-1)-dimensional Hausdorff measure of the level set {dist(., K) = t} equals the Lebesgue measure of the shell {a <= dist(., K) <= b}."
tags: ["analysis", "geometric-measure", "coarea", "distance-function", "hausdorff-measure"]
aliases: ["Theorem 3.14", "Measure of a tubular shell"]
lean: ["AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_levelSet_infDist"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.DistanceLevelSets"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $K \subseteq \mathbb{R}^n$ be nonempty and compact and let $d(x) := \operatorname{dist}(x, K)$. Let $\mathcal{H}^{n-1}$ be the $(n-1)$-dimensional Hausdorff measure on $\mathbb{R}^n$, normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$. Then for all real numbers $0 < a < b$,
$$
\int_a^b \mathcal{H}^{n-1}\big(\{d = t\}\big)\, dt \;=\; \mathcal{L}^n\big(\{a \le d \le b\}\big),
$$
in $[0, \infty]$ (in fact both sides are finite, as $\{d \le b\}$ is bounded; the Lean statement does not need this).

## Why it matters

It computes the volume of a tubular shell around $K$ from the surface measures of the parallel level sets $\{d = t\}$; for $K$ a point it is the volume of an annulus.

## Proof idea

The book says to "invoke Theorem 3.13" after proving $|Dd| = 1$ almost everywhere off $K$ ([[Distance-Function-Gradient-Norm-One]]). The Lean proof does not use Theorem 3.13 (ii), and uses the coarea formula directly:

- $d$ is $1$-Lipschitz. Let $A = \{a \le d \le b\}$, a closed set contained in $\mathbb{R}^n \setminus K$ (as $a > 0$). By [[Distance-Function-Gradient-Norm-One]], $|Dd| = 1$ almost everywhere on $A$. The formula of [[Coarea-Formula-Lipschitz]] for the scalar function $d$ and the set $A$ (`lintegral_enorm_fderiv_eq_lintegral_slice`) gives $\mathcal{L}^n(A) = \int_A |Dd| = \int_{\mathbb{R}} \mathcal{H}^{n-1}(A \cap \{d = t\})\,dt$.
- For $t \in [a,b]$, $A \cap \{d = t\} = \{d = t\}$, and for other $t$ it is empty. So the right side is $\int_a^b \mathcal{H}^{n-1}(\{d = t\})\,dt$, which is also the integral over the closed interval $[a,b]$, as the endpoints are a null set of the integral.
- $n = 0$ is treated separately: $\mathbb{R}^0$ is a point, which is $K$, so $d = 0$ and $A$ and all the level sets with $t \ge a > 0$ are empty, and both sides are $0$.

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.14 ("Level sets of distance functions"), printed p. 141, checked against the PDF. The formal statement has the book's hypotheses, $K$ nonempty and compact and $0 < a < b$. The differences:

- **The interval.** The book integrates over $(a, b)$ (written $\int_a^b$) and the formal statement over $[a, b]$ (`Icc a b`) to match the closed shell $\{a \le d \le b\}$. The two integrals are equal, as the endpoints are $\mathcal{L}^1$-null.
- **The level sets.** $\{d = t\}$ is the set `{x | Metric.infDist x K = t}`, the whole level set in $\mathbb{R}^n$ (not intersected with the shell); the measure is `μHE[n - 1]`, the Hausdorff measure of the book, and for $n = 1$ it is counting measure. The right side is the Lebesgue measure `volume` of the shell.
- **$K$ nonempty.** It is a hypothesis of the book ("nonempty compact"). For $K = \emptyset$ the statement is still true in Lean ($d = 0$ and both sides are $0$) but the lemma [[Distance-Function-Gradient-Norm-One]] is false, so `hne` is kept in both statements.
- **What the book's proof invokes.** The book ends "We may consequently invoke Theorem 3.13 to finish the proof", and Theorem 3.13 (ii) needs $\operatorname{ess\,inf}|Df| > 0$. For $f = d$ this holds exactly when $\mathcal{L}^n(K) = 0$ (and $n \ge 1$): at every point of $K$ where $d$ is differentiable $Dd = 0$, since $d \ge 0$ has a minimum there, so $|Dd| = 0$ almost everywhere on $K$, while $|Dd| = 1$ almost everywhere off $K$. So when $\mathcal{L}^n(K) > 0$ the hypothesis of (ii) fails, and the printed reference to Theorem 3.13 cannot be to (ii) in that case. Part (i) does suffice, as follows (a check on paper, not formalised; the Lean proof is the one above). Apply (i) to the Lipschitz function $f = \min(\max(d, a), b)$. At a point where $a < d < b$, $Df = Dd$; where $d < a$ or $d > b$, $f$ is locally constant and $Df = 0$; and $\{d = a\}$, $\{d = b\}$ are $\mathcal{L}^n$-null (if one had positive measure, $Dd = 0$ at its density points, against $|Dd| = 1$ almost everywhere off $K$). So $\int|Df| = \mathcal{L}^n(\{a < d < b\})$. The level set $\{f = t\}$ is $\{d = t\}$ for $a < t < b$, empty for $t \notin [a,b]$, and the values $t = a, b$ do not matter for the integral. Then (i) gives the formula for the open shell, which has the same measure as the closed one. Theorem 3.13 (ii) can instead be used when $\mathcal{L}^n(K) = 0$, with $g = \mathbf{1}_{\{d < b\}}$ and $t = a$.
- **$a > 0$ is essential.** For $a = 0$ and $\mathcal{L}^n(K) > 0$ the shell contains $K$, where $Dd = 0$, so the formula fails: the left side does not see $K$, the right side counts its measure.
- **Examples (non-vacuity).** For $n = 2$ and $K = \{0\}$, $\{d = t\}$ is the circle of radius $t$, of $\mathcal{H}^1$-measure $2\pi t$, so the left side is $\pi(b^2 - a^2)$, the area of the annulus. For $n = 1$ and $K = [0, 1]$, $\{d = t\} = \{-t, 1 + t\}$ has $\mathcal{H}^0$-measure $2$, the left side is $2(b - a)$ and the shell is two intervals of length $b - a$.

## References

- [@evansgariepy2015, Theorem 3.14, p. 141] exact: stated there as here, with the integral written over the closed interval $[a, b]$ and the proof by the coarea formula for the set $\{a \le d \le b\}$ in place of Theorem 3.13 (ii). Anchor: "Level sets of distance functions".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.DistanceLevelSets`

**Lean:** `AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_levelSet_infDist`, in `AnalysisBase.GeometricMeasure.DistanceLevelSets`

```lean
AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_levelSet_infDist {n : ℕ}
  {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (ha : 0 < a)
  (hab : a < b) :
  ∫⁻ (t : ℝ) in Set.Icc a b,
      (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1)) {x | Metric.infDist x K = t} =
    MeasureTheory.volume {x | a ≤ Metric.infDist x K ∧ Metric.infDist x K ≤ b}
```

**Proof record:** [[Distance-Level-Sets-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
