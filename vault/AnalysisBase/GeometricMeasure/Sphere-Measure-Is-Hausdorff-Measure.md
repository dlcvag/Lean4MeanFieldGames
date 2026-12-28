---
type: "theorem"
title: "The sphere measure of Mathlib is Hausdorff measure"
summary: "On the sphere of radius r > 0 in R^n with n at least 1, the (n-1)-dimensional Hausdorff measure is r^(n-1) times the image under u maps to r u of Mathlib's sphere measure toSphere of Lebesgue measure."
tags: ["analysis", "geometric-measure", "measure-theory", "polar-coordinates", "hausdorff-measure", "project-lemma"]
aliases: ["toSphere is Hausdorff measure"]
lean: ["AnalysisBase.GeometricMeasure.euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.PolarCoordinatesSphere"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $\sigma := \mathcal{L}^n.\mathrm{toSphere}$ be Mathlib's measure on the unit sphere $S^{n-1} \subseteq \mathbb{R}^n$ attached to Lebesgue measure: for a Borel set $S \subseteq S^{n-1}$, $\sigma(S) = n\,\mathcal{L}^n\big(\{t u : 0 < t < 1,\ u \in S\}\big)$, the measure of the cone over $S$ times $n$. (So $\sigma$ has total mass $n\,\alpha(n)$, where $\alpha(n)$ is the volume of the unit ball.) Let $\mathcal{H}^{n-1}$ be the $(n-1)$-dimensional Hausdorff measure on $\mathbb{R}^n$ normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$. Then for every $r > 0$, as measures on $\mathbb{R}^n$,
$$
\mathcal{H}^{n-1}\big|_{\partial B(r)} \;=\; r^{n-1}\cdot (u \mapsto r u)_*\,\sigma ,
$$
that is, $\mathcal{H}^{n-1}(S') = r^{n-1}\,\sigma(r^{-1}S')$ for every Borel $S' \subseteq \partial B(r)$, where $\partial B(r)$ is the sphere $\{|x| = r\}$. In the formal statement the right side is a measure on $\mathbb{R}^n$, the image of the measure $\sigma$ on the subtype $S^{n-1}$ under $u \mapsto r u$ followed by the inclusion, multiplied by $\mathrm{ofReal}(r^{n-1})$.

## Why it matters

The book does not state this; it is the link between the two forms of polar coordinates. Theorem 3.12 in the book's form ([[Polar-Coordinates-Hausdorff-Measure]]) has $\mathcal{H}^{n-1}$ on the spheres; the library's earlier form (`AnalysisBase.Lp.polar_coordinates_integral`) has $r^{n-1}\int g(ru)\,d\sigma(u)$. This statement says the two integrands are the same, so either form implies the other, and it shows that `toSphere` is surface measure with the normalisation of Hausdorff measure (for $n = 2$, arc length; the circle has $\sigma$-mass $2\pi$).

## Proof idea

The scaling to a general $r$ is Mathlib's scaling law for the Euclidean Hausdorff measure (`Measure.euclideanHausdorffMeasure_smul₀`: $\mathcal{H}^d(r S) = r^d \mathcal{H}^d(S)$), so the case $r = 1$ is the content. The Lean proof has two steps. The first uses the idea of the book's proof of Theorem 3.12, the coarea formula for $|x|$:

1. For a Borel set $S \subseteq S^{n-1}$ let $C = \{t u : 0 < t < 1,\ u \in S\}$ be the cone, so $\sigma(S) = n\,\mathcal{L}^n(C)$. Apply the coarea formula for $f = |\cdot|$ ([[Coarea-Formula-Lipschitz]] with $m = 1$ and the set $C$): $\mathcal{L}^n(C) = \int_0^1 \mathcal{H}^{n-1}(C \cap \partial B(s))\,ds$, because $|Df| = 1$ off $0$. Now $C \cap \partial B(s) = sS$, so $\mathcal{H}^{n-1}(C \cap \partial B(s)) = s^{n-1}\mathcal{H}^{n-1}(S)$ by scaling, and $\int_0^1 s^{n-1}\,ds = 1/n$ (the lemma `lintegral_Ioo_pow`). Hence $\mathcal{L}^n(C) = \mathcal{H}^{n-1}(S)/n$ and $\sigma(S) = \mathcal{H}^{n-1}(S)$.
2. For $r > 0$ scale by $r$ using the scaling law.

## Fidelity

This statement is not in the book. It is stated for the library's polar-coordinates theorems, and the book's Theorem 3.12, printed p. 140, proves its formula directly from Theorem 3.11. There is no source to compare with, so the comparison is with Mathlib's definitions:

- **`toSphere`.** Mathlib's `Measure.toSphere` is defined by $\mu.\mathrm{toSphere}(S) = \dim\cdot\,\mu(\mathrm{Ioo}(0,1)\cdot S)$ (`Measure.toSphere_apply'`), which is the formula above; it is a measure on the subtype `Metric.sphere 0 1`. The formal statement is about the sphere centred at the origin of $\mathbb{R}^n$ in `EuclideanSpace`.
- **$n \ge 1$.** `NeZero n` is a hypothesis, as in [[Polar-Coordinates-Hausdorff-Measure]]. It excludes only a trivial case: for $n = 0$ the unit sphere and $\partial B(r)$ are empty, and both sides are $0$.
- **$r > 0$.** The case $r = 0$ is excluded, and the formula is false there for $n = 1$: the left side is the unit mass at the origin, while the right side is $\sigma(S^0) = 2$ times the unit mass at the origin.
- **Measures, not sets.** The restriction on the left is the restriction of $\mathcal{H}^{n-1}$ to the closed set $\partial B(r)$, so the equality of measures is an equality on all measurable sets of $\mathbb{R}^n$, and both sides vanish off the sphere.
- **Non-vacuity.** For $n = 1$, $S^0 = \{\pm 1\}$, $\sigma(\{1\}) = 1\cdot\mathcal{L}^1((0,1)) = 1$ and $\mathcal{H}^0$ is counting measure, so both sides are $r^0$ times a unit mass at each of $\pm r$. For $n = 2$ both sides give the circle of radius $r$ the mass $2\pi r$.

## References

- [@evansgariepy2015, Theorem 3.12, p. 140] variant: related; the book does not state the identification of Mathlib's `toSphere` with $\mathcal{H}^{n-1}$, and the formula in this note is the step between the book's form of Theorem 3.12 and the library's. Anchor: "Polar coordinates".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

**Lean:** `AnalysisBase.GeometricMeasure.euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere`, in `AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

```lean
AnalysisBase.GeometricMeasure.euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere {n : ℕ}
  [NeZero n] {r : ℝ} (hr : 0 < r) :
  (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1)).restrict (Metric.sphere 0 r) =
    ENNReal.ofReal (r ^ (n - 1)) •
      MeasureTheory.Measure.map (fun u => r • ↑u) MeasureTheory.volume.toSphere
```

**Proof record:** [[Sphere-Measure-Is-Hausdorff-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
