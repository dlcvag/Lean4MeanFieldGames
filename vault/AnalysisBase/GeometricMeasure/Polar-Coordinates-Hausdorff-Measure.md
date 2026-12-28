---
type: "theorem"
title: "Polar coordinates with Hausdorff measure on spheres"
summary: "For an integrable g on R^n with n at least 1, the integral of g over R^n equals the integral over r > 0 of the integral of g over the sphere of radius r with respect to (n-1)-dimensional Hausdorff measure, and the derivative in r of the integral over the ball of radius r is the sphere integral for almost every r."
tags: ["analysis", "geometric-measure", "measure-theory", "polar-coordinates", "hausdorff-measure"]
aliases: ["Polar coordinates", "Theorem 3.12"]
lean: ["AnalysisBase.GeometricMeasure.integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure", "AnalysisBase.GeometricMeasure.ae_hasDerivAt_integral_ball_eq_integral_sphere_euclideanHausdorffMeasure"]
challenge: "Challenges.AnalysisBase.GeometricMeasure.PolarCoordinatesSphere"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $g : \mathbb{R}^n \to \mathbb{R}$ be Lebesgue integrable. Let $\mathcal{H}^{n-1}$ be the $(n-1)$-dimensional Hausdorff measure on $\mathbb{R}^n$, normalised so that $\mathcal{H}^d = \mathcal{L}^d$ on $\mathbb{R}^d$ (for $n = 1$ it is counting measure). Write $\partial B(r)$ for the sphere $\{|x| = r\}$ of radius $r > 0$ about the origin. Then:

1. for $\mathcal{L}^1$-almost every $r > 0$, $g$ is $\mathcal{H}^{n-1}$-integrable on $\partial B(r)$;
2. $r \mapsto \int_{\partial B(r)} g\, d\mathcal{H}^{n-1}$ is integrable on $(0, \infty)$; and
3. $$\int_{\mathbb{R}^n} g\, dx \;=\; \int_0^\infty \Big(\int_{\partial B(r)} g \, d\mathcal{H}^{n-1}\Big)\, dr .$$

Moreover, for $\mathcal{L}^1$-almost every $r > 0$ the function $s \mapsto \int_{B(0,s)} g\, dx$, where $B(0,s)$ is the open ball, is differentiable at $r$ with
$$
\frac{d}{dr}\int_{B(0,r)} g\, dx \;=\; \int_{\partial B(r)} g\, d\mathcal{H}^{n-1} .
$$

## Why it matters

This is the polar-coordinates formula in terms of the intrinsic Hausdorff measure of spheres, and the radial derivative of integrals over balls. The library already has the formula in Mathlib's form, with the measure `volume.toSphere` on the unit sphere and the factor $r^{n-1}$ (`AnalysisBase.Lp.polar_coordinates_integral` and `AnalysisBase.Lp.polar_coordinates_ball_ae_deriv`, in `Lp/PolarCoordinates.lean`, which have no note). [[Sphere-Measure-Is-Hausdorff-Measure]] identifies `toSphere` with $\mathcal{H}^{n-1}$ on the unit sphere and so relates the two forms.

## Proof idea

The Lean proof is the book's: apply [[Coarea-Integration-Over-Level-Sets]] with $m = 1$ to $f(x) = |x|$. Details and departures:

- $f = |\cdot|$ is $1$-Lipschitz and, for $x \ne 0$, $Df(x) = x/|x|$ has norm $1$ (`norm_fderiv_norm_eq_one`), so $Jf = |Df| = 1$ off the origin. The book calls this $Jf = 1$. In the Lean proof $f$ takes values in $\mathbb{R}$, and the formula for $\mathbb{R}$-valued maps (`integrable_and_integral_mul_norm_fderiv_eq`) is the case $m = 1$ of the integrable form, transported along the isometry $\mathbb{R} \cong \mathbb{R}^1$, which preserves volume and for which $J(\iota\circ f) = |Df|$.
- The level sets $f^{-1}\{s\}$ are the sphere $\partial B(s)$ for $s > 0$, empty for $s < 0$, and the origin for $s = 0$, which is a single value of $s$ and so is a null set of the integral. This gives the three conclusions of the first part.
- For the derivative, apply the formula to $g\,\mathbf{1}_{B(0,s)}$. The slice integral of $g\mathbf{1}_{B(0,s)}$ over $\partial B(r)$ is $\Phi(r)$ for $r < s$ and $0$ for $r > s$, where $\Phi(r) = \int_{\partial B(r)} g\, d\mathcal{H}^{n-1}$, so $\int_{B(0,s)} g = \int_0^s \Phi(r)\,dr$. Since $\Phi$ is integrable, the Lebesgue differentiation theorem (`LocallyIntegrable.ae_hasDerivAt_integral`) gives the derivative at almost every $r$. The book does not give this step beyond the words "in particular".

## Fidelity

This is Evans and Gariepy (2015), Theorem 3.12 ("Polar coordinates"), printed p. 140, checked against the PDF. The book states $\int_{\mathbb{R}^n} g\,dx = \int_0^\infty\big(\int_{\partial B(r)} g\,d\mathcal{H}^{n-1}\big)dr$ for summable $g$, and "in particular" the derivative of $\int_{B(r)} g$ for $\mathcal{L}^1$-a.e. $r > 0$. The differences:

- **Extra integrability conclusions.** The book states neither integrability. Conclusions 1 and 2 are added because the Bochner integral of a function that is not integrable is $0$; with them the equation cannot hold by junk values. They follow from [[Coarea-Integration-Over-Level-Sets]].
- **Open ball.** The book writes $B(r)$ and its $B(x, r)$ is a closed ball (printed in Section 1.5). The formal derivative is of $s \mapsto \int_{B(0,s)} g$ with the **open** ball `Metric.ball`. The sphere $\partial B(s)$ has Lebesgue measure $0$, so the open and closed balls have the same integral for every $s$ and the two readings give the same function of $s$.
- **`HasDerivAt`.** The book says the derivative equals the sphere integral for almost every $r$; the formal statement is that the function has that derivative at $r$ (so it is differentiable there).
- **$n \ge 1$.** The book does not state a restriction. The formal statements assume $n \ne 0$ (`NeZero n`, as in the library) and this is necessary: for $n = 0$, $\mathbb{R}^0$ is a point and the sphere $\partial B(r)$ is empty for $r > 0$, so the right side of the formula is $0$ while the left side is $g(0)$. For $n = 1$, $\partial B(r) = \{\pm r\}$ and $\mathcal{H}^0$ is counting measure, so the formula says $\int_{\mathbb{R}} g = \int_0^\infty (g(r) + g(-r))\,dr$.
- **Centre.** The centre is the origin, as printed. A ball about another centre is the translate, and the formula for it follows by translation.
- **The measure.** $\mathcal{H}^{n-1}$ is the book's normalised Hausdorff measure; for the sphere, $\mathcal{H}^{n-1}(\partial B(r)) = n\,\alpha(n)\,r^{n-1}$, where $\alpha(n)$ is the volume of the unit ball. This is checked in the example below, and linked to Mathlib's `toSphere` in [[Sphere-Measure-Is-Hausdorff-Measure]].
- **Non-vacuity.** For $g = \mathbf{1}_{B(0,R)}$, $\int g = \alpha(n)R^n$, and $\int_{\partial B(r)} g\,d\mathcal{H}^{n-1} = n\alpha(n)r^{n-1}$ for $r < R$ and $0$ for $r > R$, whose integral over $(0,\infty)$ is $\alpha(n)R^n$. The derivative of $s \mapsto \alpha(n)\min(s,R)^n$ at $r \ne R$ is $n\alpha(n)r^{n-1}$ for $r < R$ and $0$ for $r > R$, the sphere integral.

## References

- [@evansgariepy2015, Theorem 3.12, p. 140] exact: stated there as here, with the integrability of the sphere integrals added as conclusions, the ball taken open, and $n \ge 1$ made explicit. Anchor: "Polar coordinates".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

**Lean:** `AnalysisBase.GeometricMeasure.integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure`, in `AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

```lean
AnalysisBase.GeometricMeasure.integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure
  {n : ℕ} [NeZero n] {g : EuclideanSpace ℝ (Fin n) → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
  (∀ᵐ (r : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      MeasureTheory.Integrable g
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1)).restrict (Metric.sphere 0 r))) ∧
    MeasureTheory.IntegrableOn
        (fun r =>
          ∫ (x : EuclideanSpace ℝ (Fin n)) in Metric.sphere 0 r,
            g x ∂MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1))
        (Set.Ioi 0) MeasureTheory.volume ∧
      ∫ (x : EuclideanSpace ℝ (Fin n)), g x =
        ∫ (r : ℝ) in Set.Ioi 0,
          ∫ (x : EuclideanSpace ℝ (Fin n)) in Metric.sphere 0 r,
            g x ∂MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1)
```

**Proof record:** [[Polar-Coordinates-Hausdorff-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
