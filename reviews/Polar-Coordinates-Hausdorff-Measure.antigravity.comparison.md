Verdict: PASS

## Source premises and quantifiers

Source: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), `literature/books/foundations/EvansGariepy2015.pdf`, Section 3.4.4, Theorem 3.12 ("Polar coordinates", printed p. 140):
- **Function:** Let $g : \mathbb{R}^n \to \mathbb{R}$ be $\mathcal{L}^n$-summable ($n \ge 1$ implicit in $\partial B(r)$ and $\mathcal{H}^{n-1}$).
- **Conclusion:**
  $$\int_{\mathbb{R}^n} g\, dx = \int_0^\infty \Big(\int_{\partial B(r)} g\, d\mathcal{H}^{n-1}\Big)\, dr,$$
  and in particular $\displaystyle \frac{d}{dr}\int_{B(r)} g\, dx = \int_{\partial B(r)} g\, d\mathcal{H}^{n-1}$ for $\mathcal{L}^1$-a.e. $r > 0$.

## Statement and note comparison

Checked against `vault/AnalysisBase/GeometricMeasure/Polar-Coordinates-Hausdorff-Measure.md` and `Challenges/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:26-44`:

- **Explicit `[NeZero n]`:** Matches the book's implicit $n \ge 1$ and is necessary because for $n = 0$, $\mathbb{R}^0$ is a point while every sphere `Metric.sphere 0 r` ($r > 0$) is empty, which would make the right side $0 \ne g(0)$.
- **Anti-junk integrability conclusions:** `integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure` explicitly concludes `∀ᵐ r ∂volume.restrict (Ioi 0), Integrable g (μHE[n - 1].restrict (Metric.sphere 0 r))` and `IntegrableOn (fun r => ∫ x in Metric.sphere 0 r, g x ∂μHE[n - 1]) (Ioi 0) volume`, ruling out Bochner integral junk `0` values.
- **Open ball `Metric.ball 0 s` vs. closed ball `B(r)`:** In `ae_hasDerivAt_integral_ball_eq_integral_sphere_euclideanHausdorffMeasure`, `Metric.ball (0 : 𝔼 n) s` agrees with the closed ball up to the sphere $\partial B(s)$, which has $\mathcal{L}^n$-measure `0`, so the function of $s$ is identical; `HasDerivAt` asserts existence of the derivative as well as its value.
- **Constants and witnesses:** No existential witnesses or hidden constants.
- **Non-vacuity and coherence:** Verified with $g = \mathbf{1}_{B(0, R)}$ ($\int g = \alpha(n) R^n$, sphere integrals $n \alpha(n) r^{n-1}$ for $r < R$ and $0$ for $r > R$). No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean dimension (`EvansGariepy2015`, Section 3.4, p. 126). |
| `[NeZero n]` | standing | Implicit standing restriction $n \ge 1$ in Theorem 3.12 (essential since $\partial B(r) = \emptyset$ for $n = 0$). |
| `{g : 𝔼 n → ℝ}` | source | Integrand $g : \mathbb{R}^n \to \mathbb{R}$ in Theorem 3.12 (printed p. 140). |
| `(hg : Integrable g volume)` | source | Hypothesis "$g : \mathbb{R}^n \to \mathbb{R}$ be $\mathcal{L}^n$-summable" (Theorem 3.12, p. 140). |
