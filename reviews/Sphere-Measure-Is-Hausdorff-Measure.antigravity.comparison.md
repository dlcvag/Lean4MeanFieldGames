Verdict: PASS

## Source reconstruction (`project-lemma`)

`Sphere-Measure-Is-Hausdorff-Measure` (`vault/AnalysisBase/GeometricMeasure/Sphere-Measure-Is-Hausdorff-Measure.md`) carries the tag `project-lemma` and cites `evansgariepy2015` (Theorem 3.12, p. 140) as related background: the book does not state this bridge identity, which identifies Mathlib's unit sphere measure `(volume : Measure (𝔼 n)).toSphere` (`Measure.toSphere_apply'`, $\sigma(S) = n\,\mathcal{L}^n(\{t u : 0 < t < 1,\ u \in S\})$) with $\mathcal{H}^{n-1}$ restricted to `Metric.sphere 0 r` for $n \ge 1$ and $r > 0$.

## Proof sketch

1. For $r = 1$ and any measurable $S \subseteq \mathbb{S}^{n-1}$, consider the cone $C = \{t u : 0 < t < 1,\ u \in S\} \subseteq \mathbb{R}^n$. By the coarea formula (`[[Coarea-Formula-Lipschitz]]`) applied to $f(x) = \lvert x\rvert$ (where $\lvert Df(x)\rvert = 1$ off $0$ and $C \cap \partial B(s) = s S$ for $0 < s < 1$),
   $$\mathcal{L}^n(C) = \int_0^1 \mathcal{H}^{n-1}(s S)\, ds = \mathcal{H}^{n-1}(S) \int_0^1 s^{n-1}\, ds = \frac{1}{n}\mathcal{H}^{n-1}(S)$$
   via Hausdorff scaling (`Measure.euclideanHausdorffMeasure_smul₀`). Since $\sigma(S) = n\,\mathcal{L}^n(C)$, $\sigma(S) = \mathcal{H}^{n-1}(S)$ on $\mathbb{S}^{n-1}$, hence $\mathcal{H}^{n-1}|_{\mathbb{S}^{n-1}}$ equals the pushforward of $\sigma$ into $\mathbb{R}^n$.
2. For arbitrary $r > 0$, scaling by $r$ via `euclideanHausdorffMeasure_smul₀` gives $\mathcal{H}^{n-1}|_{\partial B(r)} = r^{n-1} \cdot (u \mapsto r u)_* \sigma$.

## Statement and note comparison

Checked against `vault/AnalysisBase/GeometricMeasure/Sphere-Measure-Is-Hausdorff-Measure.md` and `Challenges/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:50-56`:

- **Dimension and positivity hypotheses:** `[NeZero n]` ($n \ge 1$) matches `[[Polar-Coordinates-Hausdorff-Measure]]`; `hr : 0 < r` is essential because at $r = 0, n = 1$, $\mathcal{H}^0|_{\{0\}}$ is a single Dirac mass whereas $0^0 \cdot (u \mapsto 0)_* \sigma$ has total mass $\sigma(S^0) = 2$.
- **Natural subtraction `n - 1`:** Exact since `[NeZero n]` guarantees $1 \le n$.
- **Restriction and ambient space:** Both sides are measures on `EuclideanSpace ℝ (Fin n)` supported on `Metric.sphere 0 r`.
- **Constants and witnesses:** No existential witnesses or hidden constants.
- **Non-vacuity and coherence:** Verified for $n = 1$ ($\sigma(S^0) = 2$, unit mass at each of $\pm r$) and $n = 2$ (circle of radius $r$ has mass $2\pi r$). No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | ruled (plan.md section 7) | Ambient Euclidean dimension in this `project-lemma` bridging Theorem 3.12 and Mathlib. |
| `[NeZero n]` | ruled (plan.md section 7) | Enforces $n \ge 1$ matching `[[Polar-Coordinates-Hausdorff-Measure]]` and making `n - 1` non-degenerate. |
| `{r : ℝ}` | ruled (plan.md section 7) | Sphere radius $r \in \mathbb{R}$. |
| `(hr : 0 < r)` | ruled (plan.md section 7) | Positivity $r > 0$ (necessary since the equality fails at $r = 0, n = 1$). |
