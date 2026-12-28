# Fidelity comparison: `AG-Outward-Normal`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Outward-Normal.md`
- **Lean declarations:** `CrowdCollision.chartNormal` and `CrowdCollision.IsOutwardNormal` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (lines 360–379) and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean` (lines 382–401)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 lines 362–369, Assumption A2 lines 611–620, and Proposition 5.8 lines 1942–1956)
- **Fingerprint:** `cdf4a60f10114cbdad97905a1d0ac97434c12f7187971ad14a4643678176a067`

## Premises reconstructed from the source

From Section 2 (lines 362–369), Assumption A2 (`ass:dense_boundary`, lines 611–620), and Proposition 5.8 (`prop:dense_smooth_optimality`, lines 1942–1956):

- $\Omega \subset \mathbb{R}^2$ is a bounded domain with Lipschitz boundary $\Gamma = \partial\Omega$ and arclength measure $ds$ ($\mathcal{H}^1$ on the Euclidean plane).
- Along $\Gamma$, $\nu = (\nu_1, \nu_2)$ denotes the outer unit normal vector field, defined $ds$-a.e. on $\Gamma$.
- In a local Euclidean rigid-motion chart $e : \mathbb{R}^2 \to \mathbb{R}^2$ in which $\Omega$ near a boundary point is the epigraph $\{y \in \mathbb{R}^2 : \varphi(y_2) < y_1\}$ of a Lipschitz function $\varphi : \mathbb{R} \to \mathbb{R}$ (matching `HasLipschitzBoundary` where coordinate 0 is $y_1$ and coordinate 1 is $y_2$), the boundary is $s \mapsto (\varphi(s), s)$ with tangent $(\varphi'(s), 1)$ (defined a.e. by Rademacher's theorem). Because the domain lies on the side $y_1 > \varphi(y_2)$, the outward unit normal in chart coordinates is $(-1, \varphi'(s)) / \sqrt{1 + \varphi'(s)^2}$, pulled back to $\mathbb{R}^2$ by the inverse of the linear part of $e$.

## Lean definitions

```lean
def chartNormal (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (y : Plane) : Plane :=
  e.linearIsometryEquiv.symm
    ((√(1 + deriv φ ((e y) 1) ^ 2))⁻¹ • !₂[-1, deriv φ ((e y) 1)])

def IsOutwardNormal (Ω : Set (ℝ × ℝ)) (ν : Plane → Plane) : Prop :=
  Measurable ν ∧ ∀ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ) (x : ℝ × ℝ),
    LipschitzWith L φ → 0 < r →
    e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) =
      {y : Plane | φ (y 1) < y 0} ∩ e '' Metric.ball (toPlane x) r →
    ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      y ∈ Metric.ball (toPlane x) r → ν y = chartNormal e φ y
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `chartNormal`: `(e : Plane ≃ᵃⁱ[ℝ] Plane)` | typing | Euclidean rigid motion of the local Lipschitz graph chart (`docs/SPEC_CHANGES.md`, 10 December 2026; Assumption A2, line 614). |
| `chartNormal`: `(φ : ℝ → ℝ)` | typing | Local Lipschitz boundary graph function. |
| `chartNormal`: `(y : Plane)` | typing | Evaluation point in the Euclidean plane. |
| `IsOutwardNormal`: `(Ω : Set (ℝ × ℝ))` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Section 2, line 362; Proposition 5.8, line 1944). |
| `IsOutwardNormal`: `(ν : Plane → Plane)` | typing | Candidate outward unit normal vector field $\nu$ on the Euclidean plane (Section 2, line 365; Proposition 5.8, line 1953). |

## Definition audit

1. **Body — PASS.**
   - In `chartNormal`, the chart representation `{y : Plane | φ (y 1) < y 0}` puts coordinate `0` as the inward normal direction and coordinate `1` as the graph parameter `s = (e y) 1`. Thus the tangent vector to `s ↦ !₂[φ s, s]` is `!₂[φ' s, 1]`, which is orthogonal to `!₂[-1, φ' s]`, while `!₂[-1, φ' s]` has negative inner product (`-1`) with the inward vector `!₂[1, 0]`, so it points outward. Dividing by `√(1 + deriv φ ((e y) 1) ^ 2)` (always `≥ 1`) produces a Euclidean unit vector, and applying `e.linearIsometryEquiv.symm` maps the chart's outward unit normal back to the original plane (preserving both unit length and outward orientation even when `e` is a reflection).
   - In `IsOutwardNormal`, `Measurable ν` asks for Borel measurability, and the universal quantifier over fitting Lipschitz graph charts `(e, φ, L, r, x)` requires `ν y = chartNormal e φ y` for `arclength`-almost every `y ∈ frontier (toPlane '' Ω) ∩ Metric.ball (toPlane x) r`. Since `toPlane` is a homeomorphism, `frontier (toPlane '' Ω) = toPlane '' (frontier Ω)`. This is the exact 2D specialization of `AnalysisBase.Domains.IsOutwardNormal`.
2. **Carrier / type — PASS.**
   - Using `Plane` (`EuclideanSpace ℝ (Fin 2)`) rather than `ℝ × ℝ` (which carries the sup norm in Mathlib) ensures that `Metric.ball`, `e : Plane ≃ᵃⁱ[ℝ] Plane`, `arclength : Measure Plane`, and Euclidean unit length of `ν` all use the Euclidean metric (`docs/SPEC_CHANGES.md`, 10 December 2026). Quantifying `x : ℝ × ℝ` with `toPlane x` ranges over all of `Plane` since `toPlane` is bijective.
3. **Well-definedness / independence of representatives — PASS.**
   - `chartNormal` is an explicit formula in its chart parameters `(e, φ)`.
   - `IsOutwardNormal Ω ν` quantifies universally over all fitting charts `(e, φ, L, r, x)`. On a bounded Lipschitz domain (`HasLipschitzBoundary Ω`), any two fitting charts agree `arclength`-a.e. on the overlap of their chart balls (as proved in `AnalysisBase.Domains.LipschitzChart.Fits.ae_outwardNormal_eq`), so the predicate is independent of any choice of atlas and determines `ν` uniquely up to an `arclength`-null subset of `Γ` (`AnalysisBase.Domains.IsOutwardNormal.ae_eq`).
4. **Characterization vs consistency — PASS.**
   - On every bounded Lipschitz domain `Ω` (in particular under Assumption A2), `IsOutwardNormal Ω ν` characterizes the outward unit normal up to `arclength`-null sets on `Γ` and values off `Γ`: a Borel-measurable outward unit normal exists (`AnalysisBase.Domains.exists_isOutwardNormal`), any two agree `arclength`-a.e. on `Γ`, and any satisfying `ν` has Euclidean norm `1` `arclength`-a.e. on `Γ` (`AnalysisBase.Domains.IsOutwardNormal.ae_norm_eq_one`) and points outward. Outside Lipschitz boundary points (or when `frontier Ω = ∅`), `IsOutwardNormal` imposes no chart constraint there; this scope is stated explicitly in `AG-Outward-Normal.md` (line 23).
5. **Arbitrary choices and junk values — PASS.**
   - Neither definition uses `Classical.choose`.
   - `chartNormal` uses `deriv φ ((e y) 1)`, which defaults to `0` where `φ` is not differentiable (yielding the unit vector `e.linearIsometryEquiv.symm !₂[-1, 0]`). For `LipschitzWith L φ`, Rademacher's theorem ensures non-differentiability occurs on a 1D Lebesgue-null set, whose image under the Lipschitz graph parameterization `s ↦ e.symm !₂[φ s, s]` has zero 1D Hausdorff measure (`arclength`), so `IsOutwardNormal` is completely insensitive to `deriv`'s default value.
6. **Spec match and mechanical checks — PASS.**
   - `MainTheorems.lean` and `Spec/Definitions.lean` contain identical definitions. `mfg.py coherence` reports 0 problems on this branch, and no 0-argument `Prop` declarations are involved.

Verdict: PASS
