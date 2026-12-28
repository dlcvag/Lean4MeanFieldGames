# CYLINDER-POINCARE Report

## Summary

Completed `CYLINDER-POINCARE` on branch `work/CYLINDER-POINCARE` in
`~/WorkLocal/lean4mfg/delegated/CYLINDER-POINCARE`.

## Deliverables

1. **`docs/proposals/CYLINDER-POINCARE.md`**
   - States the exact note names (`Cylinder-Spatial-Poincare-Wirtinger`,
     `Cylinder-Poincare-Wirtinger`), readable mathematical statements, book sources with exact
     numbering and printed pages (`evansPartialDifferentialEquations2010`, §5.8.1, Theorem 1,
     printed p. 290 / PDF p. 305, and `brezisFunctionalAnalysisSobolev2010`, §9.8, Comment 3(A),
     printed pp. 312–313), and exact Lean 4 signatures in `namespace AnalysisBase.Sobolev` using
     only Mathlib and reviewed `Spec/` definitions.

2. **`lean/AnalysisBase/Sobolev/CylinderPoincare.lean`** (551 lines, zero `sorry`, zero warnings)
   - `ae_integral_smoothPeriodic_of_hasWeakSpaceDeriv`: tests `HasWeakSpaceDeriv i f g` against
     separated test functions `C1PeriodicTest.separated η hη ψ` (`η ∈ C_c^∞((0, T))`,
     `ψ : SmoothPeriodic d`) to obtain the spatial integration-by-parts equation on almost every
     time slice `t ∈ (0, T)`.
   - `ae_hasWeakDeriv_of_hasWeakSpaceDeriv`: uses second-countability (`SecondCountableTopology`) of
     `Lp ℝ 1 (torusMeasure d) × Lp ℝ 1 (torusMeasure d)` and
     `TopologicalSpace.isOpen_iUnion_countable` to reduce all `ψ : SmoothPeriodic d` to a countable
     subfamily and deduce `HasWeakDeriv i (fun x => f (t, x)) (fun x => g (t, x))` for almost every
     `t ∈ (0, T)`.
   - `torus_poincare_power`: extends `TorusPoincare.smooth_poincare_power` from smooth periodic
     functions to all `u : Torus.W1p d p` (`1 ≤ p < ∞`) by density (`TorusDensity.denseRange_ofSmooth`).
   - `cylinder_spatial_poincare_power` and **`cylinder_spatial_poincare_wirtinger`**
     (`Cylinder-Spatial-Poincare-Wirtinger`): integrates the slicewise power-form torus
     Poincaré–Wirtinger inequality over `t ∈ (0, T)` via Tonelli's theorem (`lintegral_prod`) and
     takes `p`-th roots to establish
     $$\|f - m\|_{L^p((0, T) \times \mathbb{T}^d)} \le d \sum_{i=1}^d \|g_i\|_{L^p((0, T) \times \mathbb{T}^d)}.$$
   - `cylinder_time_mean_poincare`: uses the canonical time representative
     (`HasWeakTimeDeriv.ae_eq_canonicalRep` and `norm_canonicalTimeRep_sub_le` at $p = 1$) to bound
     the oscillation of the spatial slice mean $m(t) - \bar{u}$ almost everywhere by
     $\|\partial_t f\|_{L^1((0, T) \times \mathbb{T}^d)}$ and hence in $L^p((0, T) \times \mathbb{T}^d)$
     by $T \|\partial_t f\|_{L^p((0, T) \times \mathbb{T}^d)}$.
   - `cylinder_poincare_wirtinger_sharp` and **`cylinder_poincare_wirtinger`**
     (`Cylinder-Poincare-Wirtinger`): combines `cylinder_time_mean_poincare` and
     `cylinder_spatial_poincare_wirtinger` via $u - \bar{u} = (m - \bar{u}) + (u - m)$ to prove both
     the sharp ungrouped inequality and the grouped bound with $C(d) = d + 1$:
     $$\|u - \bar{u}\|_{L^p((0, T) \times \mathbb{T}^d)} \le (d + 1)\left(T\|\partial_t u\|_{L^p} + \sum_{i=1}^d \|\partial_{x_i} u\|_{L^p}\right).$$

## Verification

- `lake build AnalysisBase.Sobolev.CylinderPoincare check_axioms`
- `lake exe check_axioms AnalysisBase.Sobolev.CylinderPoincare`
- `python3 tools/mfg.py check`
