/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.TorusVectorCalculus

/-!
# Challenge: smooth displacement convexity on the periodic cell

Targets from `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`: for a positive `C^∞` periodic
density `m` solving the continuity equation `∂ₜ m + div (m v) = 0` with a `C^∞` periodic field
`v`, the first and second derivatives of `t ↦ ∫ U (m t x) dx` over the unit cell, and McCann's
criterion for its convexity along zero-acceleration flows. The statements are those proved, with
`sorry` for their proofs.
-/

open Set
open scoped ContDiff Matrix

noncomputable section

namespace PDEBase.FokkerPlanck

open AnalysisBase.Domains

section Setting

variable {d : ℕ} {I : Set ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The first derivative `𝒰'(t) = - ∫ P(m) div v`, stated for a density `m` and a field `v`
that are `C^∞`, periodic, with `m > 0` and the continuity equation. -/
theorem deriv_integral_comp_density {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0))
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    let P : ℝ → ℝ := fun r => r * deriv U r - U r
    deriv (fun τ => ∫ x in euclideanCell d, U (m τ x)) t =
      - ∫ x in euclideanCell d, P (m t x) * divVec (v t) x := by
  sorry

/-- **Second derivative of the density functional.** With `P(r) = r U'(r) - U(r)`,
`S = Dv`, `θ = div v` and `a = D_t v`,
`𝒰''(t) = ∫ (P(m) tr S² + (m P'(m) - P(m)) θ² + P'(m) Dm · a)`. -/
theorem deriv2_integral_comp_density {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0))
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    let P : ℝ → ℝ := fun r => r * deriv U r - U r
    let theta : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y => divVec (v τ) y
    deriv (deriv (fun τ => ∫ x in euclideanCell d, U (m τ x))) t =
      ∫ x in euclideanCell d,
        (P (m t x) * (jac v t x * jac v t x).trace +
         (m t x * deriv P (m t x) - P (m t x)) * (theta t x) ^ 2 +
         deriv P (m t x) * ∑ i : Fin d, partialDeriv i (m t) x * matDerivVec v v t x i) := by
  sorry

/-- **McCann's displacement-convexity criterion** for zero-acceleration flows: if `1 ≤ d`,
`P ≥ 0`, `m P' ≥ (1 - 1/d) P`, `Dv` is symmetric and `D_t v = 0`, then
`t ↦ ∫ U(m(t, x)) dx` is convex on the interval `I`. -/
theorem mccann_convex_geodesic (hd : 1 ≤ d) {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioi 0))
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    (hS_symm : ∀ t ∈ I, ∀ x, (jac v t x).IsSymm)
    (ha_zero : ∀ t ∈ I, ∀ x i, matDerivVec v v t x i = 0)
    (hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r)
    (hMcCann : ∀ r > 0, (1 - 1 / (d : ℝ)) * (r * deriv U r - U r) ≤
      r * deriv (fun s => s * deriv U s - U s) r) :
    ConvexOn ℝ I (fun t => ∫ x in euclideanCell d, U (m t x)) := by
  sorry

end Setting

end PDEBase.FokkerPlanck
