/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.TorusVectorCalculus

/-!
# Challenge: vector calculus on the periodic cell and the Piola identity

Target statements for `AnalysisBase.Domains.TorusVectorCalculus`: the divergence theorem on the
periodic cell, the two Eulerian transport rules `d/dt ∫ f = ∫ (D_t f + f div v)` and
`d/dt ∫ m f = ∫ m D_t f` (the latter along the continuity equation), the divergence commutator
`D_t (div v) = div (D_t v) - tr ((Dv)²)`, and the Piola identity for the cofactor matrix.
-/

open Set
open scoped ContDiff Matrix

namespace AnalysisBase.Domains

noncomputable section

section Targets

variable {d : ℕ}

/-- The divergence theorem on the periodic cell: a `C¹` periodic vector field has divergence
with zero integral. -/
theorem integral_divVec_eq_zero {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hp : IsPeriodic F) :
    ∫ x in euclideanCell d, divVec F x = 0 := by
  sorry

/-- First Eulerian transport rule on the cell:
`d/dt ∫ f = ∫ (D_t f + f div v)` for `C¹` periodic `f` and `v`. -/
theorem deriv_integral_cell_eq_matDeriv_add_div {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hf_per : ∀ t ∈ I, IsPeriodic (f t)) (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ => ∫ x in euclideanCell d, f τ x) t =
      ∫ x in euclideanCell d, (matDeriv f v t x + f t x * divVec (v t) x) := by
  sorry

/-- Second Eulerian transport rule on the cell: along the continuity equation,
`d/dt ∫ m f = ∫ m D_t f`. -/
theorem deriv_integral_cell_mul_matDeriv {m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hI : IsOpen I)
    (hm : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, IsPeriodic (m t)) (hf_per : ∀ t ∈ I, IsPeriodic (f t))
    (hv_per : ∀ t ∈ I, IsPeriodic (v t))
    (hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ => ∫ x in euclideanCell d, m τ x * f τ x) t =
      ∫ x in euclideanCell d, m t x * matDeriv f v t x := by
  sorry

/-- Divergence commutator: for `C²` `v`,
`D_t (div v) = div (D_t v) - tr ((Dv)²)`. -/
theorem matDeriv_divVec {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {I : Set ℝ}
    (hI : IsOpen I)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin d)) :
    matDeriv (fun τ y => divVec (v τ) y) v t x =
      divVec (matDerivVec v v t) x - (jac v t x * jac v t x).trace := by
  sorry

/-- The Piola identity: for a `C²` map `Y : ℝᵈ → ℝᵈ` with Jacobian matrix
`J(a)_{r, c} = ∂_c Y_r(a)`, the rows of the cofactor matrix are divergence free:
`∑ⱼ ∂_j ((J a).adjugate j i) = 0` for every `i` and every point. -/
theorem piola_identity {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : ContDiff ℝ 2 Y) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let J : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun a => Matrix.of (fun r c => partialDeriv c (fun y => Y y r) a)
    ∑ j : Fin d, partialDeriv j (fun a => (J a).adjugate j i) x = 0 := by
  sorry

end Targets

end

end AnalysisBase.Domains
