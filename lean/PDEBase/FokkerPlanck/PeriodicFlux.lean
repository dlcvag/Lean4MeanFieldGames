/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen

/-!
# Periodic flux lemma

A divergence has zero integral over the periodic cell when each component of the flux is `C¹`
and periodic. Both mass-conservation theorems for the Fokker–Planck equation reduce their
spatial slice to this fact.
-/

open MeasureTheory Set Finset

namespace PDEBase.FokkerPlanck.PeriodicFlux

/-- The divergence of a coordinate family of `C¹` periodic fluxes has zero integral over the
unit cell. Integrability of each term is checked before the finite sum is commuted with the
integral. -/
theorem integral_sum_partialDeriv_eq_zero {d : ℕ}
    {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ∀ i, ContDiff ℝ 1 (F i))
    (hF_per : ∀ i, AnalysisBase.Domains.IsPeriodic (F i)) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
      ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (F i) x) = 0 := by
  have hint : ∀ i ∈ (univ : Finset (Fin d)),
      IntegrableOn (fun x => AnalysisBase.Domains.partialDeriv i (F i) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((hF_cd i).continuous_fderiv (by decide)).clm_apply continuous_const)
  rw [integral_finsetSum univ hint]
  exact Finset.sum_eq_zero fun i _ =>
    AnalysisBase.Sobolev.CylinderGreen.integral_partialDeriv_eq_zero_c1 (hF_cd i) (hF_per i) i

end PDEBase.FokkerPlanck.PeriodicFlux
