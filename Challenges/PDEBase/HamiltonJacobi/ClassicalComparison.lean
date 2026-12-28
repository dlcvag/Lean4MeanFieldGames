/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Classical comparison principle for viscous Hamilton–Jacobi equations on the torus

Comparison principles (autonomous and time-dependent) and uniqueness for classical spatially
periodic solutions of viscous Hamilton–Jacobi equations on the torus model over `[0, T]`.
-/

open Set

namespace PDEBase.HamiltonJacobi

/-- Classical comparison principle for time-dependent Hamilton–Jacobi equations on the torus. -/
theorem viscous_hj_classical_comparison_timeDependent {d : ℕ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => u (x, s)) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => v (x, s)) t)
    (hpde : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => v (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x ≤
      -deriv (fun s => u (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hT_le : ∀ x, v (x, T) ≤ u (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v (x, t) ≤ u (x, t) := by
  sorry

/-- Classical comparison principle for autonomous viscous Hamilton–Jacobi equations on the torus. -/
theorem viscous_hj_classical_comparison {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ico 0 T,
      DifferentiableWithinAt ℝ (fun s => u (x, s)) (Set.Ico 0 T) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ico 0 T,
      DifferentiableWithinAt ℝ (fun s => v (x, s)) (Set.Ico 0 T) t)
    (hsup : ∀ x, ∀ t ∈ Set.Ico 0 T,
      0 ≤ -derivWithin (fun s => u (x, s)) (Set.Ico 0 T) t +
        H x (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hsub : ∀ x, ∀ t ∈ Set.Ico 0 T,
      -derivWithin (fun s => v (x, s)) (Set.Ico 0 T) t +
        H x (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x ≤ 0)
    (hT_le : ∀ x, v (x, T) ≤ u (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v (x, t) ≤ u (x, t) := by
  sorry

/-- Uniqueness of classical solutions to viscous Hamilton–Jacobi equations on the torus. -/
theorem viscous_hj_classical_uniqueness {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => u (x, s)) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => v (x, s)) t)
    (hu_eq : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => u (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      ε * ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hv_eq : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => v (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) =
      ε * ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x)
    (hT_eq : ∀ x, u (x, T) = v (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u (x, t) = v (x, t) := by
  sorry

end PDEBase.HamiltonJacobi
