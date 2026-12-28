/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: comparison and uniqueness for periodic viscosity solutions

Targets from `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`: for a `C²` Hamiltonian that is
`ℤ^d`-periodic in `x`, and continuous `ℤ^d`-periodic viscosity sub- and supersolutions of
`w_t + H(x, D_x w) = 0` on `(0, T) × ℝ^d` with ordered initial data, comparison holds when
one of them is spatially Lipschitz, with no growth condition on `H`; hence uniqueness.
-/

open Set

namespace PDEBase.HamiltonJacobi

/-- **Periodic viscosity comparison, Lipschitz subsolution.** Let `H : E → E → ℝ` be `C²` and
`ℤ^d`-periodic in its first argument, and let `u, v : ℝ × E → ℝ` be continuous on `[0, T] × E`
and `ℤ^d`-periodic in space at each time. If `u` is a viscosity subsolution and `v` a viscosity
supersolution of `w_t + H(x, D_x w) = 0` on `(0, T) × E`, `u(0, ·) ≤ v(0, ·)`, and `u(t, ·)` is
`C_L`-Lipschitz for every `t ∈ [0, T]`, then `u ≤ v` on `[0, T] × E`. -/
theorem periodic_viscosity_le_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ v (t, x) := by
  sorry

/-- **Periodic viscosity comparison, Lipschitz supersolution.** The statement of
`periodic_viscosity_le_of_lip_left`, with the supersolution `v` spatially `C_L`-Lipschitz in place
of the subsolution. It follows by negation: `-v` is a subsolution for `-H(x, -p)`. -/
theorem periodic_viscosity_le_of_lip_right {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sub : IsViscositySubsolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sup : IsViscositySupersolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hv_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |v (t, x) - v (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ v (t, x) := by
  sorry

/-- **Periodic viscosity uniqueness.** Let `H` be `C²` and `ℤ^d`-periodic in `x`, and let `u`, `v`
be continuous `ℤ^d`-periodic viscosity solutions of `w_t + H(x, D_x w) = 0` on `(0, T) × E`,
continuous on `[0, T] × E`, with `u(0, ·) = v(0, ·)`. If `u(t, ·)` is `C_L`-Lipschitz for every
`t ∈ [0, T]`, then `v = u` on `[0, T] × E`. -/
theorem periodic_viscosity_unique_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x)))
    (hv_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (t, x)))
    (hu_sol : IsViscositySolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
    (hv_sol : IsViscositySolution (Ioo 0 T)
      (fun _ x p ↦ H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = v (0, x))
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hu_lip : ∀ t ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), v (t, x) = u (t, x) := by
  sorry

end PDEBase.HamiltonJacobi
