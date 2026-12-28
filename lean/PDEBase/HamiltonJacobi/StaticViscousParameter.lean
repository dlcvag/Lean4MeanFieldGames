/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticExistence
import PDEBase.Elliptic.StaticViscousBernstein

/-!
# A bound on viscosity difference quotients

Comparison controls the difference of two static viscous solutions by the difference of their
viscosities and a bound on the Laplacian of either solution. This is a preliminary estimate for
the difference quotient route to the parameter derivative used in Tran's Theorem 1.47
(`Rate of convergence for static problem convex`, `chapter1-HJ.tex`, lines 2476–2482).
Existence of that derivative is not asserted here.
-/

open Set Metric
open scoped RealInnerProductSpace
open PDEBase.Parabolic PDEBase.Elliptic

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Two static viscous solutions differ by at most `|ε - δ| sup |Δv|`. The proof compares the
first solution with constant translates of the second. This supplies the uniform bound on
difference quotients needed before taking the parameter derivative in Tran's Theorem 1.47
(`chapter1-HJ.tex`, lines 2476–2482). -/
theorem static_viscous_parameter_lipschitz {n : ℕ} {H : Eucl n → Eucl n → ℝ}
    (hH : IsBoundedHamiltonian 3 H) {ε δ : ℝ} (hε : 0 < ε)
    {u v : Eucl n → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hv_bdd : ∃ C : ℝ, ∀ x, |v x| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ x, ‖gradient v x‖ ≤ G)
    (hu_eq : ∀ x, u x + H x (gradient u x) - ε * sbLap u x = 0)
    (hv_eq : ∀ x, v x + H x (gradient v x) - δ * sbLap v x = 0)
    {K : ℝ} (hK : ∀ x, |sbLap v x| ≤ K) :
    ∀ x, |u x - v x| ≤ |ε - δ| * K := by
  let A := |ε - δ| * K
  have hshift_bdd (c : ℝ) : ∃ C : ℝ, ∀ x, |v x + c| ≤ C := by
    obtain ⟨C, hC⟩ := hv_bdd
    exact ⟨C + |c|, fun x => (abs_add_le _ _).trans (add_le_add (hC x) le_rfl)⟩
  have hshift_grad (c : ℝ) : ∃ G : ℝ, ∀ x, ‖gradient (fun y => v y + c) x‖ ≤ G := by
    simpa only [gradient_add_const'] using hv_grad
  have hshift_lap (c : ℝ) (x : Eucl n) :
      sbLap (fun y => v y + c) x = sbLap v x := by
    have hD : fderiv ℝ (fun y => v y + c) = fderiv ℝ v :=
      funext fun _ => fderiv_add_const c
    simp only [sbLap, hD]
  have herr (x : Eucl n) : |(ε - δ) * sbLap v x| ≤ A := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _)
  have hupper := static_viscous_comparison hε hH.lipschitz_ball hu
    (hv.add contDiff_const) hu_bdd (hshift_bdd A) hu_grad (hshift_grad A)
    (fun x => (hu_eq x).le) (fun x => show 0 ≤ v x + A +
      H x (gradient (fun y => v y + A) x) - ε * sbLap (fun y => v y + A) x from by
        rw [gradient_add_const', hshift_lap]
        have he := hv_eq x
        have hb := (abs_le.mp (herr x)).2
        dsimp [A] at *
        nlinarith)
  have hlower := static_viscous_comparison hε hH.lipschitz_ball
    (hv.add contDiff_const) hu (hshift_bdd (-A)) hu_bdd (hshift_grad (-A)) hu_grad
    (fun x => show v x + -A + H x (gradient (fun y => v y + -A) x) -
      ε * sbLap (fun y => v y + -A) x ≤ 0 from by
        rw [gradient_add_const', hshift_lap]
        have he := hv_eq x
        have hb := (abs_le.mp (herr x)).1
        dsimp [A] at *
        nlinarith) (fun x => (hu_eq x).ge)
  intro x
  exact abs_le.mpr ⟨by linarith [hlower x], by linarith [hupper x]⟩

end PDEBase.HamiltonJacobi

end
