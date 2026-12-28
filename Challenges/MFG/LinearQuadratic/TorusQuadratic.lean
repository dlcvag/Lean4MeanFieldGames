/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Explicit stationary quadratic-Gibbs, Hopf–Cole, and uniqueness theorems on the torus

Targets for `MFG.LinearQuadratic.TorusQuadratic`: first-order and second-order stationary
quadratic-Gibbs solutions on the torus, the quadratic Hopf–Cole Fokker–Planck reduction, and
classical stationary Lasry–Lions uniqueness (`GPV` §1.1.5, §2.1–§2.3, §6.1).
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace MFG.LinearQuadratic

/-- Explicit smooth periodic solution `(u, m, Hbar)` to the stationary first-order quadratic
mean-field game on the torus with conservative drift `∇ψ` and logarithmic coupling `log m`. -/
theorem torus_first_order_quadratic_gibbs_exists {d : ℕ}
    {V ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_smooth : ContDiff ℝ ∞ V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => -ψ x + ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d,
        Real.exp (V y - (1 / 2 : ℝ) * ‖gradient ψ y‖ ^ 2)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (V x - (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2)
    let Hbar : ℝ := Real.log Z
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + ⟪gradient ψ x, gradient u x⟫ + V x =
          Real.log (m x) + Hbar) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m y • (gradient u y + gradient ψ y)) x).toLinearMap = 0) := by
  sorry

/-- Explicit smooth periodic solution `(u, m, Hbar)` and matched potential `V` for the reversible
second-order stationary quadratic mean-field game on the torus with viscosity `ν > 0` and
logarithmic coupling `σ log m`. -/
theorem torus_second_order_quadratic_gibbs_exists {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => ψ x - ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d, Real.exp (-ψ y / ν)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (-ψ x / ν)
    let Hbar : ℝ := σ * Real.log Z
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x =>
        ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient ψ) x).toLinearMap -
          (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 - (σ / ν) * ψ x
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      ContDiff ℝ ∞ V ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      AnalysisBase.Domains.IsPeriodic V ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + V x = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- Quadratic Hopf–Cole reduction on the torus: if `C²` periodic functions `(u, v)` solve the
coupled semilinear elliptic system, then `m = exp((v - u) / 2)` is `C²`, periodic, and strictly
positive, and `(u, m)` solves the stationary quadratic HJB–Fokker–Planck system with drift
`P + ∇u`. -/
theorem torus_quadratic_hopf_cole_fp_reduction {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_per : AnalysisBase.Domains.IsPeriodic u) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hu_eq : ∀ x,
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = (v x - u x) / 2)
    (hv_eq : ∀ x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient v) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient v x‖ ^ 2 + V x = (v x - u x) / 2) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp ((v x - u x) / 2)
    ContDiff ℝ 2 m ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = Real.log (m x)) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • (P + gradient u y)) x).toLinearMap = 0) := by
  sorry

/-- Classical stationary Lasry–Lions uniqueness on the torus for first- and second-order (`ν ≥ 0`)
quadratic mean-field games with drift `P`, potential `V`, and strictly Lasry–Lions monotone
coupling `F`. -/
theorem torus_quadratic_mfg_uniqueness {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hm₁ : ContDiff ℝ ∞ m₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
    (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
    (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
    (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hm₁_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₁ x) = 1)
    (hm₂_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₂ x) = 1)
    (hu₁_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₁ x) = 0)
    (hu₂_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₂ x) = 0)
    (hhjb₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₁) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₁ x‖ ^ 2 + V x = F m₁ x + Hbar₁)
    (hhjb₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₂) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₂ x‖ ^ 2 + V x = F m₂ x + Hbar₂)
    (hfp₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₁) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₁ y • (P + gradient u₁ y)) x).toLinearMap = 0)
    (hfp₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₂) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₂ y • (P + gradient u₂ y)) x).toLinearMap = 0)
    (hmon : m₁ ≠ m₂ →
      0 < ∫ x in AnalysisBase.Domains.euclideanCell d, (F m₁ x - F m₂ x) * (m₁ x - m₂ x)) :
    m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂ := by
  sorry

end MFG.LinearQuadratic
