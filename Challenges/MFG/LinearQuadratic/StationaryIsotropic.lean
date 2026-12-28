/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Stationary isotropic Gaussian-quadratic and ergodic LQG mean-field games in `ℝᵈ`

Targets for `MFG.LinearQuadratic.StationaryIsotropic`: Gibbs–Boltzmann stationary Fokker–Planck
identity, explicit existence and parameter characterization for the stationary Gaussian-quadratic
MFG (`GPV` §2.3, eq. (2.8), p. 16), explicit existence and classification of isotropic ergodic LQG
MFG equilibria (`MR2928378`, `BP`), and the Lasry–Lions pairing identity for empirical-mean
quadratic coupling.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace MFG.LinearQuadratic

/-- Pointwise zero-flux and classical stationary Fokker–Planck identity
`-ν Δm - div(m ∇u) = 0` on `ℝᵈ` for any `C²` potential `u` and its Gibbs–Boltzmann density
`m(x) = c exp(-u(x) / ν)`. -/
theorem gaussian_boltzmann_stationary_fp {d : ℕ} {ν : ℝ} (hν : 0 < ν) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => c * Real.exp (-u x / ν)
    ContDiff ℝ 2 m ∧
      (∀ x, ν • gradient m x + m x • gradient u x = 0) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- Explicit classical Gaussian-quadratic solution `(u, m, Hbar)` in `ℝᵈ` (`d ≥ 1`) to the
stationary second-order MFG system with quadratic Hamiltonian, confining quadratic potential
`β ‖x‖²` (`β < 0`), and logarithmic coupling `σ log m`. -/
theorem stationary_gaussian_quadratic_mfg_exists {d : ℕ} (hd : 0 < d) {ν σ β : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hβ : β < 0) :
    let α : ℝ := (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν)
    let μ : ℝ := (α / (Real.pi * ν)) ^ ((d : ℝ) / 2)
    let Hbar : ℝ := -2 * ν * (d : ℝ) * α - σ * Real.log μ
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
    0 < α ∧
      2 * α ^ 2 + (σ / ν) * α + β = 0 ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- Necessary and sufficient condition (`β < 0`) and parameter uniqueness for normalized positive
Gaussian-quadratic solutions on `ℝᵈ` (`d ≥ 1`). -/
theorem stationary_gaussian_quadratic_mfg_iff {d : ℕ} (hd : 0 < d) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (β : ℝ) :
    ((∃ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) ∧
        Integrable m ∧
        (∫ x, m x) = 1 ∧
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar)) ↔
      β < 0) ∧
    (∀ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) →
        Integrable m →
        (∫ x, m x) = 1 →
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) →
        α = (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) ∧
          μ = (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) ∧
          Hbar = -2 * ν * (d : ℝ) * α - σ * Real.log μ) := by
  sorry

/-- Explicit stationary (ergodic) isotropic LQG mean-field game equilibrium `(u, m, lam)` in `ℝᵈ`
(`d ≥ 1`) with nonlocal empirical-mean quadratic coupling whenever `0 < q + κ`. -/
theorem ergodic_lqg_mfg_isotropic_exists {d : ℕ} (hd : 0 < d) {ν q κ : ℝ}
    (hν : 0 < ν) (hqκ : 0 < q + κ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let p : ℝ := Real.sqrt (q + κ)
    let lam : ℝ := ν * (d : ℝ) * p
    let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - x₀‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - x₀‖ ^ 2)
    ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      Integrable (fun x => m x • x) ∧
      (∫ x, m x • x) = x₀ ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
          (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  sorry

/-- Exact Lasry–Lions pairing identity for the quadratic empirical-mean coupling
`(κ / 2) ‖x - m̄‖²` on `ℝᵈ`. -/
theorem mean_quadratic_coupling_lasry_lions_identity {d : ℕ} (κ : ℝ)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm₁ : Integrable m₁) (hm₂ : Integrable m₂)
    (h1₁ : (∫ x, m₁ x) = 1) (h1₂ : (∫ x, m₂ x) = 1)
    (hxm₁ : Integrable (fun x => m₁ x • x)) (hxm₂ : Integrable (fun x => m₂ x • x)) :
    let bar_m₁ : EuclideanSpace ℝ (Fin d) := ∫ x, m₁ x • x
    let bar_m₂ : EuclideanSpace ℝ (Fin d) := ∫ x, m₂ x • x
    Integrable (fun x =>
      ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) ∧
    (∫ x, ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) =
      -κ * ‖bar_m₁ - bar_m₂‖ ^ 2 := by
  sorry

/-- Complete classification of centered quadratic-Gaussian equilibria `(u, m, lam)` for the
ergodic LQG mean-field game in `ℝᵈ` (`d ≥ 1`). -/
theorem ergodic_lqg_mfg_equilibrium_iff {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
    (q κ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
     let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - c‖ ^ 2
     let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - c‖ ^ 2)
     ∀ x,
       -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
         (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
         (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ↔
      (0 < q + κ ∧ p = Real.sqrt (q + κ) ∧ q • (c - x₀) = 0 ∧ lam = ν * (d : ℝ) * p) := by
  sorry

end MFG.LinearQuadratic
