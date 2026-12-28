/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import MFG.Spec.Uniqueness.Basic
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: targets of `MFG.Uniqueness.StationaryValue`

Public targets of `MFG.Uniqueness.StationaryValue`, with statements copied verbatim from the
production theorems. Every definition used is in `Spec/`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Uniqueness

/-- **Periodic global maximum test for `C²` functions** (used in Gomes–Pimentel–Voskanyan 2016,
Proposition 3.1, printed p. 19; a project lemma, not printed in Evans):
every `ℤ^d`-periodic `C²` function `w` on `ℝ^d` attains its global maximum at a point
`x₀ ∈ euclideanCell d` where `spatialGrad w x₀ = 0` and `spatialLaplacian w x₀ ≤ 0`. -/
theorem periodic_max_grad_zero_laplacian_nonpos {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw_per : IsPeriodic w) (hw_reg : ContDiff ℝ 2 w) :
    ∃ x₀ ∈ euclideanCell d,
      (∀ x, w x ≤ w x₀) ∧ spatialGrad w x₀ = 0 ∧ spatialLaplacian w x₀ ≤ 0 := by
  sorry

/-- **Comparison principle for stationary discounted HJB equations on the torus**
(Evans, *Partial Differential Equations*, 2nd ed., §10.4, Problems 10–11, printed p. 605):
if `γ > 0`, `ν ≥ 0`, and `u₁, u₂ ∈ C²_per(ℝ^d)` satisfy
`γ u₁ - ν Δu₁ + H(x, Du₁) ≤ γ u₂ - ν Δu₂ + H(x, Du₂)` everywhere, then `u₁ ≤ u₂` everywhere. -/
theorem stationary_discounted_hjb_comparison {d : ℕ}
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hsub : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) ≤
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x)) :
    ∀ x, u₁ x ≤ u₂ x := by
  sorry

/-- **Uniqueness of classical solutions to stationary discounted HJB equations on the torus**
(Evans, *Partial Differential Equations*, 2nd ed., §10.4, Problems 10–11, printed p. 605):
for `γ > 0` and `ν ≥ 0`, `γ u - ν Δu + H(x, Du) = V(x)` admits at most one `C²` periodic
solution. -/
theorem stationary_discounted_hjb_unique {d : ℕ}
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hHJB₁ : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) = V x)
    (hHJB₂ : ∀ x, γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) = V x) :
    u₁ = u₂ := by
  sorry

/-- **Uniqueness of the ergodic constant for stationary HJB equations on the torus**
(stationary counterpart of Gomes–Pimentel–Voskanyan 2016, eqs. (1.3) and (3.2), printed pp. 9, 19):
if `ν ≥ 0` and `(u₁, lam₁)`, `(u₂, lam₂)` are `C²` periodic solutions of
`-ν Δu + H(x, Du) + lam = V(x)`, then `lam₁ = lam₂`. -/
theorem stationary_ergodic_hjb_unique_lambda {d : ℕ}
    {ν : ℝ} (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) + lam₂ = V x) :
    lam₁ = lam₂ := by
  sorry

/-- **Full stationary MFG uniqueness of `(m, λ, Du, u mod ℝ)`** (`plan.md` §14, Representative MFG
Target; stationary counterpart of Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13):
under `ν ≥ 0`, positive densities `m₁, m₂ > 0`, strict supporting-hyperplane convexity of
`H₀(x, ·)`, and strict coupling monotonicity of `F`, any two classical-HJB / weak-Fokker–Planck
solutions satisfy `m₁ = m₂`, `lam₁ = lam₂`, `spatialGrad u₁ = spatialGrad u₂`, and `u₁ - u₂` is
constant on `ℝ^d`. -/
theorem stationary_mfg_unique_grad_and_u_mod_const {d : ℕ}
    {ν : ℝ} (hν : 0 ≤ ν)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1)
    (hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hH₀_strict_conv : ∀ x p q : EuclideanSpace ℝ (Fin d), p ≠ q →
      0 < H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (hF_strict : (∃ x, m₁ x ≠ m₂ x) →
      0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x))
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    m₁ = m₂ ∧ lam₁ = lam₂ ∧ spatialGrad u₁ = spatialGrad u₂ ∧
      ∃ c : ℝ, ∀ x, u₁ x - u₂ x = c := by
  sorry

end MFG.Uniqueness
