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
# Challenge: targets of `MFG.Uniqueness.StationaryDensity`

Public targets of `MFG.Uniqueness.StationaryDensity`, with statements copied verbatim from the
production theorems. Every definition used is in `Spec/`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Uniqueness

/-- **Stationary Lasry–Lions integral pairing identity** (stationary counterpart of
Gomes–Pimentel–Voskanyan 2016, eq. (1.23), printed p. 13, and `plan.md` §14): testing the weak
Fokker–Planck equations for `m₁` and `m₂` with `φ = u₁ - u₂` and substituting the pointwise HJB
equations cancels the diffusion term `-ν Δ(u₁ - u₂)` and the ergodic constants `lam₁, lam₂`. -/
theorem stationary_lasryLions_pairing {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (_hm₁_per : IsPeriodic m₁) (_hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hm_mass : ∫ x in euclideanCell d, m₁ x = ∫ x in euclideanCell d, m₂ x)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    ∫ x in euclideanCell d,
      ((F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
          ∑ i : Fin d,
            (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
              (partialDeriv i u₁ x - partialDeriv i u₂ x))) = 0 := by
  sorry

/-- **Stationary Lasry–Lions uniqueness of the density** (`plan.md` §14, Representative MFG
Target; stationary counterpart of Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13):
for the stationary MFG system on the torus with convex Hamiltonian `H₀(x, ·)` and strictly
monotone coupling `F`, any two classical-HJB / weak-Fokker–Planck solution triples
`(u₁, m₁, lam₁)` and `(u₂, m₂, lam₂)` with `m₁, m₂ ≥ 0` and unit mass satisfy `m₁ = m₂`. -/
theorem stationary_mfg_unique_density {d : ℕ}
    (ν : ℝ)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_nonneg : ∀ x, 0 ≤ m₁ x) (hm₂_nonneg : ∀ x, 0 ≤ m₂ x)
    (hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1)
    (hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hH₀_conv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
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
    m₁ = m₂ := by
  sorry

/-- **Non-separated stationary Lasry–Lions pairing** (covering discounted and ergodic stationary
MFG systems; a project lemma, cf. Ferreira–Gomes–Üçer 2025, Problem 1.1):
cross-testing two solutions of `γ u - ν Δu + H(x, Du, m) + lam = V(x)` with weak Fokker–Planck
equations against `φ = u₁ - u₂` cancels `γ`, `-ν Δ`, `V`, `G`, and `lam`. -/
theorem stationary_nonseparated_lasryLions_pairing {d : ℕ}
    (γ ν : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hG_cont : Continuous G)
    (hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m →
      Continuous (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i))
    (hlam_mass : (lam₁ - lam₂) *
      ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0)
    (hHJB₁ : ∀ x,
      γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x,
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x)
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0) :
    ∫ x in euclideanCell d,
      ((-H x (spatialGrad u₁ x) (m₁ x) + H x (spatialGrad u₂ x) (m₂ x)) * (m₁ x - m₂ x) +
        ∑ i : Fin d,
          (m₁ x * DpH x (spatialGrad u₁ x) (m₁ x) i -
              m₂ x * DpH x (spatialGrad u₂ x) (m₂ x) i) *
            (partialDeriv i u₁ x - partialDeriv i u₂ x)) = 0 := by
  sorry

/-- **Non-separated stationary uniqueness of density and gradient** (a project lemma; FGU
2025 does not treat uniqueness): for positive periodic densities `m₁, m₂ > 0`, if `(H, DpH)` is
Lasry–Lions monotone and strictly monotone whenever `(m₁, p₁) ≠ (m₂, p₂)`, any two solutions
have `m₁ = m₂` and `spatialGrad u₁ = spatialGrad u₂`. -/
theorem stationary_nonseparated_mfg_unique {d : ℕ}
    (γ ν : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hG_cont : Continuous G)
    (hH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), IsPeriodic u → IsPeriodic m →
      IsPeriodic (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_per : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      IsPeriodic u → IsPeriodic m → IsPeriodic (fun x => DpH x (spatialGrad u x) (m x) i))
    (hH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 u → Continuous m →
      Continuous (fun x => H x (spatialGrad u x) (m x)))
    (hDpH_cont : ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous m → Continuous (fun x => DpH x (spatialGrad u x) (m x) i))
    (hLL : IsLasryLionsMonotone H DpH)
    (hLL_strict : ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ → (r₁ ≠ r₂ ∨ p₁ ≠ p₂) →
      0 < (-H x p₁ r₁ + H x p₂ r₂) * (r₁ - r₂) +
        ∑ i : Fin d, (r₁ * DpH x p₁ r₁ i - r₂ * DpH x p₂ r₂ i) * (p₁ i - p₂ i))
    (hlam_mass : (lam₁ - lam₂) *
      ((∫ x in euclideanCell d, m₁ x) - ∫ x in euclideanCell d, m₂ x) = 0)
    (hHJB₁ : ∀ x,
      γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) (m₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x,
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) (m₂ x) + lam₂ = V x)
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₁ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₁ x) (m₁ x) i * partialDeriv i φ x) - G x * φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, (m₂ x * (γ * φ x - ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH x (spatialGrad u₂ x) (m₂ x) i * partialDeriv i φ x) - G x * φ x) = 0) :
    m₁ = m₂ ∧ spatialGrad u₁ = spatialGrad u₂ := by
  sorry

/-- **Classical stationary Fokker–Planck implies weak Fokker–Planck** (stationary counterpart of
Gomes–Pimentel–Voskanyan 2016, eq. (1.3), printed p. 9, and `plan.md` §14): if `m` is `C²` and
spatially periodic, `x ↦ DpH₀ x (spatialGrad u x) i` is `C¹` and spatially periodic, and
`-ν Δm - div(m DpH₀(·, Du)) = 0` holds pointwise, then `m` satisfies the weak Fokker–Planck
equation against every `C²` periodic test function `φ`. -/
theorem stationary_weakFP_of_classical {d : ℕ}
    (ν : ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm_per : IsPeriodic m)
    (hm_reg : ContDiff ℝ 2 m)
    (hDpH₀_per : ∀ i : Fin d, IsPeriodic (fun x => DpH₀ x (spatialGrad u x) i))
    (hDpH₀_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x => DpH₀ x (spatialGrad u x) i))
    (hFP_classical : ∀ x,
      -ν * spatialLaplacian m x -
        (∑ i : Fin d, partialDeriv i (fun y => m y * DpH₀ y (spatialGrad u y) i) x) = 0)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_per : IsPeriodic φ) (hφ_reg : ContDiff ℝ 2 φ) :
    (∫ x in euclideanCell d, m x * (-ν * spatialLaplacian φ x +
      ∑ i : Fin d, DpH₀ x (spatialGrad u x) i * partialDeriv i φ x)) = 0 := by
  sorry

end MFG.Uniqueness
