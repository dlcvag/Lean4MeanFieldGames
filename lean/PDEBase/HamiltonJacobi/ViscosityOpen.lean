/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Viscosity solutions on an open time set: relative and ambient extrema

The definitions `PDEBase.HamiltonJacobi.IsViscositySubsolution` and
`PDEBase.HamiltonJacobi.IsViscositySupersolution` test with extrema of `u - φ` relative to
`I × ℝ^d`. When `I` is open, `I × ℝ^d` is a neighbourhood of each of its points, so relative and
ambient local extrema agree there, and the definitions are Evans's (*Partial Differential
Equations*, 2nd ed., §10.1.1 (16)–(17), printed pp. 582–583), which test with ambient extrema.

## Main results

* `PDEBase.HamiltonJacobi.isLocalMaxOn_prod_univ_iff`,
  `PDEBase.HamiltonJacobi.isLocalMinOn_prod_univ_iff`: on an open time set, a local maximum
  (minimum) relative to `I × ℝ^d` is an ambient one.
* `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_isLocalMax`,
  `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_isLocalMin`: on an open time set, the
  definitions may be tested with ambient extrema.
* `PDEBase.HamiltonJacobi.isViscositySubsolution_mono`,
  `PDEBase.HamiltonJacobi.isViscositySupersolution_mono`,
  `PDEBase.HamiltonJacobi.isViscositySolution_mono`: restriction to an open subset of times.
-/

open Set Filter Topology

namespace PDEBase.HamiltonJacobi

/-- On an open time set `I`, a local maximum relative to `I × ℝ^d` at a point of `I × ℝ^d` is an
ambient local maximum, and conversely. -/
theorem isLocalMaxOn_prod_univ_iff {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalMaxOn f (I ×ˢ univ) (t₀, x₀) ↔ IsLocalMax f (t₀, x₀) :=
  ⟨fun h => h.isLocalMax ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩),
    fun h => h.isLocalMaxOn _⟩

/-- On an open time set `I`, a local minimum relative to `I × ℝ^d` at a point of `I × ℝ^d` is an
ambient local minimum, and conversely. -/
theorem isLocalMinOn_prod_univ_iff {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalMinOn f (I ×ˢ univ) (t₀, x₀) ↔ IsLocalMin f (t₀, x₀) :=
  ⟨fun h => h.isLocalMin ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩),
    fun h => h.isLocalMinOn _⟩

/-- On an open time set, a viscosity subsolution may be tested with ambient local maxima, as in
Evans §10.1.1 (16). -/
theorem isViscositySubsolution_iff_isLocalMax {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySubsolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMax (fun p => u p - φ p) (t₀, x₀) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 :=
  ⟨fun h φ hφ t₀ ht₀ x₀ hmax => h φ hφ t₀ ht₀ x₀ (hmax.isLocalMaxOn _),
    fun h φ hφ t₀ ht₀ x₀ hmax =>
      h φ hφ t₀ ht₀ x₀ ((isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax)⟩

/-- On an open time set, a viscosity supersolution may be tested with ambient local minima, as in
Evans §10.1.1 (17). -/
theorem isViscositySupersolution_iff_isLocalMin {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySupersolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMin (fun p => u p - φ p) (t₀, x₀) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
  ⟨fun h φ hφ t₀ ht₀ x₀ hmin => h φ hφ t₀ ht₀ x₀ (hmin.isLocalMinOn _),
    fun h φ hφ t₀ ht₀ x₀ hmin =>
      h φ hφ t₀ ht₀ x₀ ((isLocalMinOn_prod_univ_iff hI ht₀ x₀).mp hmin)⟩

/-- A viscosity subsolution on `I × ℝ^d` is one on `J × ℝ^d` for every open `J ⊆ I`. Openness of
`J` is needed: a maximum relative to `J × ℝ^d` need not be one relative to `I × ℝ^d`. -/
theorem isViscositySubsolution_mono {d : ℕ} {I J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsViscositySubsolution I H u) :
    IsViscositySubsolution J H u :=
  fun φ hφ t₀ ht₀ x₀ hmax =>
    hu φ hφ t₀ (hJI ht₀) x₀ (((isLocalMaxOn_prod_univ_iff hJ ht₀ x₀).mp hmax).isLocalMaxOn _)

/-- A viscosity supersolution on `I × ℝ^d` is one on `J × ℝ^d` for every open `J ⊆ I`. -/
theorem isViscositySupersolution_mono {d : ℕ} {I J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsViscositySupersolution I H u) :
    IsViscositySupersolution J H u :=
  fun φ hφ t₀ ht₀ x₀ hmin =>
    hu φ hφ t₀ (hJI ht₀) x₀ (((isLocalMinOn_prod_univ_iff hJ ht₀ x₀).mp hmin).isLocalMinOn _)

/-- A viscosity solution on `I × ℝ^d` is one on `J × ℝ^d` for every open `J ⊆ I`. -/
theorem isViscositySolution_mono {d : ℕ} {I J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsViscositySolution I H u) :
    IsViscositySolution J H u :=
  ⟨isViscositySubsolution_mono hJ hJI hu.1, isViscositySupersolution_mono hJ hJI hu.2⟩

end PDEBase.HamiltonJacobi
