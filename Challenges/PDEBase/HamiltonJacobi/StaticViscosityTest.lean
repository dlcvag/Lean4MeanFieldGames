/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: static viscosity solutions by test functions

Targets from `PDEBase.HamiltonJacobi.StaticViscosityTest`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff Convolution

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Equivalence with `C¹(Ω)` test functions (subsolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–480, via Theorem 1.8). -/
theorem isStaticViscositySubsolution_iff_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 1 φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0 := by
  sorry

/-- **Equivalence with `C¹(Ω)` test functions (supersolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 481–484, via Theorem 1.8). -/
theorem isStaticViscositySupersolution_iff_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 1 φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀) := by
  sorry

/-- **Equivalence with `C¹(Ω)` test functions (solution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486, via Theorem 1.8). -/
theorem isStaticViscositySolution_iff_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 1 φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 1 φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) := by
  sorry

/-- **Equivalence with globally `C¹` test functions (subsolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–480, via Theorem 1.8). -/
theorem isStaticViscositySubsolution_iff_contDiff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0 := by
  sorry

/-- **Equivalence with globally `C¹` test functions (supersolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 481–484, via Theorem 1.8). -/
theorem isStaticViscositySupersolution_iff_contDiff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀) := by
  sorry

/-- **Equivalence with globally `C¹` test functions (solution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486, via Theorem 1.8). -/
theorem isStaticViscositySolution_iff_contDiff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) := by
  sorry

/-- **Equivalence with strict local maxima only (subsolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–480, via adding `‖y - x₀‖²`). -/
theorem isStaticViscositySubsolution_iff_contDiff_strictLocalMax {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, (∀ᶠ y in 𝓝[≠] x₀, u y - φ y < u x₀ - φ x₀) →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0 := by
  sorry

/-- **Equivalence with strict local minima only (supersolution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 481–484, via subtracting `‖y - x₀‖²`). -/
theorem isStaticViscositySupersolution_iff_contDiff_strictLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, (∀ᶠ y in 𝓝[≠] x₀, u x₀ - φ x₀ < u y - φ y) →
          0 ≤ F x₀ (u x₀) (gradient φ x₀) := by
  sorry

/-- **Equivalence with strict local extrema only (solution)** (Tran, Definition 1.9,
`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486). -/
theorem isStaticViscositySolution_iff_contDiff_strictLocal {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, (∀ᶠ y in 𝓝[≠] x₀, u y - φ y < u x₀ - φ x₀) →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ →
        ∀ x₀ ∈ Ω, (∀ᶠ y in 𝓝[≠] x₀, u x₀ - φ x₀ < u y - φ y) →
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) := by
  sorry

/-- **Equivalence with globally smooth (`C^∞`) test functions (subsolution)** (Tran, Definition
1.9, `chapter1-HJ.tex`, lines 475–480; mollification argument following `ViscosityBasics.lean`). -/
theorem isStaticViscositySubsolution_iff_contDiff_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0 := by
  sorry

/-- **Equivalence with globally smooth (`C^∞`) test functions (supersolution)** (Tran, Definition
1.9, `chapter1-HJ.tex`, lines 481–484; by negation from the subsolution case). -/
theorem isStaticViscositySupersolution_iff_contDiff_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀) := by
  sorry

/-- **Equivalence with globally smooth (`C^∞`) test functions (solution)** (Tran, Definition 1.9,
`chapter1-HJ.tex`, lines 475–486). -/
theorem isStaticViscositySolution_iff_contDiff_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) := by
  sorry

/-- **Equivalence with locally smooth (`C^∞(Ω)`) test functions (subsolution)** (Tran, Definition
1.9, `chapter1-HJ.tex`, lines 475–480). -/
theorem isStaticViscositySubsolution_iff_contDiffOn_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ ∞ φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0 := by
  sorry

/-- **Equivalence with locally smooth (`C^∞(Ω)`) test functions (supersolution)** (Tran, Definition
1.9, `chapter1-HJ.tex`, lines 481–484). -/
theorem isStaticViscositySupersolution_iff_contDiffOn_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ ∞ φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀) := by
  sorry

/-- **Equivalence with locally smooth (`C^∞(Ω)`) test functions (solution)** (Tran, Definition 1.9,
`chapter1-HJ.tex`, lines 475–486). -/
theorem isStaticViscositySolution_iff_contDiffOn_infty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ ∞ φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMax (fun y => u y - φ y) x₀ →
          F x₀ (u x₀) (gradient φ x₀) ≤ 0) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ ∞ φ Ω →
        ∀ x₀ ∈ Ω, IsLocalMin (fun y => u y - φ y) x₀ →
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) := by
  sorry

end PDEBase.HamiltonJacobi

end
