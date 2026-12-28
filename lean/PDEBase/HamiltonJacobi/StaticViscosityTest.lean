/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.FrechetTouching

/-!
# Static Viscosity Solutions by Test Functions

This file proves that the static viscosity solution definitions via Fréchet super- and
subdifferentials (Definition 1.9, `viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications*) are equivalent to the test-function
definitions, following Theorem 1.8 (`PDEBase.HamiltonJacobi.FrechetTouching`) and the remarks
following Definition 1.9.

We establish four equivalent test-function formulations for continuous `u` on an open set
`Ω ⊆ ℝⁿ`:
1. `C¹(Ω)` test functions (`ContDiffOn ℝ 1 φ Ω`).
2. Globally `C¹` test functions (`ContDiff ℝ 1 φ`).
3. Globally `C¹` test functions with strict local extrema only
   (`∀ᶠ y in 𝓝[≠] x₀, u y - φ y < u x₀ - φ x₀` and symmetrically for local minima), by adding
   `± ‖y - x₀‖²`.
4. Smooth (`ContDiff ℝ ∞ φ` and `ContDiffOn ℝ ∞ φ Ω`) test functions when `F` is continuous on
   `Ω × ℝ × ℝⁿ`, via the mollification argument of `ViscosityBasics.lean`.

## Main declarations

* `isStaticViscositySubsolution_iff_contDiffOn`,
  `isStaticViscositySupersolution_iff_contDiffOn`,
  `isStaticViscositySolution_iff_contDiffOn`
* `isStaticViscositySubsolution_iff_contDiff`,
  `isStaticViscositySupersolution_iff_contDiff`,
  `isStaticViscositySolution_iff_contDiff`
* `isStaticViscositySubsolution_iff_contDiff_strictLocalMax`,
  `isStaticViscositySupersolution_iff_contDiff_strictLocalMin`,
  `isStaticViscositySolution_iff_contDiff_strictLocal`
* `isStaticViscositySubsolution_iff_contDiff_infty`,
  `isStaticViscositySupersolution_iff_contDiff_infty`,
  `isStaticViscositySolution_iff_contDiff_infty`
* `isStaticViscositySubsolution_iff_contDiffOn_infty`,
  `isStaticViscositySupersolution_iff_contDiffOn_infty`,
  `isStaticViscositySolution_iff_contDiffOn_infty`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff Convolution

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Form 1: `C¹(Ω)` test functions -/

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
  rw [isStaticViscositySubsolution_iff_of_isOpen hΩ]
  constructor
  · intro hsub φ hφ x₀ hx₀ hmax
    have hp : gradient φ x₀ ∈ AnalysisBase.Convex.frechetSuperdiff u x₀ :=
      (mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax hΩ hu hx₀ _).mpr
        ⟨φ, hφ, rfl, hmax⟩
    exact hsub x₀ hx₀ (gradient φ x₀) hp
  · intro htest x₀ hx₀ p hp
    obtain ⟨φ, hφ, hgrad, hmax⟩ :=
      (mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax hΩ hu hx₀ p).mp hp
    rw [← hgrad]
    exact htest φ hφ x₀ hx₀ hmax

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
  rw [isStaticViscositySupersolution_iff_of_isOpen hΩ]
  constructor
  · intro hsup φ hφ x₀ hx₀ hmin
    have hp : gradient φ x₀ ∈ AnalysisBase.Convex.frechetSubdiff u x₀ :=
      (mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin hΩ hu hx₀ _).mpr
        ⟨φ, hφ, rfl, hmin⟩
    exact hsup x₀ hx₀ (gradient φ x₀) hp
  · intro htest x₀ hx₀ p hp
    obtain ⟨φ, hφ, hgrad, hmin⟩ :=
      (mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin hΩ hu hx₀ p).mp hp
    rw [← hgrad]
    exact htest φ hφ x₀ hx₀ hmin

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
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) :=
  and_congr (isStaticViscositySubsolution_iff_contDiffOn hΩ hu)
    (isStaticViscositySupersolution_iff_contDiffOn hΩ hu)

/-! ### Form 2: Globally `C¹` test functions -/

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
  rw [isStaticViscositySubsolution_iff_of_isOpen hΩ]
  constructor
  · intro hsub φ hφ x₀ hx₀ hmax
    have hp : gradient φ x₀ ∈ AnalysisBase.Convex.frechetSuperdiff u x₀ :=
      (mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax hΩ hu hx₀ _).mpr
        ⟨φ, hφ, rfl, hmax⟩
    exact hsub x₀ hx₀ (gradient φ x₀) hp
  · intro htest x₀ hx₀ p hp
    obtain ⟨φ, hφ, hgrad, hmax⟩ :=
      (mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax hΩ hu hx₀ p).mp hp
    rw [← hgrad]
    exact htest φ hφ x₀ hx₀ hmax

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
  rw [isStaticViscositySupersolution_iff_of_isOpen hΩ]
  constructor
  · intro hsup φ hφ x₀ hx₀ hmin
    have hp : gradient φ x₀ ∈ AnalysisBase.Convex.frechetSubdiff u x₀ :=
      (mem_frechetSubdiff_iff_exists_contDiff_isLocalMin hΩ hu hx₀ _).mpr
        ⟨φ, hφ, rfl, hmin⟩
    exact hsup x₀ hx₀ (gradient φ x₀) hp
  · intro htest x₀ hx₀ p hp
    obtain ⟨φ, hφ, hgrad, hmin⟩ :=
      (mem_frechetSubdiff_iff_exists_contDiff_isLocalMin hΩ hu hx₀ p).mp hp
    rw [← hgrad]
    exact htest φ hφ x₀ hx₀ hmin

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
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) :=
  and_congr (isStaticViscositySubsolution_iff_contDiff hΩ hu)
    (isStaticViscositySupersolution_iff_contDiff hΩ hu)

/-! ### Form 3: Strict local extrema only -/

private lemma fderiv_norm_sq_sub_self {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) x₀ = 0 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
    ((hasFDerivAt_id x₀).sub (hasFDerivAt_const x₀ x₀)).congr_fderiv (by simp)
  have h2 := h1.norm_sq
  rw [h2.fderiv]
  simp

private lemma contDiff_one_norm_sq_sub {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) := by
  have hq : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact hq.of_le (by simp)

private lemma gradient_add_norm_sq_sub {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y => φ y + ‖y - x₀‖ ^ 2) x₀ = gradient φ x₀ := by
  have hd1 : DifferentiableAt ℝ φ x₀ := hφ.differentiable one_ne_zero x₀
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) x₀ :=
    (contDiff_one_norm_sq_sub x₀).differentiable one_ne_zero x₀
  have hsum : HasFDerivAt (fun y => φ y + ‖y - x₀‖ ^ 2)
      (fderiv ℝ φ x₀ + fderiv ℝ (fun y => ‖y - x₀‖ ^ 2) x₀) x₀ :=
    hd1.hasFDerivAt.add hd2.hasFDerivAt
  have hfd : fderiv ℝ (fun y => φ y + ‖y - x₀‖ ^ 2) x₀ = fderiv ℝ φ x₀ := by
    rw [hsum.fderiv, fderiv_norm_sq_sub_self, add_zero]
  simp [gradient, hfd]

private lemma gradient_sub_norm_sq_sub {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y => φ y - ‖y - x₀‖ ^ 2) x₀ = gradient φ x₀ := by
  have hd1 : DifferentiableAt ℝ φ x₀ := hφ.differentiable one_ne_zero x₀
  have hd2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) x₀ :=
    (contDiff_one_norm_sq_sub x₀).differentiable one_ne_zero x₀
  have hsub : HasFDerivAt (fun y => φ y - ‖y - x₀‖ ^ 2)
      (fderiv ℝ φ x₀ - fderiv ℝ (fun y => ‖y - x₀‖ ^ 2) x₀) x₀ :=
    hd1.hasFDerivAt.sub hd2.hasFDerivAt
  have hfd : fderiv ℝ (fun y => φ y - ‖y - x₀‖ ^ 2) x₀ = fderiv ℝ φ x₀ := by
    rw [hsub.fderiv, fderiv_norm_sq_sub_self, sub_zero]
  simp [gradient, hfd]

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
  rw [isStaticViscositySubsolution_iff_contDiff hΩ hu]
  constructor
  · intro h φ hφ x₀ hx₀ hstrict
    have hmax : IsLocalMax (fun y => u y - φ y) x₀ := by
      rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
      rw [eventually_nhdsWithin_iff] at hstrict
      obtain ⟨U, hU_nhds, hU⟩ := eventually_iff_exists_mem.mp hstrict
      refine ⟨U, hU_nhds, fun y hy => ?_⟩
      by_cases hyx : y = x₀
      · subst hyx; exact le_rfl
      · exact (hU y hy hyx).le
    exact h φ hφ x₀ hx₀ hmax
  · intro hstrict φ hφ x₀ hx₀ hmax
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + ‖y - x₀‖ ^ 2
    have hψ : ContDiff ℝ 1 ψ := hφ.add (contDiff_one_norm_sq_sub x₀)
    have hψ_strict : ∀ᶠ y in 𝓝[≠] x₀, u y - ψ y < u x₀ - ψ x₀ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hmax] with y hy hyne
      have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyne))
      dsimp only [ψ]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      linarith
    have hineq := hstrict ψ hψ x₀ hx₀ hψ_strict
    rwa [gradient_add_norm_sq_sub hφ x₀] at hineq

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
  rw [isStaticViscositySupersolution_iff_contDiff hΩ hu]
  constructor
  · intro h φ hφ x₀ hx₀ hstrict
    have hmin : IsLocalMin (fun y => u y - φ y) x₀ := by
      rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
      rw [eventually_nhdsWithin_iff] at hstrict
      obtain ⟨U, hU_nhds, hU⟩ := eventually_iff_exists_mem.mp hstrict
      refine ⟨U, hU_nhds, fun y hy => ?_⟩
      by_cases hyx : y = x₀
      · subst hyx; exact le_rfl
      · exact (hU y hy hyx).le
    exact h φ hφ x₀ hx₀ hmin
  · intro hstrict φ hφ x₀ hx₀ hmin
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y - ‖y - x₀‖ ^ 2
    have hψ : ContDiff ℝ 1 ψ := hφ.sub (contDiff_one_norm_sq_sub x₀)
    have hψ_strict : ∀ᶠ y in 𝓝[≠] x₀, u x₀ - ψ x₀ < u y - ψ y := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hmin] with y hy hyne
      have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyne))
      dsimp only [ψ]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      linarith
    have hineq := hstrict ψ hψ x₀ hx₀ hψ_strict
    rwa [gradient_sub_norm_sq_sub hφ x₀] at hineq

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
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) :=
  and_congr (isStaticViscositySubsolution_iff_contDiff_strictLocalMax hΩ hu)
    (isStaticViscositySupersolution_iff_contDiff_strictLocalMin hΩ hu)

/-! ### Form 4: Smooth (`C^∞`) test functions when `F` is continuous -/

private theorem exists_smooth_approx_c1_compactSupport_gradient {n : ℕ}
    {φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    (hφ₂_supp : HasCompactSupport φ₂) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k : ℕ, ContDiff ℝ ∞ (v k)) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ p : EuclideanSpace ℝ (Fin n), |v k p - φ₂ p| ≤ ε) ∧
      (∀ (km : ℕ → ℕ) (zm : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)),
        Tendsto km atTop atTop → Tendsto zm atTop (𝓝 x₀) →
        Tendsto (fun m => gradient (v (km m)) (zm m)) atTop (𝓝 (gradient φ₂ x₀))) := by
  obtain ⟨v, hv_smooth, hv_unif, hv_fd⟩ := exists_smooth_approx_c1_compactSupport hφ₂ hφ₂_supp
  refine ⟨v, hv_smooth, hv_unif, fun km zm x₀ hkm hzm => ?_⟩
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto
    (fderiv ℝ φ₂ x₀)).comp (hv_fd km zm x₀ hkm hzm)

private lemma isStaticViscositySupersolution_iff_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySupersolution Ω F u ↔
      IsStaticViscositySubsolution Ω (fun x r p => -F x (-r) (-p)) (-u) := by
  rw [isStaticViscositySupersolution_iff_of_isOpen hΩ,
    isStaticViscositySubsolution_iff_of_isOpen hΩ]
  constructor
  · intro hsup x hx p hp
    have hsub : -p ∈ AnalysisBase.Convex.frechetSubdiff u x := by
      rw [AnalysisBase.Convex.mem_frechetSubdiff]
      rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hp
      have h := (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg (-u) x p).mp hp
      simpa using h
    have h := hsup x hx (-p) hsub
    simpa using neg_nonpos.mpr h
  · intro hsub x hx p hp
    have hsup : -p ∈ AnalysisBase.Convex.frechetSuperdiff (-u) x := by
      rw [AnalysisBase.Convex.mem_frechetSuperdiff]
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hp
      have h := (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg (-u) x (-p)).mpr
        (by simpa using hp)
      exact h
    have h := hsub x hx (-p) hsup
    simpa using neg_nonpos.mp h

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
  rw [isStaticViscositySubsolution_iff_contDiff hΩ hu]
  constructor
  · intro h φ hφ x₀ hx₀ hmax
    exact h φ (hφ.of_le (by simp)) x₀ hx₀ hmax
  · intro hsmooth φ hφ x₀ hx₀ hmax
    by_cases hn : n = 0
    · subst hn
      have hφ_const : φ = fun _ => φ x₀ := by
        ext y
        rw [Subsingleton.elim y x₀]
      have hφ_smooth : ContDiff ℝ ∞ φ := by
        rw [hφ_const]
        exact contDiff_const
      exact hsmooth φ hφ_smooth x₀ hx₀ hmax
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + ‖y - x₀‖ ^ 2
      have hq_smooth : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) :=
        (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
      have hφ₁ : ContDiff ℝ 1 φ₁ := hφ.add (hq_smooth.of_le (by simp))
      have hφ₁_grad : gradient φ₁ x₀ = gradient φ x₀ := gradient_add_norm_sq_sub hφ x₀
      obtain ⟨R, hR_pos, hR_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem (hΩ.mem_nhds hx₀) hmax)
      let r : ℝ := R / 3
      have hr : 0 < r := by positivity
      have h3r : closedBall x₀ (3 * r) ⊆ Ω := fun y hy => by
        have hyR : y ∈ closedBall x₀ R := by
          simpa [r, mul_div_cancel₀ R (by norm_num : (3 : ℝ) ≠ 0)] using hy
        exact (hR_sub hyR).1
      have h2r_max : ∀ y ∈ closedBall x₀ (2 * r), u y - φ y ≤ u x₀ - φ x₀ := fun y hy => by
        have hyR : y ∈ closedBall x₀ R :=
          closedBall_subset_closedBall (by dsimp [r]; linarith) hy
        exact (hR_sub hyR).2
      let χ : ContDiffBump x₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
      let φ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => χ y * φ₁ y
      have hφ₂ : ContDiff ℝ 1 φ₂ := (χ.contDiff (n := 1)).mul hφ₁
      have hφ₂_supp : HasCompactSupport φ₂ := χ.hasCompactSupport.mul_right
      have hφ₂_eq_on : ∀ y ∈ closedBall x₀ (2 * r), φ₂ y = φ₁ y := fun y hy => by
        simp [φ₂, χ.one_of_mem_closedBall hy]
      have hφ₂_grad : gradient φ₂ x₀ = gradient φ x₀ := by
        have hev : φ₂ =ᶠ[𝓝 x₀] φ₁ := by
          filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < 2 * r)] with y hy
          exact hφ₂_eq_on y (ball_subset_closedBall hy)
        have hfd : fderiv ℝ φ₂ x₀ = fderiv ℝ φ₁ x₀ := hev.fderiv_eq
        calc
          gradient φ₂ x₀ = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ₂ x₀) := rfl
          _ = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ₁ x₀) := by rw [hfd]
          _ = gradient φ₁ x₀ := rfl
          _ = gradient φ x₀ := hφ₁_grad
      have hφ₂_strict : ∀ y ∈ closedBall x₀ (2 * r), y ≠ x₀ →
          u y - φ₂ y < u x₀ - φ₂ x₀ := by
        intro y hy hyne
        rw [hφ₂_eq_on y hy, hφ₂_eq_on x₀ (mem_closedBall_self (by positivity))]
        have hle := h2r_max y hy
        have hpos : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyne))
        dsimp only [φ₁]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero]
        linarith
      obtain ⟨v, hv_smooth, hv_unif, hv_grad_tendsto⟩ :=
        exists_smooth_approx_c1_compactSupport_gradient hφ₂ hφ₂_supp
      let rad : ℕ → ℝ := fun m => min r (1 / ((m : ℝ) + 1))
      have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m => lt_min hr (by positivity)
      have hrad_le_r : ∀ m : ℕ, rad m ≤ r := fun m => min_le_left _ _
      have hrad_tendsto : Tendsto rad atTop (𝓝 0) :=
        squeeze_zero (fun m => (hrad_pos m).le) (fun m => min_le_right _ _)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hex_step : ∀ m : ℕ, ∃ k ≥ m, ∃ zm ∈ ball x₀ (rad m / 2),
          IsLocalMax (fun y => u y - v k y) zm := by
        intro m
        let Am : Set (EuclideanSpace ℝ (Fin n)) :=
          closedBall x₀ (rad m) \ ball x₀ (rad m / 2)
        have hAm_comp : IsCompact Am := (isCompact_closedBall x₀ (rad m)).diff isOpen_ball
        have hAm_ne : Am.Nonempty := by
          let e0 : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, hn_pos⟩ (rad m)
          have hnorm : ‖e0‖ = rad m := by
            simp [e0, PiLp.norm_single, abs_of_pos (hrad_pos m)]
          have hd : dist (x₀ + e0) x₀ = rad m := by
            rw [dist_eq_norm, add_sub_cancel_left, hnorm]
          refine ⟨x₀ + e0, ?_, ?_⟩
          · simp [mem_closedBall, hd]
          · simp only [mem_ball, hd, not_lt]
            linarith [hrad_pos m]
        have hAm_sub_2r : Am ⊆ closedBall x₀ (2 * r) := fun y hy =>
          closedBall_subset_closedBall (by linarith [hrad_le_r m]) hy.1
        have hAm_sub_Ω : Am ⊆ Ω := fun y hy =>
          h3r (closedBall_subset_closedBall (by linarith [hrad_le_r m]) hy.1)
        have hcont_Am : ContinuousOn (fun y => u y - φ₂ y) Am :=
          (hu.mono hAm_sub_Ω).sub hφ₂.continuous.continuousOn
        obtain ⟨wm, hwm_mem, hwm_max⟩ := hAm_comp.exists_isMaxOn hAm_ne hcont_Am
        have hwm_ne : wm ≠ x₀ := by
          intro heq
          apply hwm_mem.2
          rw [heq]
          exact mem_ball_self (half_pos (hrad_pos m))
        have hstrict_wm : u wm - φ₂ wm < u x₀ - φ₂ x₀ :=
          hφ₂_strict wm (hAm_sub_2r hwm_mem) hwm_ne
        let η : ℝ := (u x₀ - φ₂ x₀ - (u wm - φ₂ wm)) / 3
        have hη : 0 < η := by dsimp [η]; linarith
        obtain ⟨K, hK⟩ := hv_unif η hη
        let k : ℕ := max m K
        have hk_m : m ≤ k := le_max_left m K
        have hk_K : K ≤ k := le_max_right m K
        have hcb_sub_Ω : closedBall x₀ (rad m) ⊆ Ω :=
          (closedBall_subset_closedBall (by linarith [hrad_le_r m])).trans h3r
        have hcont_cb : ContinuousOn (fun y => u y - v k y) (closedBall x₀ (rad m)) :=
          (hu.mono hcb_sub_Ω).sub (hv_smooth k).continuous.continuousOn
        obtain ⟨zm, hzm_cb, hzm_max⟩ := (isCompact_closedBall x₀ (rad m)).exists_isMaxOn
          ⟨x₀, mem_closedBall_self (hrad_pos m).le⟩ hcont_cb
        have hzm_ball : zm ∈ ball x₀ (rad m / 2) := by
          by_contra hnot
          have hzm_Am : zm ∈ Am := ⟨hzm_cb, hnot⟩
          have hle_wm : u zm - φ₂ zm ≤ u wm - φ₂ wm := hwm_max hzm_Am
          have hv_zm : |v k zm - φ₂ zm| ≤ η := hK k hk_K zm
          have hv_x₀ : |v k x₀ - φ₂ x₀| ≤ η := hK k hk_K x₀
          have hx₀_le_zm : u x₀ - v k x₀ ≤ u zm - v k zm :=
            hzm_max (mem_closedBall_self (hrad_pos m).le)
          have h1 : φ₂ zm - η ≤ v k zm := by linarith [(abs_le.mp hv_zm).1]
          have h2 : v k x₀ ≤ φ₂ x₀ + η := by linarith [(abs_le.mp hv_x₀).2]
          have : u x₀ - φ₂ x₀ - η ≤ u wm - φ₂ wm + η := by linarith
          dsimp [η] at this
          linarith
        have hzm_loc : IsLocalMax (fun y => u y - v k y) zm := by
          have hnhds : closedBall x₀ (rad m) ∈ 𝓝 zm :=
            Filter.mem_of_superset (isOpen_ball.mem_nhds hzm_ball)
              (ball_subset_closedBall.trans
                (closedBall_subset_closedBall (half_le_self (hrad_pos m).le)))
          filter_upwards [hnhds] with y hy
          exact hzm_max hy
        exact ⟨k, hk_m, zm, hzm_ball, hzm_loc⟩
      choose km hkm zm hzm_ball hzm_loc using hex_step
      have hkm_atTop : Tendsto km atTop atTop := tendsto_atTop_mono hkm tendsto_id
      have hzm_tendsto : Tendsto zm atTop (𝓝 x₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun m => (mem_ball.mp (hzm_ball m)).le) ?_
        simpa using hrad_tendsto.div_const 2
      have hgrad_tendsto : Tendsto (fun m => gradient (v (km m)) (zm m)) atTop
          (𝓝 (gradient φ x₀)) := by
        rw [← hφ₂_grad]
        exact hv_grad_tendsto km zm x₀ hkm_atTop hzm_tendsto
      have hu_tendsto : Tendsto (fun m => u (zm m)) atTop (𝓝 (u x₀)) :=
        (hu.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hzm_tendsto
      have hF_tendsto : Tendsto (fun m => F (zm m) (u (zm m)) (gradient (v (km m)) (zm m)))
          atTop (𝓝 (F x₀ (u x₀) (gradient φ x₀))) := by
        have hopen : IsOpen (Ω ×ˢ (Set.univ : Set ℝ) ×ˢ
            (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
          hΩ.prod (isOpen_univ.prod isOpen_univ)
        have hmem : (x₀, u x₀, gradient φ x₀) ∈
            Ω ×ˢ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
          ⟨hx₀, trivial, trivial⟩
        exact (hF.continuousAt (hopen.mem_nhds hmem)).tendsto.comp
          (hzm_tendsto.prodMk_nhds (hu_tendsto.prodMk_nhds hgrad_tendsto))
      have hineq_m : ∀ m : ℕ, F (zm m) (u (zm m)) (gradient (v (km m)) (zm m)) ≤ 0 := fun m => by
        have hzm_Ω : zm m ∈ Ω :=
          h3r (ball_subset_closedBall (hzm_ball m) |>
            closedBall_subset_closedBall (by linarith [hrad_le_r m, hrad_pos m]))
        exact hsmooth (v (km m)) (hv_smooth (km m)) (zm m) hzm_Ω (hzm_loc m)
      exact le_of_tendsto hF_tendsto (Eventually.of_forall hineq_m)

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
  rw [isStaticViscositySupersolution_iff_neg hΩ]
  have hF_neg : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
        -F q.1 (-q.2.1) (-q.2.2))
      (Ω ×ˢ Set.univ ×ˢ Set.univ) := by
    have hmap : Continuous
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
          (q.1, -q.2.1, -q.2.2)) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd).neg)
    exact (hF.comp hmap.continuousOn fun q hq => by
      simp only [mem_prod, mem_univ, and_true] at hq ⊢
      exact hq).neg
  rw [isStaticViscositySubsolution_iff_contDiff_infty hΩ hF_neg hu.neg]
  constructor
  · intro h φ hφ x₀ hx₀ hmin
    have hmax : IsLocalMax (fun y => (-u) y - (-φ y)) x₀ := by
      filter_upwards [hmin] with y hy
      simp only [Pi.neg_apply]
      linarith
    have hineq := h (fun y => -φ y) hφ.neg x₀ hx₀ hmax
    have hgrad : gradient (fun y => -φ y) x₀ = -gradient φ x₀ := by
      have hfd : fderiv ℝ (fun y => -φ y) x₀ = -fderiv ℝ φ x₀ := fderiv_neg
      simp [gradient, hfd]
    rw [hgrad] at hineq
    simp only [Pi.neg_apply, neg_neg] at hineq
    linarith
  · intro h ψ hψ x₀ hx₀ hmax
    have hmin : IsLocalMin (fun y => u y - (-ψ y)) x₀ := by
      filter_upwards [hmax] with y hy
      simp only [Pi.neg_apply] at hy
      linarith
    have hineq := h (fun y => -ψ y) hψ.neg x₀ hx₀ hmin
    have hgrad : gradient (fun y => -ψ y) x₀ = -gradient ψ x₀ := by
      have hfd : fderiv ℝ (fun y => -ψ y) x₀ = -fderiv ℝ ψ x₀ := fderiv_neg
      simp [gradient, hfd]
    rw [hgrad] at hineq
    simp only [Pi.neg_apply, neg_neg]
    linarith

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
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) :=
  and_congr (isStaticViscositySubsolution_iff_contDiff_infty hΩ hF hu)
    (isStaticViscositySupersolution_iff_contDiff_infty hΩ hF hu)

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
  constructor
  · intro hsub φ hφ x₀ hx₀ hmax
    exact (isStaticViscositySubsolution_iff_contDiffOn hΩ hu).mp hsub φ
      (hφ.of_le (by simp)) x₀ hx₀ hmax
  · intro hsmooth
    exact (isStaticViscositySubsolution_iff_contDiff_infty hΩ hF hu).mpr
      fun φ hφ x₀ hx₀ hmax => hsmooth φ hφ.contDiffOn x₀ hx₀ hmax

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
  constructor
  · intro hsup φ hφ x₀ hx₀ hmin
    exact (isStaticViscositySupersolution_iff_contDiffOn hΩ hu).mp hsup φ
      (hφ.of_le (by simp)) x₀ hx₀ hmin
  · intro hsmooth
    exact (isStaticViscositySupersolution_iff_contDiff_infty hΩ hF hu).mpr
      fun φ hφ x₀ hx₀ hmin => hsmooth φ hφ.contDiffOn x₀ hx₀ hmin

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
          0 ≤ F x₀ (u x₀) (gradient φ x₀)) :=
  and_congr (isStaticViscositySubsolution_iff_contDiffOn_infty hΩ hF hu)
    (isStaticViscositySupersolution_iff_contDiffOn_infty hΩ hF hu)

end PDEBase.HamiltonJacobi
