/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Nonnegative linear functionals on smooth compactly supported functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.39 (p. 64).

`C_c^∞(ℝⁿ)` is Mathlib's `𝓓(⊤, ℝ)` (`TestFunction ⊤ ℝ ⊤`) on `E = EuclideanSpace ℝ (Fin n)`, with
its real vector space structure. A linear `L : C_c^∞(ℝⁿ) → ℝ` with `L f ≥ 0` for every `f ≥ 0`
is integration against a Radon measure `μ`, i.e. a regular Borel measure which is finite on
compact sets.

The book bounds `|L f| ≤ L(ζ) ‖f‖_∞` for `spt f ⊆ K` and extends `L` to `C_c(ℝⁿ)` by density
before applying the Riesz representation theorem. Here the extension is obtained instead from the
M. Riesz extension theorem (`riesz_extension`): the cone of nonnegative functions in `C_c(ℝⁿ)`
dominates `C_c^∞(ℝⁿ)`, since for `y ∈ C_c` a cutoff `ζ` (equal to `1` on `spt y`) gives
`‖y‖_∞ ζ + y ≥ 0` (the book's `g = ‖f‖_∞ ζ - f ≥ 0`). The extension is positive, and
Mathlib's Riesz–Markov–Kakutani theorem (`RealRMK`) gives the measure.
-/

namespace AnalysisBase.Lp

open MeasureTheory TopologicalSpace
open scoped Distributions CompactlySupported
open Metric Set

variable {n : ℕ}

/-- **Nonnegative linear functionals** (Evans–Gariepy, Theorem 1.39, p. 64). If
`L : C_c^∞(ℝⁿ) → ℝ` is linear with `L f ≥ 0` whenever `f ≥ 0`, then there is a Radon measure `μ`
on `ℝⁿ` with `L f = ∫ f dμ` for all `f ∈ C_c^∞(ℝⁿ)`. -/
theorem exists_measure_of_nonneg_testFunctional
    (L : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ), L f = ∫ x, f x ∂μ := by
  set E := EuclideanSpace ℝ (Fin n)
  -- the inclusion `C_c^∞ → C_c`
  let ι : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] C_c(E, ℝ) :=
    { toFun := fun f => ⟨⟨f, f.continuous⟩, f.hasCompactSupport⟩
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  have hι : ∀ f x, ι f x = f x := fun f x => rfl
  have hinj : Function.Injective ι := fun f g h => by
    ext x; rw [← hι f x, ← hι g x, h]
  let e := LinearEquiv.ofInjective ι hinj
  let f₀ : C_c(E, ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range ι, L ∘ₗ e.symm.toLinearMap⟩
  have hf₀ : ∀ g : 𝓓((⊤ : Opens E), ℝ), ∀ h : ι g ∈ f₀.domain, f₀ ⟨ι g, h⟩ = L g := by
    intro g h
    have : (⟨ι g, h⟩ : LinearMap.range ι) = e g := rfl
    change L (e.symm ⟨ι g, h⟩) = L g
    rw [this, LinearEquiv.symm_apply_apply]
  let cone : PointedCone ℝ C_c(E, ℝ) :=
    { carrier := {y | ∀ x, 0 ≤ y x}
      add_mem' := fun {a b} ha hb x => add_nonneg (ha x) (hb x)
      zero_mem' := fun x => le_rfl
      smul_mem' := fun c y hy x => by
        change 0 ≤ (c : ℝ) • y x
        exact smul_nonneg c.2 (hy x) }
  have hcone : ∀ y, y ∈ cone ↔ ∀ x, 0 ≤ y x := fun y => Iff.rfl
  have hnonneg : ∀ x : f₀.domain, (x : C_c(E, ℝ)) ∈ cone → 0 ≤ f₀ x := by
    rintro ⟨_, g, rfl⟩ hyc
    rw [hf₀ g ⟨g, rfl⟩]
    exact hL g ((hcone _).1 hyc)
  have hdense : ∀ y : C_c(E, ℝ), ∃ x : f₀.domain, (x : C_c(E, ℝ)) + y ∈ cone := by
    intro y
    obtain ⟨C, hC⟩ := y.continuous.bounded_above_of_compact_support y.hasCompactSupport
    obtain ⟨R, hR⟩ := y.hasCompactSupport.isBounded.subset_closedBall (0 : E)
    let b : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
    let ζ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ => trivial⟩
    refine ⟨⟨ι (max C 0 • ζ), max C 0 • ζ, rfl⟩, (hcone _).2 fun u => ?_⟩
    change 0 ≤ max C 0 * b u + y u
    by_cases hu : u ∈ tsupport y
    · have h1 : b u = 1 := b.one_of_mem_closedBall (by
        have := hR hu
        exact closedBall_subset_closedBall (by simp [b]; linarith [le_abs_self R]) this)
      have h2 : |y u| ≤ C := by
        have := hC u
        rwa [Real.norm_eq_abs] at this
      have h3 := neg_abs_le (y u)
      rw [h1]
      linarith [le_max_left C 0]
    · rw [image_eq_zero_of_notMem_tsupport hu, add_zero]
      exact mul_nonneg (le_max_right _ _) b.nonneg
  obtain ⟨Λ, hΛ1, hΛ2⟩ := riesz_extension cone f₀ hnonneg hdense
  let Λp : C_c(E, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ fun y hy =>
    hΛ2 y ((hcone y).2 fun x => hy x)
  refine ⟨RealRMK.rieszMeasure Λp, inferInstance, inferInstance, fun f => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λp (ι f)
  have h2 : Λ (ι f) = L f := by
    rw [hΛ1 ⟨ι f, f, rfl⟩, hf₀ f ⟨f, rfl⟩]
  rw [← h2]
  exact h1.symm

end AnalysisBase.Lp
