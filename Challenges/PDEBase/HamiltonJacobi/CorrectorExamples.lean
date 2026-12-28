/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.HamiltonJacobi.CorrectorExamples

/-!
# Challenge: explicit solutions of cell problems

Targets from `PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples`,
`PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift`,
`PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Example 4.41** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 1`, `chapter-periodic.tex`, lines 2742–2761):
for `φ ∈ C¹(ℝⁿ)` that is `ℤⁿ`-periodic and `H(y, p) = ⟪p, p - ∇φ(y)⟫`, both every constant `C₁`
and every translate `φ + C₂` are `C¹`, `ℤⁿ`-periodic, classical solutions, and static viscosity
solutions of `H(y, Dv) = 0` on `ℝⁿ`. (Once uniqueness of the cell constant is established, this
shows `H̄(0) = 0` with non-unique correctors.) -/
theorem example_cell_nonuniqueness_quadratic {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_per : AnalysisBase.Domains.IsPeriodic φ)
    (C₁ C₂ : ℝ) :
    let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y p => inner ℝ p (p - gradient φ y)
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ => C₁
    let u₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + C₂
    (ContDiff ℝ 1 u₁ ∧ AnalysisBase.Domains.IsPeriodic u₁ ∧
      (∀ y, H y (gradient u₁ y) = 0) ∧
      IsStaticViscositySolution Set.univ (fun y _ p => H y p) u₁) ∧
    (ContDiff ℝ 1 u₂ ∧ AnalysisBase.Domains.IsPeriodic u₂ ∧
      (∀ y, H y (gradient u₂ y) = 0) ∧
      IsStaticViscositySolution Set.univ (fun y _ p => H y p) u₂) := by
  sorry

/-- **Example 4.42** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 2`, `chapter-periodic.tex`, lines 2773–2822):
for `V(y) = 1 - cos(4πy)` in 1D, `v₁ = correctorEx2V1` and `v₂ = correctorEx2V2` are `C¹`,
`1`-periodic, classical solutions, and static viscosity solutions of `|v'| - V = 0`, and
`v₁ - v₂` is not constant. (Once uniqueness of the cell constant is established, this shows
`H̄(0) = 0` with non-unique `C¹` correctors.) -/
theorem example_cell_nonuniqueness_cos :
    (ContDiff ℝ 1 correctorEx2V1 ∧ Function.Periodic correctorEx2V1 1 ∧
      (∀ y : ℝ, |deriv correctorEx2V1 y| - correctorPotentialCos y = 0) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx2V1 (y 0))) ∧
    (ContDiff ℝ 1 correctorEx2V2 ∧ Function.Periodic correctorEx2V2 1 ∧
      (∀ y : ℝ, |deriv correctorEx2V2 y| - correctorPotentialCos y = 0) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx2V2 (y 0))) ∧
    ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx2V1 y - correctorEx2V2 y = c := by
  sorry

/-- **Existence and uniqueness of `ybar ∈ (1/2, 1)`** for Example 4.43
(Tran, `chapter-periodic.tex`, lines 2836–2839):
for `0 < p < 1`, there is a unique `ybar ∈ (1/2, 1)` such that
`p = (∫ x in 0..ybar, V x) - (∫ x in ybar..1, V x)`. -/
theorem existsUnique_ybar_ex3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! ybar : ℝ, ybar ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
        (∫ x in ybar..1, correctorPotentialCos x) := by
  sorry

/-- **Example 4.43** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 3`, `chapter-periodic.tex`, lines 2827–2863):
for `V(y) = 1 - cos(4πy)`, `0 < p < 1`, and the unique `ybar ∈ (1/2, 1)` balancing the integrals
of `V`, both `v₁ = correctorEx3V1 p ybar` and `v₂ = correctorEx3V2 p ybar` are continuous,
`1`-periodic static viscosity solutions of `|p + v'| - V = 0`, and `v₁ - v₂` is not constant. -/
theorem example_cell_nonuniqueness_cos_nonzero {p ybar : ℝ}
    (_hp0 : 0 < p) (_hp1 : p < 1)
    (hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
      (∫ x in ybar..1, correctorPotentialCos x)) :
    (Continuous (correctorEx3V1 p ybar) ∧ Function.Periodic (correctorEx3V1 p ybar) 1 ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V1 p ybar (y 0))) ∧
    (Continuous (correctorEx3V2 p ybar) ∧ Function.Periodic (correctorEx3V2 p ybar) 1 ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V2 p ybar (y 0))) ∧
    ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx3V1 p ybar y - correctorEx3V2 p ybar y = c := by
  sorry

/-- **Proposition 4.44, uniqueness part (derivative characterization)** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩ = ∫_0^1 V` and `|p| ≥ ⟨V⟩`, every Lipschitz
`1`-periodic viscosity solution `v` of `|p + v'| - V = |p| - ⟨V⟩` is `C¹` on `ℝ` with
`v'(y) = ±(V(y) - ⟨V⟩)` everywhere (with the sign of `p`). -/
theorem cell_1d_deriv_eq_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|)
    {K : NNReal} {v : ℝ → ℝ}
    (hv_lip : LipschitzWith K v) (hv_per : Function.Periodic v 1)
    (hv_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v (y 0))) :
    ContDiff ℝ 1 v ∧
      ∀ y : ℝ, deriv v y =
        if 0 ≤ p then V y - ∫ x in (0 : ℝ)..1, V x else -(V y - ∫ x in (0 : ℝ)..1, V x) := by
  sorry

/-- **Proposition 4.44, uniqueness up to additive constants** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` and `|p| ≥ ∫_0^1 V`, any two Lipschitz `1`-periodic viscosity
solutions of `|p + v'| - V = |p| - ∫_0^1 V` differ by a constant. -/
theorem cell_1d_unique_up_to_const_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|)
    {K₁ K₂ : NNReal} {v₁ v₂ : ℝ → ℝ}
    (hv₁_lip : LipschitzWith K₁ v₁) (hv₁_per : Function.Periodic v₁ 1)
    (hv₁_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v₁ (y 0)))
    (hv₂_lip : LipschitzWith K₂ v₂) (hv₂_per : Function.Periodic v₂ 1)
    (hv₂_sol : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q =>
        |p + q 0| - V (y 0) - (|p| - ∫ x in (0 : ℝ)..1, V x))
      (fun y : EuclideanSpace ℝ (Fin 1) => v₂ (y 0))) :
    ∃ c : ℝ, ∀ y : ℝ, v₁ y - v₂ y = c := by
  sorry

/-- **Proposition 4.44, explicit primitive solution** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter-periodic.tex`, lines 2875–2918):
for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩ = ∫_0^1 V` and `|p| ≥ ⟨V⟩`, the primitive
`v₀(y) = ∫_0^y ±(V - ⟨V⟩)` (with the sign of `p`) is `C¹`, `1`-periodic, and a classical and
static viscosity solution of `|p + v'| - V = |p| - ⟨V⟩`. -/
theorem cell_1d_primitive_isSolution_of_ge_mean {V : ℝ → ℝ}
    (hV_cont : Continuous V) (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    {p : ℝ} (hp : (∫ y in (0 : ℝ)..1, V y) ≤ |p|) :
    let meanV := ∫ x in (0 : ℝ)..1, V x
    let v₀ : ℝ → ℝ := fun y =>
      ∫ x in (0 : ℝ)..y, (if 0 ≤ p then V x - meanV else -(V x - meanV))
    ContDiff ℝ 1 v₀ ∧ Function.Periodic v₀ 1 ∧
      (∀ y : ℝ, |p + deriv v₀ y| - V y = |p| - meanV) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - V (y 0) - (|p| - meanV))
        (fun y : EuclideanSpace ℝ (Fin 1) => v₀ (y 0)) := by
  sorry

/-- **Example 5.9** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 308–319):
for any continuous `H : ℝⁿ → ℝ` and every `q ∈ ℝⁿ`, the linear function `v_q(y) = ⟪q, y⟫` is
`C¹`, a classical and static viscosity solution of `H(Dv) = H(q)` on `ℝⁿ`, and is bounded on `ℝⁿ`
if and only if `q = 0`. -/
theorem example_almostperiodic_linear_correctors {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (_hH : Continuous H)
    (q : EuclideanSpace ℝ (Fin n)) :
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun y => inner ℝ q y
    ContDiff ℝ 1 vq ∧
      (∀ y, gradient vq y = q) ∧
      (∀ y, H (gradient vq y) = H q) ∧
      IsStaticViscositySolution Set.univ (fun _ _ p => H p - H q) vq ∧
      (Bornology.IsBounded (Set.range vq) ↔ q = 0) := by
  sorry

end PDEBase.HamiltonJacobi

end
