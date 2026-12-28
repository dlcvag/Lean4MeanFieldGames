/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: the eikonal equation: reflection, the norm, and the one-dimensional example

Targets from `PDEBase.HamiltonJacobi.EikonalExamples`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Exercise 7 (subsolution / supersolution reflection)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 587–599):
`-u` is a static viscosity subsolution of `-F(x, -r, -p) = 0` on `Ω` if and only if `u` is a
static viscosity supersolution of `F(x, r, p) = 0` on `Ω`. Neither boundedness of `Ω` nor
continuity of `F` or `u` is needed. -/
theorem isStaticViscositySubsolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySubsolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySupersolution Ω F u := by
  sorry

/-- **Exercise 7 (supersolution / subsolution reflection)** (Tran, `chapter1-HJ.tex`,
lines 587–599): `-u` is a static viscosity supersolution of `-F(x, -r, -p) = 0` on `Ω` if and
only if `u` is a static viscosity subsolution of `F(x, r, p) = 0` on `Ω`. -/
theorem isStaticViscositySupersolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySupersolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySubsolution Ω F u := by
  sorry

/-- **Exercise 7 (solution reflection)** (Tran, `chapter1-HJ.tex`, lines 587–599):
`-u` is a static viscosity solution of `-F(x, -r, -p) = 0` on `Ω` if and only if `u` is a
static viscosity solution of `F(x, r, p) = 0` on `Ω`. -/
theorem isStaticViscositySolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySolution Ω F u := by
  sorry

/-- **Exercise 6 (subdifferential of `‖x‖` at `0`)** (Tran, `Exercise 1.5`, `chapter1-HJ.tex`,
lines 578–580): `D⁻(‖·‖)(0) = closedBall 0 1`. -/
theorem frechetSubdiff_norm_zero {n : ℕ} :
    AnalysisBase.Convex.frechetSubdiff (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) 0 =
      Metric.closedBall 0 1 := by
  sorry

/-- **Exercise 6 (superdifferential of `‖x‖` at `0`)** (Tran, `Exercise 1.5`, `chapter1-HJ.tex`,
lines 578–580): for `n > 0`, `D⁺(‖·‖)(0) = ∅`. -/
theorem frechetSuperdiff_norm_zero {n : ℕ} (hn : 0 < n) :
    AnalysisBase.Convex.frechetSuperdiff (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) 0 = ∅ := by
  sorry

/-- **Exercise 6 (super- and subdifferential of `‖x‖` away from `0`)** (Tran, `Exercise 1.5`,
`chapter1-HJ.tex`, lines 578–580): for `x ≠ 0`, `D⁺(‖·‖)(x) = D⁻(‖·‖)(x) = {‖x‖⁻¹ • x}`. -/
theorem frechetDifferentials_norm_of_ne_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    AnalysisBase.Convex.frechetSuperdiff (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) x =
        {‖x‖⁻¹ • x} ∧
      AnalysisBase.Convex.frechetSubdiff (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) x =
        {‖x‖⁻¹ • x} := by
  sorry

/-- **Exercise 6 (`‖x‖` is a subsolution of `‖Du‖ - 1 = 0` on `ℝⁿ`)** (Tran, `Exercise 1.5`,
`chapter1-HJ.tex`, lines 578–584). -/
theorem norm_isStaticViscositySubsolution_eikonal {n : ℕ} :
    IsStaticViscositySubsolution Set.univ
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1)
      (fun x => ‖x‖) := by
  sorry

/-- **Exercise 6 (`‖x‖` is not a supersolution of `‖Du‖ - 1 = 0` in `B(0, 1)`)** (Tran,
`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584). -/
theorem norm_not_isStaticViscositySupersolution_eikonal {n : ℕ} :
    ¬ IsStaticViscositySupersolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => ‖x‖) := by
  sorry

/-- **Exercise 6 (`‖x‖` is not a viscosity solution of `‖Du‖ - 1 = 0` in `B(0, 1)`)** (Tran,
`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584). -/
theorem norm_not_isStaticViscositySolution_eikonal {n : ℕ} :
    ¬ IsStaticViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => ‖x‖) := by
  sorry

/-- **Exercise 6 (`-‖x‖` is a viscosity solution of `‖Du‖ - 1 = 0` in `B(0, 1)` for `n > 0`)**
(Tran, `Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584; using Exercise 7 reflection). -/
theorem neg_norm_isStaticViscositySolution_eikonal {n : ℕ} (hn : 0 < n) :
    IsStaticViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => -‖x‖) := by
  sorry

/-- **Example 1.4 & Exercise 1(a) (no differentiable solution of `|u'| = 1` on `(-1, 1)` with
`u(-1) = u(1) = 0`)** (Tran, `Exercise 1.1`, `chapter1-HJ.tex`, lines 205–218, 348–357):
proved directly from Rolle's theorem (mean value theorem), without requiring continuity of `u'`. -/
theorem not_exists_classical_eikonal_1d
    (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Icc (-1) 1))
    (_hu_diff : ∀ x ∈ Set.Ioo (-1) 1, DifferentiableAt ℝ u x)
    (hu_neg1 : u (-1) = 0) (hu_1 : u 1 = 0)
    (hu_eq : ∀ x ∈ Set.Ioo (-1) 1, |deriv u x| = 1) : False := by
  sorry

/-- **Example 1.4 (`1 - |x|` is a viscosity solution of `|u'| - 1 = 0` in `(-1, 1)`)**
(Tran, `chapter1-HJ.tex`, lines 205–225, 1280–1288). -/
theorem one_sub_abs_isStaticViscositySolution_eikonal_1d :
    IsStaticViscositySolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => 1 - |x 0|) := by
  sorry

/-- **Example 1.4 (`|x| - 1` is a viscosity subsolution of `|u'| - 1 = 0` in `(-1, 1)`)**
(Tran, `chapter1-HJ.tex`, lines 205–225). -/
theorem abs_sub_one_isStaticViscositySubsolution_eikonal_1d :
    IsStaticViscositySubsolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => |x 0| - 1) := by
  sorry

/-- **Example 1.4 (`|x| - 1` is not a viscosity supersolution of `|u'| - 1 = 0` in `(-1, 1)`)**
(Tran, `chapter1-HJ.tex`, lines 205–225). -/
theorem abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d :
    ¬ IsStaticViscositySupersolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => |x 0| - 1) := by
  sorry

end PDEBase.HamiltonJacobi

end
