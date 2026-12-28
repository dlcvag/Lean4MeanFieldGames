/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians
import PDEBase.Spec.HamiltonJacobi.TerminalViscosity
import PDEBase.Spec.Control.DifferentialGame

/-!
# Challenge: the values of a differential game solve the Isaacs equations

Targets from `PDEBase.HamiltonJacobi.IsaacsEquation`, for Theorem 3.4 and Corollary 3.6
(`chapter3-HJ.tex`, lines 184–203 and 218–230) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology PDEBase.Control
open scoped ContDiff RealInnerProductSpace NNReal Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

section Final

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}

/-- **Theorem 3.4 (ii), existence** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203, proof lines 433-506).

For `T > 0`, the upper value `U` is a bounded, uniformly continuous terminal-value viscosity
solution, in the sense of Definition 3.1, of `U_t + H⁺(x, DU) = 0` on `(0, T) × ℝⁿ`, and
`U(T, ·) = g`. -/
theorem upperGameValue_isViscositySolution (hdata : IsGameData f h g C) (hT : 0 < T) :
    IsTerminalViscositySolution (Set.Ioo 0 T)
        (fun _ x p => upperIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
        (fun z => upperGameValue f h g T z.1 z.2) ∧
      (∀ x, upperGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
        ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2) ''
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
  sorry

/-- **Theorem 3.4 (i), existence** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203; the book proves only the assertion for `U`).

For `T > 0`, the lower value `V` is a bounded, uniformly continuous terminal-value viscosity
solution, in the sense of Definition 3.1, of `V_t + H⁻(x, DV) = 0` on `(0, T) × ℝⁿ`, and
`V(T, ·) = g`. -/
theorem lowerGameValue_isViscositySolution (hdata : IsGameData f h g C) (hT : 0 < T) :
    IsTerminalViscositySolution (Set.Ioo 0 T)
        (fun _ x p => lowerIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
        (fun z => lowerGameValue f h g T z.1 z.2) ∧
      (∀ x, lowerGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
        ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) ''
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
  sorry

/-- **Theorem 3.4 (ii), uniqueness** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203): for `T > 0`, the upper value `U` is the only bounded,
uniformly continuous terminal-value viscosity solution of `v_t + H⁺(x, Dv) = 0` on
`(0, T) × ℝⁿ` with `v(T, ·) = g`. It follows from the comparison principle for terminal value
problems, since `H⁺` is Lipschitz (Lemma 3.3). -/
theorem upperGameValue_unique (hdata : IsGameData f h g C) (hT : 0 < T)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => upperIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) v)
    (hv_term : ∀ x, v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      v p = upperGameValue f h g T p.1 p.2 := by
  sorry

/-- **Theorem 3.4 (i), uniqueness** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203): for `T > 0`, the lower value `V` is the only bounded,
uniformly continuous terminal-value viscosity solution of `v_t + H⁻(x, Dv) = 0` on
`(0, T) × ℝⁿ` with `v(T, ·) = g`. -/
theorem lowerGameValue_unique (hdata : IsGameData f h g C) (hT : 0 < T)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) v)
    (hv_term : ∀ x, v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      v p = lowerGameValue f h g T p.1 p.2 := by
  sorry

/-- **Corollary 3.6** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 218-230): if the minimax condition `H⁻ = H⁺` holds (Definition
3.5), then `U = V` on `[0, T] × ℝⁿ`, and this common function is the viscosity solution of
`u_t + H(x, Du) = 0` with `u(T, ·) = g`, where `H = H⁻ = H⁺`. -/
theorem upperGameValue_eq_lowerGameValue_of_minimax (hdata : IsGameData f h g C) (hT : 0 < T)
    (hminimax : IsaacsMinimaxCondition f h) :
    (∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      upperGameValue f h g T p.1 p.2 = lowerGameValue f h g T p.1 p.2) ∧
    IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => upperGameValue f h g T z.1 z.2) := by
  sorry

end Final

end PDEBase.HamiltonJacobi

end
