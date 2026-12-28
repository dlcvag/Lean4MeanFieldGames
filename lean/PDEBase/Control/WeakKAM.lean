/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.LaxOleinikViscosity
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime
import PDEBase.HamiltonJacobi.ViscosityOpen

/-! # Weak KAM Solutions for the Lax–Oleinik Semigroup

This file formalizes Theorem 7.5 (the weak KAM theorem, `chapter-weakkam.tex`, lines 196–214,
label `thm: weak KAM theorem`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, under the standing hypothesis `IsPeriodicTonelli L θ`: there exist `v ∈ C(ℝⁿ)`
(`ℤⁿ`-periodic) and `c ∈ ℝ` (in fact
`c = effectiveHamiltonian (isPeriodicCoerciveHamiltonian_hamOfTonelli hL) 0`) such that
`laxOleinikSemigroup L t v x + c * t = v x` for all `t ≥ 0` and `x ∈ ℝⁿ`.

Following the book, `v` and `c` come from the cell problem at `P = 0`
(`exists_lipschitz_cell_solution`), and the identity `T_t⁻ v = v - c * t` is proved from the
comparison theorems for separated Lipschitz static sub- and supersolutions
(`viscosity_comparison_of_static_lipschitz_supersolution` and
`viscosity_comparison_of_static_lipschitz_subsolution`) applied to `laxOleinikSemigroup L t v`.

## Main declarations

* `PDEBase.Control.laxOleinikSemigroup_of_isCellSolution`: a continuous periodic cell solution at
  `p = 0` gives `laxOleinikSemigroup L t v x + c * t = v x`.
* `PDEBase.Control.exists_weakKAM_solution`: Theorem 7.5 (existence of a backward weak KAM
  solution). -/

open Set Filter Topology Metric

open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-- **Weak KAM property of cell solutions** (proof of Theorem 7.5, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 207–214): under
`IsPeriodicTonelli L θ`, if `v` is continuous, `ℤⁿ`-periodic, and solves the cell problem
`hamOfTonelli L y (0 + Dv) = c`, then `laxOleinikSemigroup L t v x + c * t = v x` for all
`t ≥ 0` and `x ∈ ℝⁿ`. -/
theorem laxOleinikSemigroup_of_isCellSolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hv : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli L) 0 c v) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
      laxOleinikSemigroup L t v x + c * t = v x := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Kv, hv_lip⟩ := hH.exists_lipschitz_of_subsolution 0 c hv_cont hv.1
  have hv' : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
      (fun y _ q => hamOfTonelli L y q - c) v := by
    have hv0 := hv
    dsimp only [PDEBase.HamiltonJacobi.IsCellSolution] at hv0
    simpa only [zero_add] using hv0
  have hv_bdd : Bornology.IsBounded (Set.range v) :=
    PDEBase.HamiltonJacobi.isBounded_range_of_periodic hv_cont hv_per
  have hvisc := laxOleinikSemigroup_isViscositySolution hL hv_cont hv_per
  intro t ht x
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have htT : t ∈ Set.Ico 0 T := ⟨ht, by linarith⟩
  have hsol : PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
      (fun _ y q => hamOfTonelli L y
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => laxOleinikSemigroup L q.1 v q.2) :=
    PDEBase.HamiltonJacobi.isViscositySolution_mono isOpen_Ioo (fun _ hr => hr.1) hvisc.1
  have hup := PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution
    (C := 0) hT (fun R _ => hH.uniformContinuousOn_ball R) (hvisc.2.2.1 T) (hvisc.2.2.2 T)
    hv_bdd hv_lip hsol.1 hv'.2 (fun y => by rw [hvisc.2.1 y, add_zero]) t htT x
  have hlo := PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution
    (C := 0) hT (fun R _ => hH.uniformContinuousOn_ball R) (hvisc.2.2.1 T) (hvisc.2.2.2 T)
    hv_bdd hv_lip hsol.2 hv'.1 (fun y => by rw [hvisc.2.1 y, sub_zero]) t htT x
  linarith

/-- **Theorem 7.5 (Weak KAM Theorem)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 196–214, label `thm: weak KAM theorem`): under
`IsPeriodicTonelli L θ`, there exist a continuous `ℤⁿ`-periodic function `v : ℝⁿ → ℝ` and a real
constant `c` (namely `effectiveHamiltonian (isPeriodicCoerciveHamiltonian_hamOfTonelli hL) 0`) such
that `laxOleinikSemigroup L t v x + c * t = v x` for all `t ≥ 0` and `x ∈ ℝⁿ`. -/
theorem exists_weakKAM_solution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      Continuous v ∧ AnalysisBase.Domains.IsPeriodic v ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
          laxOleinikSemigroup L t v x + c * t = v x := by
  obtain ⟨c, v, _, hv_lip, hv_per, _, hv_sol⟩ :=
    (isPeriodicCoerciveHamiltonian_hamOfTonelli hL).exists_lipschitz_cell_solution 0
  exact ⟨v, c, hv_lip.continuous, hv_per,
    laxOleinikSemigroup_of_isCellSolution hL hv_lip.continuous hv_per hv_sol⟩

end PDEBase.Control

end
