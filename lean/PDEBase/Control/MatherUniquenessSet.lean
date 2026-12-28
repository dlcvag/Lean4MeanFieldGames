/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherMinimization

/-!
# The projected Mather set is a uniqueness set (Theorem 7.14)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Theorem 7.14 (`thm: Mather set as
uniqueness set`, `chapter-weakkam.tex`, lines 475–480, proof lines 483–509) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: two continuous periodic cell solutions at
level `c` that agree on `projectedMatherSet L` are equal everywhere.

## Proof outline

For any `x ∈ ℝⁿ`, `exists_timeAverage_matherMeasure` applied to the first solution `u₁` yields a
flow-invariant probability measure `μ` attaining `∫ L dμ = -c` (hence a Mather measure by
Theorem 7.9) such that `u₂(x) - u₁(x) ≤ ∫ (u₂ - u₁) ∘ π dμ`. Since `μ` is supported in
`matherSetTorus L`, every point in `spt μ` lifts to `matherSet L` and projects to
`projectedMatherSet L`, where `u₁ = u₂`. Because `μ` assigns measure zero to the complement of its
support, the integral vanishes and `u₂(x) ≤ u₁(x)`. Exchanging `u₁` and `u₂` yields equality.

## Main declarations

* `PDEBase.Control.eq_of_eqOn_projectedMatherSet_aux`: Theorem 7.14.
-/

set_option autoImplicit false

open MeasureTheory Set

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

private lemma le_of_eqOn_projectedMatherSet (hL : IsPeriodicTonelli L θ) {c : ℝ}
    {u₁ u₂ : Euc n → ℝ} (hu₁_cont : Continuous u₁) (hu₁_per : IsPeriodic u₁)
    (hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsPeriodic u₂)
    (hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)
    (heq : Set.EqOn u₁ u₂ (projectedMatherSet L)) (x : Euc n) :
    u₂ x ≤ u₁ x := by
  have hc : IsCellConstant (hamOfTonelli L) 0 c := ⟨u₁, hu₁_cont, hu₁_per, hu₁⟩
  obtain ⟨μ, hinv, _, hL_int, hL_eq, hle⟩ :=
    exists_timeAverage_matherMeasure hL hu₁_cont hu₁_per hu₁ x
  have hμ : IsMatherMeasure L μ := isMatherMeasure_of_integral_eq_neg hL hc μ hinv hL_int hL_eq
  have hsupp_sub : (μ : Measure (TorusPhase n)).support ⊆ matherSetTorus L := by
    intro q hq
    exact subset_closure (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨hμ, hq⟩⟩)
  have hproj_id : ∀ q : UnitAddTorus (Fin n), torusQuotient n (torusSection n q) = q := by
    intro q
    ext i
    have hi : (torusQuotient n (torusSection n q)) i =
        ((cellEquiv n).symm (cellEquiv n q)) i := rfl
    rw [hi, (cellEquiv n).symm_apply_apply]
  have hae_zero : (fun q : TorusPhase n => u₂ (torusSection n q.1) - u₁ (torusSection n q.1))
      =ᵐ[(μ : Measure (TorusPhase n))] 0 := by
    have hae_supp : ∀ᵐ q ∂(μ : Measure (TorusPhase n)),
        q ∈ (μ : Measure (TorusPhase n)).support :=
      ae_iff.2 (Measure.measure_compl_support (μ := (μ : Measure (TorusPhase n))))
    filter_upwards [hae_supp] with q hq
    have hq_torus : q ∈ matherSetTorus L := hsupp_sub hq
    have hq_lift : (torusSection n q.1, q.2) ∈ matherSet L := by
      change torusPhaseProj n (torusSection n q.1, q.2) ∈ matherSetTorus L
      have heq_q : torusPhaseProj n (torusSection n q.1, q.2) = q := by
        ext
        · exact congrFun (hproj_id q.1) _
        · rfl
      rwa [heq_q]
    have hmem : torusSection n q.1 ∈ projectedMatherSet L :=
      ⟨(torusSection n q.1, q.2), hq_lift, rfl⟩
    simp [heq hmem]
  have hint0 : ∫ q, (u₂ (torusSection n q.1) - u₁ (torusSection n q.1))
      ∂(μ : Measure (TorusPhase n)) = 0 := by
    rw [integral_congr_ae hae_zero]
    simp
  have hbound := hle hu₂_cont hu₂_per hu₂
  rw [hint0] at hbound
  linarith

/-- **Theorem 7.14, the projected Mather set is a uniqueness set** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `thm: Mather set as uniqueness set`,
`chapter-weakkam.tex`, lines 475–480): two continuous periodic solutions of `H(x, Du) = c` that
agree on `projectedMatherSet L` are equal. -/
theorem eq_of_eqOn_projectedMatherSet_aux (hL : IsPeriodicTonelli L θ) {c : ℝ}
    {u₁ u₂ : Euc n → ℝ} (hu₁_cont : Continuous u₁) (hu₁_per : IsPeriodic u₁)
    (hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsPeriodic u₂)
    (hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)
    (heq : Set.EqOn u₁ u₂ (projectedMatherSet L)) : u₁ = u₂ := by
  funext x
  exact le_antisymm
    (le_of_eqOn_projectedMatherSet hL hu₂_cont hu₂_per hu₂ hu₁_cont hu₁_per hu₁ heq.symm x)
    (le_of_eqOn_projectedMatherSet hL hu₁_cont hu₁_per hu₁ hu₂_cont hu₂_per hu₂ heq x)

end PDEBase.Control

end
