/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.CellProblem

/-!
# The effective Hamiltonian as an infimum and a supremum

This file formalizes Theorem 4.11 (`General representation for effective H`,
`chapter-periodic.tex`, statement lines 742-749, proof lines 751-771) of Hung V. Tran,
*Hamilton-Jacobi Equations: Theory and Applications*: `H̄(p)` is the least level `c` for which
`H(y, p + Dv) ≤ c` has a continuous periodic viscosity subsolution, and the greatest level `c`
for which `H(y, p + Dv) ≥ c` has a continuous periodic viscosity supersolution.

The torus is not used: periodic functions on `ℝⁿ`, as in `CellProblem.lean`. The sets are stated
with `IsLeast` and `IsGreatest`, so `H̄(p)` belongs to each and bounds it, and neither can be a
junk value of `sInf` or `sSup`.

## Proof outline (the book's)

The cell solution is a subsolution and a supersolution at level `H̄(p)`, so `H̄(p)` is in both
sets. If a subsolution `v₁` has level `c₁ < H̄(p)`, comparison with the (Lipschitz) cell solution
`v` for `δ w + H(y, p + Dw) = (c₁ + H̄(p))/2` gives `v₁ ≤ v`, and the same for `v₁ + C`, which is
absurd. The supersolution half is the same with the roles exchanged; the Lipschitz function in
the comparison is then the cell solution, used as the subsolution.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private lemma bounded_range_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (C : ℝ) :
    Bornology.IsBounded (Set.range fun y => f y + C) := by
  obtain ⟨B, hB⟩ := hf.subset_closedBall (0 : ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨B + |C|, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := hB ⟨x, rfl⟩
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this ⊢
  have := abs_add_le (f x) C
  linarith

/-- **Theorem 4.11, first formula** (Tran, `General representation for effective H`,
`chapter-periodic.tex`, statement lines 742-749, proof lines 751-771): `H̄(p)` is the least level
`c` such that some continuous periodic `v` is a viscosity subsolution of `H(y, p + Dv) ≤ c` in
`ℝⁿ`. The book writes `v ∈ C(𝕋ⁿ)`, which is a continuous `ℤⁿ`-periodic function on `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsLeast {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧
      IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (effectiveHamiltonian hH p) := by
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  refine ⟨⟨v, hvc, hvp, hvs.1⟩, ?_⟩
  rintro c ⟨v₁, hv₁c, hv₁p, hv₁s⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p _ hvc hvs.1
  have hv₁b := isBounded_range_of_periodic hv₁c hv₁p
  have hvb := isBounded_range_of_periodic hvc hvp
  set C : ℝ := v 0 - v₁ 0 + 1 with hC
  have hcomp := hH.comparison p hlt (v₁ := fun y => v₁ y + C) (v₂ := v) (L := L)
    (hv₁c.add continuous_const) (bounded_range_add_const hv₁b C) hvb hL
    (subsolution_add_const (fun y r r' q => rfl) C hv₁s) hvs.2 0
  linarith

/-- **Theorem 4.11, second formula** (Tran, `General representation for effective H`,
`chapter-periodic.tex`, statement lines 742-749, proof lines 751-771, "the other part follows in a
similar way"): `H̄(p)` is the greatest level `c` such that some continuous periodic `v` is a
viscosity supersolution of `H(y, p + Dv) ≥ c` in `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGreatest {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧
      IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (effectiveHamiltonian hH p) := by
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  refine ⟨⟨v, hvc, hvp, hvs.2⟩, ?_⟩
  rintro c ⟨v₂, hv₂c, hv₂p, hv₂s⟩
  by_contra hlt
  push Not at hlt
  have hv₂b := isBounded_range_of_periodic hv₂c hv₂p
  have hvb := isBounded_range_of_periodic hvc hvp
  set C : ℝ := v₂ 0 - v 0 + 1 with hC
  have hsubC := subsolution_add_const (fun y r r' q => rfl) C hvs.1
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p _ (hvc.add continuous_const) hsubC
  have hcomp := hH.comparison_of_lipschitz_left p hlt (v₁ := fun y => v y + C) (v₂ := v₂)
    (L := L) hv₂c (bounded_range_add_const hvb C) hv₂b hL hsubC hv₂s 0
  linarith

end PDEBase.HamiltonJacobi

end
