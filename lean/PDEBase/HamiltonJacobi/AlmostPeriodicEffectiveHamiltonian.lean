/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.AlmostPeriodicCell

/-!
# Inf-sup formulas and bounds for the almost periodic effective Hamiltonian

This file formalizes Theorem 5.13 (`thm: AP formula H bar 1`, statement lines 523–537, proof lines
539–560) and Corollary 5.14 (`cor: AP bound H bar`, statement lines 566–574, proof lines 577–584)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-almostperiodic.tex`).

## Main declarations (all under `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian`)

* `isGLB_almostPeriodicEffectiveHamiltonian`
* `isLUB_almostPeriodicEffectiveHamiltonian`
* `isGLB_almostPeriodicEffectiveHamiltonian_lipschitz`
* `almostPeriodicEffectiveHamiltonian_rough_bounds`
* `almostPeriodicEffectiveHamiltonian_coercive`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Theorem 5.13: inf and sup representation formulas for `H̄` -/

/-- **Theorem 5.13, infimum formula** (Tran, `thm: AP formula H bar 1`,
`chapter-almostperiodic.tex`, lines 523–530, proof lines 539–560): `H̄(p)` is the greatest lower
bound of the levels `c` for which `H(y, p + Dv) ≤ c` has a bounded uniformly continuous viscosity
subsolution in `ℝⁿ`. Stated with `IsGLB` so no junk value occurs. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB
      {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  let S : Set ℝ := {c : ℝ | ∃ v : Eu n → ℝ,
    Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
    IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
  have hlow : almostPeriodicEffectiveHamiltonian hH p ∈ lowerBounds S := by
    rintro c ⟨v, hvb, hvu, hvs⟩
    by_contra hcon
    push Not at hcon
    let δ : ℝ := (almostPeriodicEffectiveHamiltonian hH p - c) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨w, hwb, hwu, -, hwp⟩ := hH.exists_almostPeriodicApproxCorrector p hδ
    have hle := hH.le_of_subsolution_supersolution p hvu.continuous hvb hwu.continuous hwb hvs hwp
    dsimp only [δ] at hle
    linarith
  refine ⟨hlow, fun b hb => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hwb, hwu, hws, -⟩ := hH.exists_almostPeriodicApproxCorrector p hε
  exact hb ⟨w, hwb, hwu, hws⟩

/-- **Theorem 5.13, supremum formula** (Tran, `thm: AP formula H bar 1`,
`chapter-almostperiodic.tex`, lines 523–530, proof lines 539–560): `H̄(p)` is the least upper
bound of the levels `c` for which `H(y, p + Dv) ≥ c` has a bounded uniformly continuous viscosity
supersolution in `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isLUB_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsLUB
      {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
        IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  let S : Set ℝ := {c : ℝ | ∃ v : Eu n → ℝ,
    Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
    IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c) v}
  have hup : almostPeriodicEffectiveHamiltonian hH p ∈ upperBounds S := by
    rintro c ⟨v, hvb, hvu, hvp⟩
    by_contra hcon
    push Not at hcon
    let δ : ℝ := (c - almostPeriodicEffectiveHamiltonian hH p) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨w, hwb, hwu, hws, -⟩ := hH.exists_almostPeriodicApproxCorrector p hδ
    have hle := hH.le_of_subsolution_supersolution p hwu.continuous hwb hvu.continuous hvb hws hvp
    dsimp only [δ] at hle
    linarith
  refine ⟨hup, fun b hb => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hwb, hwu, -, hwp⟩ := hH.exists_almostPeriodicApproxCorrector p hε
  have := hb ⟨w, hwb, hwu, hwp⟩
  linarith

/-- **Theorem 5.13, `BUC ∩ Lip` variant** (Tran, `chapter-almostperiodic.tex`, lines 532–537):
restricting to Lipschitz subsolutions yields the exact same infimum `H̄(p)`, since coercivity
makes every subsolution Lipschitz (`exists_lipschitz_of_subsolution`). -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB
      {c : ℝ | ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0),
        Bornology.IsBounded (Set.range v) ∧ LipschitzWith L v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  have heq :
      {c : ℝ | ∃ (v : Eu n → ℝ) (L : ℝ≥0),
        Bornology.IsBounded (Set.range v) ∧ LipschitzWith L v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v} =
      {c : ℝ | ∃ v : Eu n → ℝ,
        Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v} := by
    ext c
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, L, hvb, hvL, hvs⟩
      exact ⟨v, hvb, hvL.uniformContinuous, hvs⟩
    · rintro ⟨v, hvb, hvu, hvs⟩
      obtain ⟨L, hvL⟩ := hH.exists_lipschitz_of_subsolution p c hvu.continuous hvs
      exact ⟨v, L, hvb, hvL, hvs⟩
  rw [heq]
  exact hH.isGLB_almostPeriodicEffectiveHamiltonian p

/-! ### Corollary 5.14: rough bounds and coercivity of `H̄` -/

/-- **Corollary 5.14, rough bounds** (Tran, `cor: AP bound H bar`, `chapter-almostperiodic.tex`,
statement lines 566–574, proof lines 577–584): `⨅ y, H y p ≤ H̄(p) ≤ ⨆ y, H y p`. Proved by
testing Theorem 5.13 with `φ ≡ 0`, with `BddBelow` and `BddAbove` supplied by `exists_bound`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    (⨅ y, H y p) ≤ almostPeriodicEffectiveHamiltonian hH p ∧
      almostPeriodicEffectiveHamiltonian hH p ≤ ⨆ y, H y p := by
  obtain ⟨B, hB⟩ := hH.exists_bound ‖p‖
  have hbdd_above : BddAbove (Set.range fun y : Eu n => H y p) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hB y p le_rfl)).2⟩
  have hbdd_below : BddBelow (Set.range fun y : Eu n => H y p) :=
    ⟨-B, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hB y p le_rfl)).1⟩
  have hbdd0 : Bornology.IsBounded (Set.range (fun _ : Eu n => (0 : ℝ))) :=
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 0)).subset
      (by rintro _ ⟨_, rfl⟩; exact mem_closedBall_self le_rfl)
  have hgrad0 : ∀ y : Eu n, gradient (fun _ : Eu n => (0 : ℝ)) y = 0 := fun y => by
    simp [gradient, fderiv_const_apply]
  have hlow : (⨅ y, H y p) ≤ almostPeriodicEffectiveHamiltonian hH p := by
    refine (hH.isLUB_almostPeriodicEffectiveHamiltonian p).1 ⟨fun _ => 0, hbdd0,
      uniformContinuous_const, ?_⟩
    refine isStaticViscositySupersolution_of_contDiffOn isOpen_univ contDiffOn_const fun y _ => ?_
    rw [hgrad0, add_zero]
    exact sub_nonneg.mpr (ciInf_le hbdd_below y)
  have hup : almostPeriodicEffectiveHamiltonian hH p ≤ ⨆ y, H y p := by
    refine (hH.isGLB_almostPeriodicEffectiveHamiltonian p).1 ⟨fun _ => 0, hbdd0,
      uniformContinuous_const, ?_⟩
    refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun y _ => ?_
    rw [hgrad0, add_zero]
    exact sub_nonpos.mpr (le_ciSup hbdd_above y)
  exact ⟨hlow, hup⟩

/-- **Corollary 5.14, coercivity of `H̄`** (Tran, `cor: AP bound H bar`,
`chapter-almostperiodic.tex`, lines 566–584): `H̄(p) → +∞` as `‖p‖ → ∞`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_coercive
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      M ≤ almostPeriodicEffectiveHamiltonian hH p := by
  intro M
  obtain ⟨R, hR⟩ := hH.coercive M
  exact ⟨R, fun p hp =>
    (le_ciInf fun y => hR y p hp).trans
      (hH.almostPeriodicEffectiveHamiltonian_rough_bounds p).1⟩

end PDEBase.HamiltonJacobi
