/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingTwoSided
import PDEBase.HamiltonJacobi.HomogenizationRate.Lipschitz

/-!
# From a corrector family to a rate

The two rate theorems of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2375–2700) differ only in the corrector family used in the doubling
argument. This file packages the doubling estimate for the data of the theorems: a `C¹` periodic
coercive Hamiltonian, the solutions `u^ε` and `u`, uniform Lipschitz bounds, and a corrector family.

## Main declarations

* `PDEBase.HamiltonJacobi.rate_bound_of_family`
* `PDEBase.HamiltonJacobi.exists_lipschitz_constants`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **The doubling estimate for a corrector family**: all constants as in `RateData.Valid`. -/
theorem rate_bound_of_family {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {uE u : ℝ × Eu n → ℝ}
    {ε ρ δ Lξ M B R LH Lc L C M0 : ℝ} {w : Eu n → Eu n → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 ≤ δ) (hLξ : 0 ≤ Lξ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hLH : 0 ≤ LH) (hLc : 0 ≤ Lc) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hM0 : 0 ≤ M0) (hRR1 : 2 * L + 2 * C + 2 + 2 ≤ R) (hsmall : ε * M * R ≤ ρ)
    (hLξsmall : ε * Lξ ^ 2 ≤ 1)
    (hw : IsCorrectorFamily H (effectiveHamiltonian hH) R δ Lξ M B w)
    (hHL : ∀ y y' A A' : Eu n, ‖A‖ ≤ R + 2 * Lξ + 3 → ‖A'‖ ≤ R + 2 * Lξ + 3 →
      |H y A - H y' A'| ≤ LH * (‖y - y'‖ + ‖A - A'‖))
    (hcL : ∀ A A' : Eu n, ‖A‖ ≤ R → ‖A'‖ ≤ R →
      |effectiveHamiltonian hH A - effectiveHamiltonian hH A'| ≤ Lc * ‖A - A'‖)
    (hsolE : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) uE)
    (hsolu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) u)
    (hlipE : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |uE (t, x) - uE (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hlipU : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hbd : ∀ x : Eu n, |uE (0, x)| ≤ M0) (hinit : ∀ x : Eu n, u (0, x) = uE (0, x)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : Eu n, |uE (t, x) - u (t, x)| ≤
      (L + C) * (ρ * (2 * L + 2 * C + 2)) + 2 * ε * B +
        2 * (δ + LH * (2 * ρ * Lξ + 4 * (ε * M / ρ) + ρ) + 4 * Lc * (ε * M / ρ) + ρ) * t := by
  intro t ht x
  let D : RateData n :=
    { H := H, c := effectiveHamiltonian hH, w := w, uE := uE, uu := u, ε := ε, ρ := ρ,
      δ := δ, Lξ := Lξ, M := M, B := B, R := R, LH := LH, Lc := Lc, L := L, C := C, M0 := M0 }
  have hV : D.Valid :=
    { hε := hε, hε1 := hε1, hρ := hρ, hρ1 := hρ1, hδ := hδ, hLξ := hLξ, hM := hM, hB := hB,
      hLH := hLH, hLc := hLc, hL := hL, hC := hC, hM0 := hM0, hRR1 := hRR1, hsmall := hsmall,
      hLξsmall := hLξsmall, hw := hw, hHL := hHL, hcL := hcL, hsub := hsolE.1, hsup := hsolu.2,
      hlipE := hlipE, hlipU := hlipU, hbd := hbd, hinit := hinit }
  exact hV.abs_bound hsolE.2 hsolu.1 ht x

/-- Lipschitz constants of `H` and `H̄` for the doubling argument: on every ball. -/
theorem exists_lipschitz_constants {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H))
    (R R' : ℝ) :
    ∃ LH Lc : ℝ, 0 ≤ LH ∧ 0 ≤ Lc ∧
      (∀ y y' A A' : Eu n, ‖A‖ ≤ R' → ‖A'‖ ≤ R' →
        |H y A - H y' A'| ≤ LH * (‖y - y'‖ + ‖A - A'‖)) ∧
      (∀ A A' : Eu n, ‖A‖ ≤ R → ‖A'‖ ≤ R →
        |effectiveHamiltonian hH A - effectiveHamiltonian hH A'| ≤ Lc * ‖A - A'‖) := by
  obtain ⟨LH, hLH0, hLH⟩ := exists_lipschitz_of_periodic_contDiff hH.periodic hC1 R'
  have hLip : ∀ r : ℝ, ∃ L : ℝ≥0, ∀ y, LipschitzOnWith L (H y) (closedBall (0 : Eu n) r) := by
    intro r
    obtain ⟨L, hL0, hL⟩ := exists_lipschitz_of_periodic_contDiff hH.periodic hC1 r
    refine ⟨L.toNNReal, fun y => LipschitzOnWith.of_dist_le_mul fun A hA A' hA' => ?_⟩
    rw [mem_closedBall_zero_iff] at hA hA'
    have := hL y y A A' hA hA'
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]
    simpa using this
  obtain ⟨Lc, hLc⟩ := hH.lipschitzOnWith_effectiveHamiltonian hLip R
  refine ⟨LH, Lc, hLH0, Lc.coe_nonneg, hLH, fun A A' hA hA' => ?_⟩
  have := hLc.dist_le_mul A (by simpa using hA) A' (by simpa using hA')
  rw [Real.dist_eq, dist_eq_norm] at this
  exact this

end PDEBase.HamiltonJacobi

end
