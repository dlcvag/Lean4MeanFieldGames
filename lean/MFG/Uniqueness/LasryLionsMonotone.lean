/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import MFG.Spec.Uniqueness.Basic

/-!
# Pointwise Lasry–Lions Monotonicity and Periodic Laplacian Integration by Parts

This module formalizes the pointwise Lasry–Lions monotonicity structure for general non-separated
and separated Hamiltonians on `EuclideanSpace ℝ (Fin d)` together with the `C²` periodic Laplacian
integration-by-parts identity on the fundamental cell `euclideanCell d`:

* `MFG.Uniqueness.IsLasryLionsMonotone`: the pointwise joint monotonicity condition `(hmon)` of
  Lasry and Lions (`FerreiraGomesUcer2025` Assumption 2.1, eq. `(hmon)`; `GomesUcer2026`
  Assumption 1).
* `MFG.Uniqueness.spatialLaplacian`: classical spatial Laplacian
  `∑ i, partialDeriv i (partialDeriv i u) x`.
* `MFG.Uniqueness.lasryLions_antitone_in_m`: `m ↦ H x p m` is nonincreasing on `(0, ∞)`
  (`FerreiraGomesUcer2025` Remark 2.2; `GomesUcer2026` Remark 2.1).
* `MFG.Uniqueness.lasryLions_dpH_monotone_in_p`: `p ↦ DpH x p m` is monotone for `m > 0`
  (`FerreiraGomesUcer2025` Remark 2.2; `GomesUcer2026` Remark 2.1).
* `MFG.Uniqueness.bregman_lasryLions_identity` and `MFG.Uniqueness.bregman_lasryLions_nonneg`:
  Bregman-divergence decomposition of the separated Lasry–Lions Hamiltonian pairing, generalizing
  the quadratic identity of Gomes–Pimentel–Voskanyan (2016), eq. (1.24), p. 13.
* `MFG.Uniqueness.periodic_cell_laplacian_ibp_c2`: integration by parts for `spatialLaplacian u`
  against a `C¹` periodic function on `euclideanCell d`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.CylinderGreen

namespace MFG.Uniqueness

noncomputable section

/-- **First slice of Lasry–Lions monotonicity** (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8;
Gomes–Üçer 2026, Remark 2.1, p. 11): setting `p₁ = p₂ = p` in `IsLasryLionsMonotone` shows that
`m ↦ H x p m` is nonincreasing on `(0, ∞)`. -/
theorem lasryLions_antitone_in_m {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hle : m₁ ≤ m₂) :
    H x p m₂ ≤ H x p m₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h := hLL x p p m₁ m₂ hm₁ hm₂
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero] at h
    by_contra hgt
    replace hgt := not_le.mp hgt
    have hneg : (-H x p m₁ + H x p m₂) * (m₁ - m₂) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- **Second slice of Lasry–Lions monotonicity** (Ferreira–Gomes–Üçer 2025, Remark 2.2, p. 8;
Gomes–Üçer 2026, Remark 2.1, p. 11): setting `m₁ = m₂ = m > 0` in `IsLasryLionsMonotone` shows
that `p ↦ DpH x p m` is a monotone operator on `EuclideanSpace ℝ (Fin d)`. -/
theorem lasryLions_dpH_monotone_in_p {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)}
    (hLL : IsLasryLionsMonotone H DpH)
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m : ℝ} (hm : 0 < m) :
    0 ≤ ∑ i : Fin d, (DpH x p₁ m i - DpH x p₂ m i) * (p₁ i - p₂ i) := by
  have h := hLL x p₁ p₂ m m hm hm
  simp only [sub_self, mul_zero, zero_add] at h
  have hfac :
      (∑ i : Fin d, (m * DpH x p₁ m i - m * DpH x p₂ m i) * (p₁ i - p₂ i)) =
        m * ∑ i : Fin d, (DpH x p₁ m i - DpH x p₂ m i) * (p₁ i - p₂ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac] at h
  exact nonneg_of_mul_nonneg_right h hm

/-- **Bregman–Lasry–Lions algebraic identity** (generalizing Gomes–Pimentel–Voskanyan 2016,
Chapter 1, eq. (1.24), printed p. 13, and Ferreira–Gomes–Tada 2021, Proposition 5.4): for any
Hamiltonian `H₀(x, p)` and vector field `DpH₀(x, p)`, the separated Lasry–Lions cross-term equals
the `m₁, m₂`-weighted sum of the two first-order Taylor remainders (Bregman divergences) of
`H₀(x, ·)`. -/
theorem bregman_lasryLions_identity {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (m₁ m₂ : ℝ) :
    (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) =
      m₁ * (H₀ x p₂ - H₀ x p₁ - ∑ i : Fin d, DpH₀ x p₁ i * (p₂ i - p₁ i)) +
        m₂ * (H₀ x p₁ - H₀ x p₂ - ∑ i : Fin d, DpH₀ x p₂ i * (p₁ i - p₂ i)) := by
  have hsum :
      m₁ * (∑ i : Fin d, DpH₀ x p₁ i * (p₂ i - p₁ i)) +
        m₂ * (∑ i : Fin d, DpH₀ x p₂ i * (p₁ i - p₂ i)) =
      -(∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Nonnegativity of the separated Lasry–Lions Hamiltonian term** (generalizing
Gomes–Pimentel–Voskanyan 2016, Chapter 1, eq. (1.24), printed p. 13): whenever `m₁, m₂ ≥ 0` and
`H₀(x, ·)` satisfies the supporting-hyperplane convexity inequality with gradient `DpH₀(x, ·)`,
the separated Lasry–Lions cross-term is nonnegative. -/
theorem bregman_lasryLions_nonneg {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (hconv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ (-H₀ x p₁ + H₀ x p₂) * (m₁ - m₂) +
        ∑ i : Fin d, (m₁ * DpH₀ x p₁ i - m₂ * DpH₀ x p₂ i) * (p₁ i - p₂ i) := by
  rw [bregman_lasryLions_identity]
  exact add_nonneg (mul_nonneg hm₁ (hconv x p₁ p₂)) (mul_nonneg hm₂ (hconv x p₂ p₁))

/-- **Periodic integration by parts for the spatial Laplacian** (used in
Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13): for a `C²` spatially periodic
function `u` and a `C¹` spatially periodic function `v`, integrating `spatialLaplacian u * v`
over `euclideanCell d` shifts one derivative onto `v` with no boundary term. -/
theorem periodic_cell_laplacian_ibp_c2 {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_per : IsPeriodic u) (hv_per : IsPeriodic v)
    (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 1 v) :
    (∫ x in euclideanCell d, spatialLaplacian u x * v x) =
      -(∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) := by
  have hdu_c1 (i : Fin d) : ContDiff ℝ 1 (partialDeriv i u) :=
    (hu_reg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd2u_cont (i : Fin d) : Continuous (partialDeriv i (partialDeriv i u)) :=
    ((hdu_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdu_cont (i : Fin d) : Continuous (partialDeriv i u) := (hdu_c1 i).continuous
  have hdv_cont (i : Fin d) : Continuous (partialDeriv i v) :=
    (hv_reg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv_cont : Continuous v := hv_reg.continuous
  unfold spatialLaplacian
  simp_rw [Finset.sum_mul]
  have hsum_lhs :
      (∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i (partialDeriv i u) x * v x) =
        ∑ i : Fin d, ∫ x in euclideanCell d, partialDeriv i (partialDeriv i u) x * v x := by
    simpa only [Finset.sum_apply, Pi.mul_apply] using MeasureTheory.integral_finsetSum Finset.univ
      (fun i _ => integrableOn_euclideanCell ((hd2u_cont i).mul hv_cont))
  have hsum_rhs :
      (∫ x in euclideanCell d, ∑ i : Fin d, partialDeriv i u x * partialDeriv i v x) =
        ∑ i : Fin d, ∫ x in euclideanCell d, partialDeriv i u x * partialDeriv i v x := by
    simpa only [Finset.sum_apply, Pi.mul_apply] using MeasureTheory.integral_finsetSum Finset.univ
      (fun i _ => integrableOn_euclideanCell ((hdu_cont i).mul (hdv_cont i)))
  rw [hsum_lhs, hsum_rhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    periodic_cell_integration_by_parts_c1 (hdu_c1 i) hv_reg (hu_per.partialDeriv i) hv_per i

end
end MFG.Uniqueness
