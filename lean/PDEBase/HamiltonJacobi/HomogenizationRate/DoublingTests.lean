/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.Basic
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingEstimates

/-!
# The three viscosity tests of the doubling argument

At an interior maximum point `(t, s, x, y, ξ, q)` of `Ψ` (`RateData.IsMaxPt`) one tests

* `u^ε` at `(t, x)`: the subsolution inequality of the oscillating equation,
* the corrector `w(·, q)` at `ξ`: the cell inequality `c(q) - δ ≤ H(ξ, q + g)`,
* `u` at `(s, y)`: the supersolution inequality of the effective equation,

as in the proof of Theorem 4.37 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`, lines 2460–2577), with the vectors
`g = α⁻¹ (x - εξ)`, `d = α⁻¹ (x - y - ρ q)` and the penalty gradient `G = γ x / √(1 + ‖x‖²)`.

## Main declarations

* `PDEBase.HamiltonJacobi.RateData.IsMaxPt.test_E`
* `PDEBase.HamiltonJacobi.RateData.IsMaxPt.test_cell`
* `PDEBase.HamiltonJacobi.RateData.IsMaxPt.test_U`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma hasDerivAt_sq_div (k c t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun t' : ℝ => (t' - c) ^ 2 / (2 * k)) ((t - c) / k) t := by
  have h := (((hasDerivAt_id t).sub_const c).pow 2).div_const (2 * k)
  refine h.congr_deriv ?_
  try simp only [id]
  field_simp
  ring

private lemma hasDerivAt_quad (η s t : ℝ) :
    HasDerivAt (fun t' : ℝ => η * (t' ^ 2 + s ^ 2)) (2 * η * t) t := by
  have h := (((hasDerivAt_id t).pow 2).add_const (s ^ 2)).const_mul η
  refine h.congr_deriv ?_
  try simp only [id]
  ring

private lemma hasDerivAt_lin (K s t : ℝ) :
    HasDerivAt (fun t' : ℝ => K * (t' + s)) K t := by
  have h := ((hasDerivAt_id t).add_const s).const_mul K
  refine h.congr_deriv ?_
  try simp only [id]
  ring

private lemma contDiff_sq_dist {n : ℕ} (c : Eu n) :
    ContDiff ℝ 1 (fun x : Eu n => ‖x - c‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

namespace RateData

variable {n : ℕ} {D : RateData n} {γ η t s : ℝ} {x y ξ q : EuclideanSpace ℝ (Fin n)}

/-- **Test of the oscillating equation** at `(t, x)`. -/
lemma IsMaxPt.test_E (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (ht : 0 < t) :
    (t - s) / D.ρ + D.K + 2 * η * t +
      D.H (D.ε⁻¹ • x) (D.ρ⁻¹ • (x - y) + D.α⁻¹ • (x - D.ε • ξ) + D.α⁻¹ • (x - y - D.ρ • q) +
        γ • ((sqrtPen x)⁻¹ • x)) ≤ 0 := by
  have hρ := hD.hρ
  have hα := hD.α_pos
  have ha : ContDiff ℝ 1 (fun t' : ℝ => D.uu (s, y) + D.ε * D.w ξ q + (t' - s) ^ 2 / (2 * D.ρ) +
      D.K * (t' + s) + η * (t' ^ 2 + s ^ 2)) := by fun_prop
  have hb : ContDiff ℝ 1 (fun x' : Eu n => ‖x' - y‖ ^ 2 / (2 * D.ρ) +
      ‖x' - D.ε • ξ‖ ^ 2 / (2 * D.α) + ‖x' - (y + D.ρ • q)‖ ^ 2 / (2 * D.α) +
      γ * sqrtPen x') :=
    ((((contDiff_sq_dist y).div_const _).add ((contDiff_sq_dist _).div_const _)).add
      ((contDiff_sq_dist _).div_const _)).add (contDiff_const.mul contDiff_sqrtPen)
  have hda : HasDerivAt (fun t' : ℝ => D.uu (s, y) + D.ε * D.w ξ q + (t' - s) ^ 2 / (2 * D.ρ) +
      D.K * (t' + s) + η * (t' ^ 2 + s ^ 2)) ((t - s) / D.ρ + D.K + 2 * η * t) t :=
    (((hasDerivAt_const t _).add (hasDerivAt_sq_div D.ρ s t hρ.ne')).add
      (hasDerivAt_lin D.K s t)).add (hasDerivAt_quad η s t) |>.congr_deriv (by ring)
  have hdb : HasFDerivAt (fun x' : Eu n => ‖x' - y‖ ^ 2 / (2 * D.ρ) +
      ‖x' - D.ε • ξ‖ ^ 2 / (2 * D.α) + ‖x' - (y + D.ρ • q)‖ ^ 2 / (2 * D.α) +
      γ * sqrtPen x')
      (innerSL ℝ (D.ρ⁻¹ • (x - y) + D.α⁻¹ • (x - D.ε • ξ) + D.α⁻¹ • (x - y - D.ρ • q) +
        γ • ((sqrtPen x)⁻¹ • x))) x := by
    have h1 := hasFDerivAt_scaledSqDist (k := D.ρ) hρ.ne' y x
    have h2 := hasFDerivAt_scaledSqDist (k := D.α) hα.ne' (D.ε • ξ) x
    have h3 := hasFDerivAt_scaledSqDist (k := D.α) hα.ne' (y + D.ρ • q) x
    have h4 := (hasFDerivAt_sqrtPen x).const_mul γ
    refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
    rw [sub_sub, map_add, map_add, map_add, map_smul]
    simp
  have key := sub_test_sep hD.hsub ht ha hb hda hdb (by
    intro t' ht' x'
    have h := hM.hmax t' s x' y ξ q ht'.le hM.hs hM.hq
    unfold Ψ Pen at h
    rw [sub_sub x' y (D.ρ • q), sub_sub x y (D.ρ • q)] at h
    beta_reduce
    linarith only [h])
  simpa only [toDual_symm_innerSL'] using key

/-- **The cell inequality** at `ξ`. -/
lemma IsMaxPt.test_cell (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) :
    D.c q - D.δ ≤ D.H ξ (q + D.α⁻¹ • (x - D.ε • ξ)) := by
  have hε := hD.hε
  have hρ := hD.hρ
  have hα := hD.α_pos
  set c' : Eu n := D.ε⁻¹ • x with hc'
  have hxc : ∀ ξ' : Eu n, x - D.ε • ξ' = D.ε • (c' - ξ') := by
    intro ξ'; rw [smul_sub, hc', smul_inv_smul₀ hε.ne']
  have hφ : HasFDerivAt (fun ξ' : Eu n => ‖ξ' - c'‖ ^ 2 / (2 * D.ρ))
      (innerSL ℝ (D.ρ⁻¹ • (ξ - c'))) ξ := hasFDerivAt_scaledSqDist hρ.ne' c' ξ
  have hnorm : ∀ ξ' : Eu n, ‖x - D.ε • ξ'‖ = D.ε * ‖ξ' - c'‖ := by
    intro ξ'
    rw [hxc, norm_smul, Real.norm_of_nonneg hε.le, norm_sub_rev]
  have hmin : IsLocalMin (fun ξ' : Eu n => D.w ξ' q + ‖ξ' - c'‖ ^ 2 / (2 * D.ρ)) ξ := by
    refine Filter.Eventually.of_forall (fun ξ' => ?_)
    have h := hM.hmax t s x y ξ' q hM.ht hM.hs hM.hq
    unfold Ψ Pen at h
    rw [hnorm ξ', hnorm ξ] at h
    have e : ∀ ξ'' : Eu n, (D.ε * ‖ξ'' - c'‖) ^ 2 / (2 * D.α) =
        D.ε * (‖ξ'' - c'‖ ^ 2 / (2 * D.ρ)) := by
      intro ξ''; unfold α; field_simp
    rw [e, e] at h
    have h2 : D.ε * (D.w ξ q + ‖ξ - c'‖ ^ 2 / (2 * D.ρ)) ≤
        D.ε * (D.w ξ' q + ‖ξ' - c'‖ ^ 2 / (2 * D.ρ)) := by linarith only [h]
    exact le_of_mul_le_mul_left h2 hε
  have hsg := isSubgradient_of_isLocalMin_add (v := fun ξ' : Eu n => D.w ξ' q) hφ hmin
  have hg : -(D.ρ⁻¹ • (ξ - c')) = D.α⁻¹ • (x - D.ε • ξ) := by
    rw [hxc, smul_smul, ← smul_neg, neg_sub]
    congr 1
    unfold α; field_simp
  rw [hg] at hsg
  exact hD.hw.sub ξ q _ hM.hq hsg

/-- **Test of the effective equation** at `(s, y)`. -/
lemma IsMaxPt.test_U (hD : D.Valid) (hM : D.IsMaxPt γ η t s x y ξ q) (hs : 0 < s) :
    0 ≤ (t - s) / D.ρ - D.K - 2 * η * s +
      D.c (D.ρ⁻¹ • (x - y) + D.α⁻¹ • (x - y - D.ρ • q)) := by
  have hρ := hD.hρ
  have hα := hD.α_pos
  set C0 : ℝ := D.uE (t, x) - D.ε * D.w ξ q - ‖x - D.ε • ξ‖ ^ 2 / (2 * D.α) - γ * sqrtPen x
    with hC0
  have ha : ContDiff ℝ 1 (fun s' : ℝ => C0 - ((s' - t) ^ 2 / (2 * D.ρ) + D.K * (s' + t) +
      η * (s' ^ 2 + t ^ 2))) := by fun_prop
  have hb : ContDiff ℝ 1 (fun y' : Eu n => -(‖y' - x‖ ^ 2 / (2 * D.ρ) +
      ‖y' - (x - D.ρ • q)‖ ^ 2 / (2 * D.α))) :=
    (((contDiff_sq_dist x).div_const _).add ((contDiff_sq_dist _).div_const _)).neg
  have hda : HasDerivAt (fun s' : ℝ => C0 - ((s' - t) ^ 2 / (2 * D.ρ) + D.K * (s' + t) +
      η * (s' ^ 2 + t ^ 2))) ((t - s) / D.ρ - D.K - 2 * η * s) s := by
    have h := (hasDerivAt_const s C0).sub (((hasDerivAt_sq_div D.ρ t s hρ.ne').add
      (hasDerivAt_lin D.K t s)).add (hasDerivAt_quad η t s))
    refine h.congr_deriv ?_
    ring
  have hP : D.ρ⁻¹ • (x - y) + D.α⁻¹ • (x - y - D.ρ • q) =
      -(D.ρ⁻¹ • (y - x) + D.α⁻¹ • (y - (x - D.ρ • q))) := by
    have e1 : x - y - D.ρ • q = -(y - (x - D.ρ • q)) := by abel
    have e2 : x - y = -(y - x) := by abel
    rw [e1, e2, smul_neg, smul_neg, neg_add]
  have hdb : HasFDerivAt (fun y' : Eu n => -(‖y' - x‖ ^ 2 / (2 * D.ρ) +
      ‖y' - (x - D.ρ • q)‖ ^ 2 / (2 * D.α)))
      (innerSL ℝ (D.ρ⁻¹ • (x - y) + D.α⁻¹ • (x - y - D.ρ • q))) y := by
    have h1 := hasFDerivAt_scaledSqDist (k := D.ρ) hρ.ne' x y
    have h2 := hasFDerivAt_scaledSqDist (k := D.α) hα.ne' (x - D.ρ • q) y
    refine (h1.add h2).neg.congr_fderiv ?_
    rw [hP, map_neg, map_add, map_smul, map_smul]
  have key := super_test_sep hD.hsup hs ha hb hda hdb (by
    intro s' hs' y'
    have h := hM.hmax t s' x y' ξ q hM.ht hs'.le hM.hq
    unfold Ψ Pen at h
    have n1 : ‖x - y'‖ = ‖y' - x‖ := norm_sub_rev _ _
    have n2 : ‖x - y' - D.ρ • q‖ = ‖y' - (x - D.ρ • q)‖ := by
      rw [← norm_neg]; congr 1; abel
    have n3 : ‖x - y - D.ρ • q‖ = ‖y - (x - D.ρ • q)‖ := by
      rw [← norm_neg]; congr 1; abel
    have n4 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev _ _
    have q1 : (t - s') ^ 2 = (s' - t) ^ 2 := by ring
    have q2 : (t - s) ^ 2 = (s - t) ^ 2 := by ring
    have q3 : D.K * (t + s') = D.K * (s' + t) := by ring
    have q4 : D.K * (t + s) = D.K * (s + t) := by ring
    have q5 : η * (t ^ 2 + s' ^ 2) = η * (s' ^ 2 + t ^ 2) := by ring
    have q6 : η * (t ^ 2 + s ^ 2) = η * (s ^ 2 + t ^ 2) := by ring
    rw [n1, n2, q1, q3, q5] at h
    rw [n4, n3, q2, q4, q6] at h
    beta_reduce
    linarith only [h, hC0])
  simp only [toDual_symm_innerSL'] at key
  linarith only [key]

end RateData

end PDEBase.HamiltonJacobi

end
