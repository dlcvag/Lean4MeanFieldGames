/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.DerivativeCriterion

/-!
# Lasry-Lions monotonicity as a positive semidefinite matrix

Fix `x` and write `G (m, p) = H x p m` for a function `G` of `(m, p) ∈ ℝ × E`. The Lasry-Lions
pairing of two points `z₁ = (m₁, p₁)` and `z₂ = (m₂, p₂)` is
`-(G z₁ - G z₂) (m₁ - m₂) + ⟨m₁ D_p G z₁ - m₂ D_p G z₂, p₁ - p₂⟩`, the pairing of `z₁ - z₂` with the
difference of the values of the map `F (m, p) = (-G (m, p), m D_p G (m, p))`.

* `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg`: on an open convex set `S`, with `G`
  of class `C²` on `S`, the pairing is nonnegative on all pairs of points of `S` iff the quadratic
  form `-∂ₘG μ² + m μ ∂ₘD_pG (π) + m D²_{pp}G (π, π)`, that is `⟨M ξ, ξ⟩` for the symmetric matrix
  `M = [[-∂ₘG, (m/2) ∂ₘD_pGᵀ], [(m/2) ∂ₘD_pG, m D²_{pp}G]]`, is nonnegative at every point of `S`.

It follows from `AnalysisBase.Monotone.strongMonotone_iff_pairing_deriv`, the derivative criterion
for monotone maps applied to `F`, whose Jacobian has the symmetric part `M`.
-/

open Set

namespace MFG.Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lasry-Lions pairing versus the Hessian-type matrix.** If `S ⊆ ℝ × E` is open and convex and
`G` is `C²` on `S`, then the Lasry-Lions pairing is nonnegative for all pairs in `S` iff the
quadratic form of the matrix `M_H` is nonnegative at every point of `S`. -/
theorem lasryLions_pairing_nonneg_iff_form_nonneg {S : Set (ℝ × E)} (hSo : IsOpen S)
    (hSc : Convex ℝ S) {G : ℝ × E → ℝ} (hG : ContDiffOn ℝ 2 G S) :
    (∀ z₁ ∈ S, ∀ z₂ ∈ S, 0 ≤ -(G z₁ - G z₂) * (z₁.1 - z₂.1) +
        (z₁.1 * fderiv ℝ G z₁ (0, z₁.2 - z₂.2) - z₂.1 * fderiv ℝ G z₂ (0, z₁.2 - z₂.2))) ↔
      ∀ z ∈ S, ∀ (μ : ℝ) (π : E), 0 ≤ -fderiv ℝ G z (1, 0) * μ ^ 2 +
        z.1 * fderiv ℝ (fderiv ℝ G) z (1, 0) (0, π) * μ +
        z.1 * fderiv ℝ (fderiv ℝ G) z (0, π) (0, π) := by
  have hpair := AnalysisBase.Monotone.strongMonotone_iff_pairing_deriv (c := 0) hSo hSc
    (P := fun z w => -(G z) * w.1 + z.1 * fderiv ℝ G z (0, w.2))
    (Q := fun y w => -fderiv ℝ G y (1, 0) * w.1 ^ 2 +
      y.1 * fderiv ℝ (fderiv ℝ G) y (1, 0) (0, w.2) * w.1 +
      y.1 * fderiv ℝ (fderiv ℝ G) y (0, w.2) (0, w.2)) ?_ ?_
  · simp only [zero_mul, Prod.fst_sub, Prod.snd_sub] at hpair
    constructor
    · intro h z hz μ π
      have := (hpair.1 (fun x hx y hy => by
        have := h x hx y hy
        linarith)) z hz (μ, π)
      simpa using this
    · intro h x hx y hy
      have := hpair.2 (fun z hz ξ => h z hz ξ.1 ξ.2) x hx y hy
      linarith
  · intro x s w
    have h0 : ((0 : ℝ), s • w.2) = s • ((0 : ℝ), w.2) := by simp
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h0, map_smul, smul_eq_mul]
    ring
  · intro x hx w t hy
    set y : ℝ × E := x + t • w with hydef
    have hGy : ContDiffAt ℝ 2 G y := hG.contDiffAt (hSo.mem_nhds hy)
    have hGd : HasFDerivAt G (fderiv ℝ G y) y :=
      (hGy.differentiableAt (by norm_num)).hasFDerivAt
    have hDG : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) y) y :=
      ((hGy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have d1 : HasDerivAt (fun s : ℝ => G (x + s • w)) (fderiv ℝ G y w) t :=
      hGd.comp_hasDerivAt t hline
    have d2 : HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • w))
        (fderiv ℝ (fderiv ℝ G) y w) t := hDG.comp_hasDerivAt t hline
    have d3 : HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • w) (0, w.2))
        (fderiv ℝ (fderiv ℝ G) y w (0, w.2)) t :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w.2)).hasFDerivAt.comp_hasDerivAt t d2
    have d4 : HasDerivAt (fun s : ℝ => (x + s • w).1) w.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hline
    have hw : w = w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2) := by ext <;> simp
    have e1 : fderiv ℝ G y w = w.1 * fderiv ℝ G y (1, 0) + fderiv ℝ G y (0, w.2) := by
      calc fderiv ℝ G y w = fderiv ℝ G y (w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2)) :=
            congrArg _ hw
        _ = _ := by rw [map_add, map_smul, smul_eq_mul]
    have e2 : fderiv ℝ (fderiv ℝ G) y w (0, w.2) =
        w.1 * fderiv ℝ (fderiv ℝ G) y (1, 0) (0, w.2) +
          fderiv ℝ (fderiv ℝ G) y (0, w.2) (0, w.2) := by
      calc fderiv ℝ (fderiv ℝ G) y w (0, w.2)
          = fderiv ℝ (fderiv ℝ G) y (w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2)) (0, w.2) :=
            congrArg (fun v => fderiv ℝ (fderiv ℝ G) y v (0, w.2)) hw
        _ = _ := by
          simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine ((d1.neg.mul_const w.1).add (d4.mul d3)).congr_deriv ?_
    rw [e1, e2]
    simp only [hydef]
    ring

end MFG.Uniqueness
