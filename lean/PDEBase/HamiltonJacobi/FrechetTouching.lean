/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Fréchet Sub- and Superdifferentials and Touching by `C¹` Functions

This file formalizes Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407,
proof lines 409–458) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:
for a continuous function `f` on an open set `Ω ⊆ ℝⁿ` and `x ∈ Ω`, `p ∈ D⁺f(x)` if and only if
there exists `φ ∈ C¹(Ω, ℝ)` (equivalently, globally `φ ∈ C¹(ℝⁿ, ℝ)`) with `∇φ(x) = p` such that
`f - φ` has a local maximum at `x`, and symmetrically for `p ∈ D⁻f(x)` and local minima.

The forward construction follows Tran's proof directly: after cutting off the centered remainder
`u₀(h) = f(x + h) - f(x) - ⟪p, h⟫` with a smooth bump supported in `Ω`, we form the radial modulus
`σ(r) = sup_{‖y‖ ≤ r} max(u₀(y), 0) / ‖y‖`, its averaged integral `ρ(r) = ∫_r^{2r} σ(s) ds`, and
the globally `C¹` touching function `φ(y) = f(x) + ⟪p, y - x⟫ + ρ(‖y - x‖)`.

## Main declarations

* `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`: Theorem 1.8
  (superdifferential, globally `C¹` form).
* `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`: Theorem 1.8
  (superdifferential, `C¹(Ω)` form).
* `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`: Theorem 1.8
  (subdifferential, globally `C¹` form).
* `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`: Theorem 1.8
  (subdifferential, `C¹(Ω)` form).
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section Helpers

variable {n : ℕ}

private lemma hasFDerivAt_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq
  have hcomp := hsqrt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfun : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) = fun y => ‖y‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnx]

private lemma radial_proj_closedBall {a b : ℝ} (ha : 0 ≤ a)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) b) :
    ∃ y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) a, dist y y' ≤ max (b - a) 0 := by
  rw [mem_closedBall, dist_zero_right] at hy
  by_cases hya : ‖y‖ ≤ a
  · exact ⟨y, mem_closedBall_zero_iff.mpr hya, by simp⟩
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt ha (lt_of_not_ge hya)
    let y' : EuclideanSpace ℝ (Fin n) := (a / ‖y‖) • y
    refine ⟨y', ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg ha hy_pos.le), div_mul_cancel₀ a hy_pos.ne']
    · rw [dist_eq_norm]
      have hsub : y - y' = ((‖y‖ - a) / ‖y‖) • y := by
        dsimp [y']
        rw [sub_div, div_self hy_pos.ne', sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
      exact (by linarith : ‖y‖ - a ≤ b - a).trans (le_max_left _ _)

/-- Given a continuous function `u₀ : ℝⁿ → ℝ` with `u₀ 0 = 0` and `0 ∈ D⁺u₀(0)`, builds a
globally `C¹` function `v₀ : ℝⁿ → ℝ` via Tran's radial integral `ρ(r) = ∫_r^{2r} σ(s) ds` such
that `v₀ 0 = 0`, `HasFDerivAt v₀ 0 0`, and `u₀ y ≤ v₀ y` for all `y ∈ ℝⁿ`. -/
private lemma exists_contDiff_one_majorant_at_zero {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_zero : u₀ 0 = 0)
    (hu₀_sup : AnalysisBase.Convex.IsSupergradient u₀ 0 0) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v₀ ∧ v₀ 0 = 0 ∧
        HasFDerivAt v₀ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 ∧ ∀ y, u₀ y ≤ v₀ y := by
  let ρ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    if y = 0 then 0 else max (u₀ y) 0 / ‖y‖
  have hρ₁_nonneg : ∀ y, 0 ≤ ρ₁ y := by
    intro y
    by_cases hy : y = 0
    · simp [ρ₁, hy]
    · simp only [ρ₁, hy, ↓reduceIte]
      exact div_nonneg (le_max_right _ _) (norm_nonneg y)
  have hρ₁_mul : ∀ y, max (u₀ y) 0 = ‖y‖ * ρ₁ y := by
    intro y
    by_cases hy : y = 0
    · simp [hy, hu₀_zero]
    · simp only [ρ₁, hy, ↓reduceIte]
      exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hy)).symm
  have hρ₁_cont : Continuous ρ₁ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [ContinuousAt, show ρ₁ 0 = 0 by simp [ρ₁], Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hu₀_sup (ε / 2) (half_pos hε)] with h hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ₁_nonneg h)]
      by_cases hh0 : h = 0
      · simp [ρ₁, hh0, hε]
      · simp only [ρ₁, hh0, ↓reduceIte]
        have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        rw [div_lt_iff₀ hpos]
        simp only [zero_add, hu₀_zero, inner_zero_left, add_zero] at hh
        have hmax : max (u₀ h) 0 ≤ (ε / 2) * ‖h‖ := max_le hh (by positivity)
        nlinarith
    · have hopen : {z : EuclideanSpace ℝ (Fin n) | z ≠ 0} ∈ 𝓝 y := isOpen_ne.mem_nhds hy
      have hev : (fun z => max (u₀ z) 0 / ‖z‖) =ᶠ[𝓝 y] ρ₁ := by
        filter_upwards [hopen] with z hz
        simp [ρ₁, hz]
      have hcont_at : ContinuousAt (fun z => max (u₀ z) 0 / ‖z‖) y :=
        (hu₀_cont.continuousAt.max continuousAt_const).div
          continuous_norm.continuousAt (norm_ne_zero_iff.mpr hy)
      exact hcont_at.congr hev
  let σ : ℝ → ℝ := fun r => sSup (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0))
  have hσ_ne : ∀ r : ℝ, (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)).Nonempty :=
    fun r => ⟨ρ₁ 0, 0, mem_closedBall_zero_iff.mpr (by simp), rfl⟩
  have hσ_bdd : ∀ r : ℝ, BddAbove (ρ₁ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r 0)) :=
    fun r => ((isCompact_closedBall _ _).image hρ₁_cont).bddAbove
  have hσ_zero : σ 0 = 0 := by
    simp [σ, ρ₁]
  have hσ_nonneg : ∀ r : ℝ, 0 ≤ σ r := fun r =>
    (hρ₁_nonneg 0).trans (le_csSup (hσ_bdd r) ⟨0, mem_closedBall_zero_iff.mpr (by simp), rfl⟩)
  have hσ_mono : Monotone σ := fun r₁ r₂ hr =>
    csSup_le_csSup (hσ_bdd r₂) (hσ_ne r₁)
      (image_mono (closedBall_subset_closedBall (max_le_max_right 0 hr)))
  have hρ₁_le_σ : ∀ y : EuclideanSpace ℝ (Fin n), ρ₁ y ≤ σ ‖y‖ := fun y =>
    le_csSup (hσ_bdd ‖y‖)
      ⟨y, by rw [max_eq_left (norm_nonneg y)]; exact mem_closedBall_zero_iff.mpr le_rfl, rfl⟩
  have hσ_cont : Continuous σ := by
    rw [Metric.continuous_iff]
    intro r₀ ε hε
    let R : ℝ := max r₀ 0 + 1
    have huc : UniformContinuousOn ρ₁ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).uniformContinuousOn_of_continuous
        hρ₁_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ_pos one_pos, fun r hr => ?_⟩
    have hr_lt_δ : |r - r₀| < δ :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hr) (min_le_left _ _)
    have hr_lt_1 : |r - r₀| < 1 :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hr) (min_le_right _ _)
    have hmax_r_le_R : max r 0 ≤ R := by
      have : r ≤ r₀ + 1 := by linarith [(abs_lt.mp hr_lt_1).2]
      dsimp [R]
      exact max_le (by linarith [le_max_left r₀ 0]) (by linarith [le_max_right r₀ 0])
    have hmax_r₀_le_R : max r₀ 0 ≤ R := by dsimp [R]; linarith
    have hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R → b - a < δ → σ b - σ a ≤ ε / 2 := by
      intro a b ha hab hbR hba
      have h_le : σ b ≤ σ a + ε / 2 := by
        refine csSup_le (hσ_ne b) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [max_eq_left (ha.trans hab)] at hy
        obtain ⟨y', hy', hdist⟩ := radial_proj_closedBall ha hy
        have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
          closedBall_subset_closedBall hbR hy
        have hy'R : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
          closedBall_subset_closedBall (hab.trans hbR) hy'
        have hdist_lt : dist y y' < δ := lt_of_le_of_lt hdist (max_lt hba hδ_pos)
        have hdiff : dist (ρ₁ y) (ρ₁ y') < ε / 2 := hδ y hyR y' hy'R hdist_lt
        have h1 : ρ₁ y - ρ₁ y' ≤ ε / 2 :=
          (le_abs_self _).trans (by simpa [Real.dist_eq] using hdiff.le)
        have h2 : ρ₁ y' ≤ σ a := le_csSup (hσ_bdd a) ⟨y', by rwa [max_eq_left ha], rfl⟩
        linarith
      linarith
    have hmax_diff : |max r 0 - max r₀ 0| ≤ |r - r₀| := abs_max_sub_max_le_abs r r₀ 0
    rw [Real.dist_eq]
    rcases le_total (max r 0) (max r₀ 0) with hle | hle
    · have h0 : σ (max r 0) ≤ σ (max r₀ 0) := hσ_mono hle
      have h1 : σ (max r₀ 0) - σ (max r 0) ≤ ε / 2 :=
        hbound (max r 0) (max r₀ 0) (le_max_right r 0) hle hmax_r₀_le_R
          (by linarith [le_abs_self (max r₀ 0 - max r 0),
            abs_sub_comm (max r 0) (max r₀ 0), hmax_diff, hr_lt_δ])
      have heq_r : σ (max r 0) = σ r := by simp [σ]
      have heq_r₀ : σ (max r₀ 0) = σ r₀ := by simp [σ]
      rw [heq_r, heq_r₀] at h0 h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h0)]
      linarith
    · have h0 : σ (max r₀ 0) ≤ σ (max r 0) := hσ_mono hle
      have h1 : σ (max r 0) - σ (max r₀ 0) ≤ ε / 2 :=
        hbound (max r₀ 0) (max r 0) (le_max_right r₀ 0) hle hmax_r_le_R
          (lt_of_le_of_lt (by rw [← abs_of_nonneg (sub_nonneg.mpr hle)]; exact hmax_diff) hr_lt_δ)
      have heq_r : σ (max r 0) = σ r := by simp [σ]
      have heq_r₀ : σ (max r₀ 0) = σ r₀ := by simp [σ]
      rw [heq_r, heq_r₀] at h0 h1
      rw [abs_of_nonneg (sub_nonneg.mpr h0)]
      linarith
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, σ s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (σ t) t :=
    fun t => (hσ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG_lower : ∀ t : ℝ, 0 ≤ t → t * σ t ≤ G (2 * t) - G t := by
    intro t ht
    have hle := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t (2 * t))
      (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hG_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hG_deriv s).deriv]; exact hσ_mono (interior_subset hs).1)
      t (left_mem_Icc.mpr (by linarith)) (2 * t) (right_mem_Icc.mpr (by linarith)) (by linarith)
    linarith
  have hG_upper : ∀ t : ℝ, 0 ≤ t → 0 ≤ G (2 * t) - G t ∧ G (2 * t) - G t ≤ t * σ (2 * t) := by
    intro t ht
    refine ⟨(mul_nonneg ht (hσ_nonneg t)).trans (hG_lower t ht), ?_⟩
    have hle := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t (2 * t))
      (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hG_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hG_deriv s).deriv]; exact hσ_mono (interior_subset hs).2)
      t (left_mem_Icc.mpr (by linarith)) (2 * t) (right_mem_Icc.mpr (by linarith)) (by linarith)
    linarith
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => G (2 * ‖y‖) - G ‖y‖
  have hv₀_zero : v₀ 0 = 0 := by simp [v₀]
  let L : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun y =>
    if y = 0 then 0
    else (2 * σ (2 * ‖y‖) - σ ‖y‖) • (‖y‖⁻¹ • innerSL ℝ y)
  have hv₀_fderiv : ∀ y : EuclideanSpace ℝ (Fin n), HasFDerivAt v₀ (L y) y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp only [L, ↓reduceIte]
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, hv₀_zero, sub_zero, zero_apply]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hc_aux : Continuous fun z : EuclideanSpace ℝ (Fin n) => σ (2 * ‖z‖) :=
        hσ_cont.comp ((continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_norm)
      have hlim : Tendsto (fun z : EuclideanSpace ℝ (Fin n) => σ (2 * ‖z‖)) (𝓝 0) (𝓝 0) := by
        simpa [hσ_zero] using hc_aux.tendsto 0
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hc)] with z hz
      have hz_abs : |σ (2 * ‖z‖)| < c := by simpa [Real.dist_eq] using hz
      obtain ⟨hnonneg, hup⟩ := hG_upper ‖z‖ (norm_nonneg z)
      rw [Real.norm_of_nonneg hnonneg]
      have hc_le : σ (2 * ‖z‖) ≤ c := (le_abs_self _).trans hz_abs.le
      calc v₀ z ≤ ‖z‖ * σ (2 * ‖z‖) := hup
        _ ≤ ‖z‖ * c := mul_le_mul_of_nonneg_left hc_le (norm_nonneg z)
        _ = c * ‖z‖ := mul_comm _ _
    · have hnorm := hasFDerivAt_norm_of_ne_zero hy
      have h2norm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => 2 * ‖z‖)
          ((2 : ℝ) • (‖y‖⁻¹ • innerSL ℝ y)) y := by
        simpa using hnorm.const_mul (2 : ℝ)
      have hG2 := (hG_deriv (2 * ‖y‖)).comp_hasFDerivAt y h2norm
      have hG1 := (hG_deriv ‖y‖).comp_hasFDerivAt y hnorm
      have hall : HasFDerivAt v₀ _ y := hG2.sub hG1
      refine hall.congr_fderiv ?_
      ext w
      simp [L, hy, smul_eq_mul]
      ring
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro y
    have hc_two_norm : Continuous fun z : EuclideanSpace ℝ (Fin n) => 2 * ‖z‖ :=
      (continuous_const : Continuous fun _ => (2 : ℝ)).mul continuous_norm
    have hc_coef : Continuous fun z : EuclideanSpace ℝ (Fin n) => 2 * σ (2 * ‖z‖) - σ ‖z‖ :=
      ((continuous_const : Continuous fun _ => (2 : ℝ)).mul (hσ_cont.comp hc_two_norm)).sub
        (hσ_cont.comp continuous_norm)
    by_cases hy : y = 0
    · subst hy
      rw [ContinuousAt, show L 0 = 0 by simp [L], tendsto_iff_norm_sub_tendsto_zero]
      have hbound_zero : Tendsto
          (fun z : EuclideanSpace ℝ (Fin n) => |2 * σ (2 * ‖z‖) - σ ‖z‖|) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun z : EuclideanSpace ℝ (Fin n) => 2 * σ (2 * ‖z‖) - σ ‖z‖)
            (𝓝 0) (𝓝 0) := by
          simpa [hσ_zero] using hc_coef.tendsto 0
        simpa using h1.abs
      refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hbound_zero
      rw [sub_zero]
      by_cases hz : z = 0
      · simp [L, hz]
      · simp only [L, hz, ↓reduceIte]
        have hinner_le : ‖innerSL ℝ z‖ ≤ ‖z‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w => by
            simpa using abs_real_inner_le_norm z w
        have hunit : ‖‖z‖⁻¹ • innerSL ℝ z‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
          calc ‖z‖⁻¹ * ‖innerSL ℝ z‖ ≤ ‖z‖⁻¹ * ‖z‖ :=
                mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr (norm_nonneg z))
            _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
        rw [norm_smul, Real.norm_eq_abs]
        calc |2 * σ (2 * ‖z‖) - σ ‖z‖| * ‖‖z‖⁻¹ • innerSL ℝ z‖
            ≤ |2 * σ (2 * ‖z‖) - σ ‖z‖| * 1 :=
              mul_le_mul_of_nonneg_left hunit (abs_nonneg _)
          _ = |2 * σ (2 * ‖z‖) - σ ‖z‖| := mul_one _
    · have hopen : {z : EuclideanSpace ℝ (Fin n) | z ≠ 0} ∈ 𝓝 y := isOpen_ne.mem_nhds hy
      let F : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun z =>
        (2 * σ (2 * ‖z‖) - σ ‖z‖) • (‖z‖⁻¹ • innerSL ℝ z)
      have hev : F =ᶠ[𝓝 y] L := by
        filter_upwards [hopen] with z hz
        simp [F, L, hz]
      have hF_cont : ContinuousAt F y := by
        have hc_inv : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖⁻¹) y :=
          continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy)
        have hc_in : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ z) y :=
          (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.continuousAt
        exact hc_coef.continuousAt.smul (hc_inv.smul hc_in)
      exact hF_cont.congr hev
  have hv₀_C1 : ContDiff ℝ 1 v₀ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hv₀_fderiv y).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ v₀ = L := by
      ext y w
      rw [(hv₀_fderiv y).fderiv]
    rwa [hfd_eq]
  have hv₀_fderiv0 : HasFDerivAt v₀ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    simpa [L] using hv₀_fderiv 0
  refine ⟨v₀, hv₀_C1, hv₀_zero, hv₀_fderiv0, fun y => ?_⟩
  have h1 : u₀ y ≤ max (u₀ y) 0 := le_max_left (u₀ y) 0
  have h2 : max (u₀ y) 0 ≤ ‖y‖ * σ ‖y‖ := by
    rw [hρ₁_mul y]
    exact mul_le_mul_of_nonneg_left (hρ₁_le_σ y) (norm_nonneg y)
  have h3 : ‖y‖ * σ ‖y‖ ≤ G (2 * ‖y‖) - G ‖y‖ := hG_lower ‖y‖ (norm_nonneg y)
  exact h1.trans (h2.trans h3)

private lemma hasFDerivAt_iff_gradient_eq {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    gradient φ x = p ↔ HasFDerivAt φ (innerSL ℝ p) x := by
  constructor
  · intro hgrad
    have h := hφ.hasFDerivAt
    have heq : fderiv ℝ φ x = innerSL ℝ p := by
      ext v
      have h1 : inner ℝ (gradient φ x) v = fderiv ℝ φ x v := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      rw [← h1, hgrad]
      rfl
    rwa [← h.fderiv, heq] at h
  · intro hfd
    have heq : fderiv ℝ φ x = innerSL ℝ p := hfd.fderiv
    apply ext_inner_right ℝ
    intro v
    have h1 : inner ℝ (gradient φ x) v = fderiv ℝ φ x v := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1, heq]
    rfl

private lemma mem_frechetSuperdiff_of_touching {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hφ_diff : DifferentiableAt ℝ φ x) (hgrad : gradient φ x = p)
    (hmax : IsLocalMax (fun y => f y - φ y) x) :
    p ∈ AnalysisBase.Convex.frechetSuperdiff f x := by
  have hfd : HasFDerivAt φ (innerSL ℝ p) x :=
    (hasFDerivAt_iff_gradient_eq hφ_diff).mp hgrad
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  intro ε hε
  have hmax_zero : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), f (x + h) - φ (x + h) ≤ f x - φ x := by
    have hcont : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const_add x).tendsto (0 : EuclideanSpace ℝ (Fin n))
    exact hcont.eventually hmax
  filter_upwards [hfd hε, hmax_zero] with h hh_fd hh_max
  have habs : |φ (x + h) - φ x - inner ℝ p h| ≤ ε * ‖h‖ := by
    simpa [Real.norm_eq_abs, innerSL_apply_apply] using hh_fd
  have hle := (abs_le.mp habs).2
  linarith

private lemma exists_contDiff_touching_of_mem_frechetSuperdiff
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ AnalysisBase.Convex.frechetSuperdiff f x) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hball_sub : closedBall x (δ / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hδ_sub
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun h => χ h * (f (x + h) - f x - inner ℝ p h)
  have hu₀_cont : Continuous u₀ := by
    rw [continuous_iff_continuousAt]
    intro h
    by_cases hh : x + h ∈ Ω
    · have hf_at : ContinuousAt (fun z => f (x + z)) h :=
        (hf.continuousAt (hΩ.mem_nhds hh)).comp (continuousAt_const.add continuousAt_id)
      exact (χ.continuous.continuousAt).mul
        ((hf_at.sub continuousAt_const).sub ((innerSL ℝ p).continuous.continuousAt))
    · have hh_not : h ∉ tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) := by
        intro hmem
        rw [χ.tsupport_eq] at hmem
        have hxh : x + h ∈ closedBall x (δ / 2) := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact mem_closedBall_zero_iff.mp hmem
        exact hh (hball_sub hxh)
      have hev : u₀ =ᶠ[𝓝 h] 0 := by
        filter_upwards [(isClosed_tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ)).isOpen_compl.mem_nhds
          hh_not] with z hz
        simp [u₀, image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hev.symm
  have hu₀_zero : u₀ 0 = 0 := by simp [u₀]
  have hu₀_eq_near : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      u₀ h = f (x + h) - f x - inner ℝ p h := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (by linarith : 0 < δ / 4)]
      with h hh
    have h1 : χ h = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hh)
    simp [u₀, h1]
  have hu₀_sup : AnalysisBase.Convex.IsSupergradient u₀ 0 0 := by
    intro ε hε
    filter_upwards [hp ε hε, hu₀_eq_near] with h hh heq
    simp only [zero_add, hu₀_zero, inner_zero_left, add_zero]
    linarith
  obtain ⟨v₀, hv₀_C1, hv₀_zero, hv₀_fd0, hv₀_maj⟩ :=
    exists_contDiff_one_majorant_at_zero hu₀_cont hu₀_zero hu₀_sup
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f x + inner ℝ p (y - x) + v₀ (y - x)
  have hφ_C1 : ContDiff ℝ 1 φ :=
    (contDiff_const.add ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const))).add
      (hv₀_C1.comp (contDiff_id.sub contDiff_const))
  have hφ_fd : HasFDerivAt φ (innerSL ℝ p) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const x
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => inner ℝ p (y - x))
        (innerSL ℝ p) x := by
      have hc := (innerSL ℝ p).hasFDerivAt.comp x hsub
      exact hc.congr_fderiv (by simp)
    have hv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => v₀ (y - x))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      have h0 : HasFDerivAt v₀ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x - x) := by
        simpa using hv₀_fd0
      have hc := h0.comp (f := fun y : EuclideanSpace ℝ (Fin n) => y - x) x hsub
      exact hc.congr_fderiv (by simp)
    have hall := ((hasFDerivAt_const (f x) x).fun_add hlin).fun_add hv
    exact hall.congr_fderiv (by simp)
  have hφ_grad : gradient φ x = p :=
    (hasFDerivAt_iff_gradient_eq hφ_fd.differentiableAt).mpr hφ_fd
  have hmax : IsLocalMax (fun y => f y - φ y) x := by
    have hcont : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_sub_right x).tendsto x
    filter_upwards [hcont.eventually hu₀_eq_near] with y hy
    have hmaj := hv₀_maj (y - x)
    rw [hy, add_sub_cancel] at hmaj
    have hφx : φ x = f x := by simp [φ, hv₀_zero]
    dsimp only [φ]
    linarith
  exact ⟨φ, hφ_C1, hφ_grad, hmax⟩

end Helpers

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Superdifferential characterization via globally `C¹` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁺f(x)` if and only
if there exists a globally `C¹` function `φ : ℝⁿ → ℝ` with `∇φ(x) = p` such that `f - φ` has a
local maximum at `x`. -/
theorem mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x := by
  constructor
  · exact exists_contDiff_touching_of_mem_frechetSuperdiff hΩ hf hx
  · rintro ⟨φ, hφ_C1, hgrad, hmax⟩
    exact mem_frechetSuperdiff_of_touching (hφ_C1.differentiable one_ne_zero x) hgrad hmax

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Superdifferential characterization via `C¹(Ω)` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁺f(x)` if and only
if there exists `φ ∈ C¹(Ω, ℝ)` with `∇φ(x) = p` such that `f - φ` has a local maximum at `x`. -/
theorem mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x := by
  constructor
  · intro hp
    obtain ⟨φ, hφ_C1, hgrad, hmax⟩ := exists_contDiff_touching_of_mem_frechetSuperdiff hΩ hf hx hp
    exact ⟨φ, hφ_C1.contDiffOn, hgrad, hmax⟩
  · rintro ⟨φ, hφ_C1, hgrad, hmax⟩
    have hdiff : DifferentiableAt ℝ φ x :=
      (hφ_C1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    exact mem_frechetSuperdiff_of_touching hdiff hgrad hmax

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Subdifferential characterization via globally `C¹` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁻f(x)` if and only
if there exists a globally `C¹` function `φ : ℝⁿ → ℝ` with `∇φ(x) = p` such that `f - φ` has a
local minimum at `x`. -/
theorem mem_frechetSubdiff_iff_exists_contDiff_isLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x := by
  have hneg : p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔
      -p ∈ AnalysisBase.Convex.frechetSuperdiff (fun y => -f y) x := by
    rw [AnalysisBase.Convex.mem_frechetSubdiff, AnalysisBase.Convex.mem_frechetSuperdiff,
      AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg]
    simp
  have hf_neg : ContinuousOn (fun y => -f y) Ω := hf.neg
  rw [hneg, mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax hΩ hf_neg hx (-p)]
  constructor
  · rintro ⟨ψ, hψ_C1, hgrad, hmax⟩
    refine ⟨fun y => -ψ y, hψ_C1.neg, ?_, ?_⟩
    · have hfd : HasFDerivAt ψ (innerSL ℝ (-p)) x :=
        (hasFDerivAt_iff_gradient_eq (hψ_C1.differentiable one_ne_zero x)).mp hgrad
      have hfd_neg : HasFDerivAt (fun y => -ψ y) (innerSL ℝ p) x := by
        simpa using hfd.fun_neg
      exact (hasFDerivAt_iff_gradient_eq hfd_neg.differentiableAt).mpr hfd_neg
    · filter_upwards [hmax] with y hy
      linarith
  · rintro ⟨φ, hφ_C1, hgrad, hmin⟩
    refine ⟨fun y => -φ y, hφ_C1.neg, ?_, ?_⟩
    · have hfd : HasFDerivAt φ (innerSL ℝ p) x :=
        (hasFDerivAt_iff_gradient_eq (hφ_C1.differentiable one_ne_zero x)).mp hgrad
      have hfd_neg : HasFDerivAt (fun y => -φ y) (innerSL ℝ (-p)) x := by
        simpa using hfd.fun_neg
      exact (hasFDerivAt_iff_gradient_eq hfd_neg.differentiableAt).mpr hfd_neg
    · filter_upwards [hmin] with y hy
      linarith

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Subdifferential characterization via `C¹(Ω)` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁻f(x)` if and only
if there exists `φ ∈ C¹(Ω, ℝ)` with `∇φ(x) = p` such that `f - φ` has a local minimum at `x`. -/
theorem mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x := by
  constructor
  · intro hp
    obtain ⟨φ, hφ_C1, hgrad, hmin⟩ :=
      (mem_frechetSubdiff_iff_exists_contDiff_isLocalMin hΩ hf hx p).mp hp
    exact ⟨φ, hφ_C1.contDiffOn, hgrad, hmin⟩
  · rintro ⟨φ, hφ_C1, hgrad, hmin⟩
    have hdiff : DifferentiableAt ℝ φ x :=
      (hφ_C1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hfd : HasFDerivAt φ (innerSL ℝ p) x :=
      (hasFDerivAt_iff_gradient_eq hdiff).mp hgrad
    have hfd_neg : HasFDerivAt (fun y => -φ y) (innerSL ℝ (-p)) x := by
      simpa using hfd.fun_neg
    have hgrad_neg : gradient (fun y => -φ y) x = -p :=
      (hasFDerivAt_iff_gradient_eq hfd_neg.differentiableAt).mpr hfd_neg
    have hmax : IsLocalMax (fun y => (-f y) - (-φ y)) x := by
      filter_upwards [hmin] with y hy
      linarith
    have hsup : -p ∈ AnalysisBase.Convex.frechetSuperdiff (fun y => -f y) x :=
      mem_frechetSuperdiff_of_touching hfd_neg.differentiableAt hgrad_neg hmax
    rw [AnalysisBase.Convex.mem_frechetSubdiff]
    have h := (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg
      (fun y => -f y) x (-p)).mp hsup
    simpa using h

end PDEBase.HamiltonJacobi
