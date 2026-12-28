/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The transport equation with constant coefficients

Following L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.1 (printed pp. 18–19), we
establish existence (via the explicit representation formulas) and uniqueness of `C¹` solutions to
the homogeneous and nonhomogeneous constant-coefficient transport initial-value problems on
`E = ℝⁿ`, written `EuclideanSpace ℝ (Fin n)`:

* **Homogeneous problem** (Evans §2.1.1, equations (2)–(3), printed p. 18):
  `u_t + b · Du = 0` on `E × (0, ∞)` with `u = g` on `E × {0}`, solved uniquely in `C¹(E × [0, ∞))`
  by `u(x, t) = g(x - t b)`.
* **Nonhomogeneous problem** (Evans §2.1.2, equations (4)–(5), printed p. 19):
  `u_t + b · Du = f` on `E × (0, ∞)` with `u = g` on `E × {0}`, solved uniquely in `C¹(E × [0, ∞))`
  by `u(x, t) = g(x - t b) + ∫₀ᵗ f(x + (s - t) b, s) ds`.

Evans writes `b · Du(x, t)` for the Euclidean inner product with the gradient; we use the spatial
Fréchet derivative `Du : ℝⁿ →L[ℝ] ℝ` evaluated at `b` (`Du b`), which is the same number. Partial
derivatives are stated non-vacuously with `HasDerivAt` in time and `HasFDerivAt` in space. The
proofs are written for any real normed space, in private theorems with the suffix `_normed`, and
the public theorems specialize them to `ℝⁿ`, as Evans states them (owner's decision R5 of
2 December 2026).

## Main declarations

* `PDEBase.FokkerPlanck.transport_homogeneous_solution`: `u(x, t) = g(x - t b)` is a `C¹` solution
  of the homogeneous initial-value problem.
* `PDEBase.FokkerPlanck.transport_homogeneous_unique`: uniqueness of `C¹` solutions to the
  homogeneous initial-value problem.
* `PDEBase.FokkerPlanck.transport_nonhomogeneous_solution`: Duhamel's formula solves the
  nonhomogeneous initial-value problem in `C¹(E × [0, ∞))`.
* `PDEBase.FokkerPlanck.transport_nonhomogeneous_unique`: uniqueness of `C¹` solutions to the
  nonhomogeneous initial-value problem.
-/

open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

namespace PDEBase.FokkerPlanck

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem halfSpace_eq_prod :
    {p : E × ℝ | 0 ≤ p.2} = (univ : Set E) ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, t⟩
  simp

private theorem uniqueDiffOn_halfSpace : UniqueDiffOn ℝ {p : E × ℝ | 0 ≤ p.2} := by
  rw [halfSpace_eq_prod]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem halfSpace_mem_nhds [TopologicalSpace E] {x : E} {t : ℝ} (ht : 0 < t) :
    {p : E × ℝ | 0 ≤ p.2} ∈ 𝓝 (x, t) := by
  have hopen : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  exact Filter.mem_of_superset (hopen.mem_nhds ht) fun p (hp : 0 < p.2) => hp.le

/-- Along the characteristic line `s ↦ (x + s • b, t + s)`, any `C¹` function `u` on
`E × [0, ∞)` has derivative `ut + Du b` whenever `t + s > 0` and `ut`, `Du` are the temporal and
spatial derivatives of `u` at `(x + s • b, t + s)`. -/
private theorem hasDerivAt_along_characteristic {b : E} {u : E → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    {x : E} {t s ut : ℝ} {Du : E →L[ℝ] ℝ} (hts : 0 < t + s)
    (hut : HasDerivAt (fun r => u (x + s • b) r) ut (t + s))
    (hDu : HasFDerivAt (fun y => u y (t + s)) Du (x + s • b)) :
    HasDerivAt (fun r => u (x + r • b) (t + r)) (ut + Du b) s := by
  let U : E × ℝ → ℝ := fun p => u p.1 p.2
  have hU_contDiffAt : ContDiffAt ℝ 1 U (x + s • b, t + s) :=
    (hu_reg (x + s • b, t + s) hts.le).contDiffAt (halfSpace_mem_nhds hts)
  have hU_diff : DifferentiableAt ℝ U (x + s • b, t + s) :=
    hU_contDiffAt.differentiableAt one_ne_zero
  let L : E × ℝ →L[ℝ] ℝ := fderiv ℝ U (x + s • b, t + s)
  have hL : HasFDerivAt U L (x + s • b, t + s) := hU_diff.hasFDerivAt
  have hinl : HasFDerivAt (fun y : E => (y, t + s)) (ContinuousLinearMap.inl ℝ E ℝ) (x + s • b) :=
    (hasFDerivAt_id (x + s • b)).prodMk (hasFDerivAt_const (t + s) (x + s • b))
  have hL_space := hL.comp (x + s • b) hinl
  have hDu_eq : Du = L.comp (ContinuousLinearMap.inl ℝ E ℝ) := hDu.unique hL_space
  have hinr : HasDerivAt (fun r : ℝ => (x + s • b, r)) ((0 : E), (1 : ℝ)) (t + s) :=
    (hasDerivAt_const (t + s) (x + s • b)).prodMk (hasDerivAt_id (t + s))
  have hL_time := hL.comp_hasDerivAt (t + s) hinr
  have hut_eq : ut = L (0, 1) := hut.unique hL_time
  have hline : HasDerivAt (fun r : ℝ => (x + r • b, t + r)) (b, (1 : ℝ)) s := by
    have h1 : HasDerivAt (fun r : ℝ => x + r • b) b s := by
      simpa using ((hasDerivAt_id s).smul_const b).const_add x
    have h2 : HasDerivAt (fun r : ℝ => t + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    exact h1.prodMk h2
  have hcomp := hL.comp_hasDerivAt s hline
  have hval : L (b, 1) = ut + Du b := by
    have hb1 : ((b, (1 : ℝ)) : E × ℝ) = (b, 0) + (0, 1) := by ext <;> simp
    rw [hb1, map_add, hut_eq, hDu_eq]
    simp [add_comm]
  exact hval ▸ hcomp

/-- Compactness of `[0, t₀]` yields uniform control of a continuous map `G : E → ℝ → F` under
small spatial perturbations along the characteristic segment `s ↦ (x₀ + (s - t₀) • b, s)`. -/
private theorem uniform_perturbation_along_segment {F : Type*} [SeminormedAddCommGroup F]
    {G : E → ℝ → F}
    (hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (b x₀ : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) t₀, ∀ h : E, ‖h‖ < δ →
      ‖G (x₀ + (s - t₀) • b + h) s - G (x₀ + (s - t₀) • b) s‖ ≤ ε := by
  have hchoice : ∀ s₁ : ℝ, ∃ r > 0, s₁ ∈ Icc (0 : ℝ) t₀ → ∀ p : E × ℝ, 0 ≤ p.2 →
      dist p (x₀ + (s₁ - t₀) • b, s₁) < r →
      ‖G p.1 p.2 - G (x₀ + (s₁ - t₀) • b) s₁‖ < ε / 2 := by
    intro s₁
    by_cases hs₁ : s₁ ∈ Icc (0 : ℝ) t₀
    · have hp₁ : (x₀ + (s₁ - t₀) • b, s₁) ∈ {p : E × ℝ | 0 ≤ p.2} := hs₁.1
      have hcont := Metric.continuousWithinAt_iff.mp (hG _ hp₁) (ε / 2) (half_pos hε)
      rcases hcont with ⟨r, hr_pos, hr⟩
      exact ⟨r, hr_pos, fun _ p hp hdist => by simpa [dist_eq_norm] using hr hp hdist⟩
    · exact ⟨1, zero_lt_one, fun h => (hs₁ h).elim⟩
  choose r hr_pos hr using hchoice
  let η : ℝ → ℝ := fun s₁ => (r s₁ / 2) / (‖b‖ + 1)
  have hη_pos : ∀ s₁ : ℝ, 0 < η s₁ := fun s₁ =>
    div_pos (half_pos (hr_pos s₁)) (by positivity)
  obtain ⟨T, hT_sub, hT_eq⟩ := isCompact_Icc.elim_nhds_subcover (fun s₁ => ball s₁ (η s₁))
    fun s₁ _ => ball_mem_nhds s₁ (hη_pos s₁)
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · exfalso
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) t₀ := ⟨le_rfl, ht₀⟩
    simpa using hT_eq h0
  · obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := T.exists_min_image (fun s₁ => r s₁ / 2) hT_ne
    refine ⟨r s_min / 2, half_pos (hr_pos s_min), ?_⟩
    intro s hs h hh
    have hs_cov := hT_eq hs
    simp only [mem_iUnion] at hs_cov
    rcases hs_cov with ⟨s₁, hs₁T, hs_ball⟩
    have hs₁_Icc : s₁ ∈ Icc (0 : ℝ) t₀ := hT_sub s₁ hs₁T
    have hr_le : r s_min / 2 ≤ r s₁ / 2 := hs_min_le s₁ hs₁T
    have hh_lt : ‖h‖ < r s₁ / 2 := lt_of_lt_of_le hh hr_le
    have hs_diff : |s - s₁| < η s₁ := by simpa [Real.dist_eq] using hs_ball
    have hb1 : 0 < ‖b‖ + 1 := by positivity
    have hs_prod : |s - s₁| * (‖b‖ + 1) < r s₁ / 2 := (lt_div_iff₀ hb1).mp hs_diff
    have hdist0 : dist (x₀ + (s - t₀) • b, s) (x₀ + (s₁ - t₀) • b, s₁) < r s₁ / 2 := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_eq_norm]
        have heq : (x₀ + (s - t₀) • b) - (x₀ + (s₁ - t₀) • b) = (s - s₁) • b := by
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          ring
        rw [heq, norm_smul, Real.norm_eq_abs]
        calc |s - s₁| * ‖b‖ ≤ |s - s₁| * (‖b‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < r s₁ / 2 := hs_prod
      · rw [Real.dist_eq]
        calc |s - s₁| = |s - s₁| * 1 := (mul_one _).symm
          _ ≤ |s - s₁| * (‖b‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg b]) (abs_nonneg _)
          _ < r s₁ / 2 := hs_prod
    have hdist1 : dist (x₀ + (s - t₀) • b + h, s) (x₀ + (s₁ - t₀) • b, s₁) < r s₁ := by
      calc dist (x₀ + (s - t₀) • b + h, s) (x₀ + (s₁ - t₀) • b, s₁)
          ≤ dist (x₀ + (s - t₀) • b + h, s) (x₀ + (s - t₀) • b, s) +
              dist (x₀ + (s - t₀) • b, s) (x₀ + (s₁ - t₀) • b, s₁) := dist_triangle _ _ _
        _ < r s₁ / 2 + r s₁ / 2 := by
            refine add_lt_add ?_ hdist0
            rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
            exact max_lt hh_lt (lt_of_le_of_lt (norm_nonneg h) hh_lt)
        _ = r s₁ := add_halves _
    have hb0 := hr s₁ hs₁_Icc (x₀ + (s - t₀) • b, s) hs.1
      (lt_trans hdist0 (half_lt_self (hr_pos s₁)))
    have hb1' := hr s₁ hs₁_Icc (x₀ + (s - t₀) • b + h, s) hs.1 hdist1
    calc ‖G (x₀ + (s - t₀) • b + h) s - G (x₀ + (s - t₀) • b) s‖
        = ‖(G (x₀ + (s - t₀) • b + h) s - G (x₀ + (s₁ - t₀) • b) s₁) -
            (G (x₀ + (s - t₀) • b) s - G (x₀ + (s₁ - t₀) • b) s₁)‖ := by abel_nf
      _ ≤ ‖G (x₀ + (s - t₀) • b + h) s - G (x₀ + (s₁ - t₀) • b) s₁‖ +
            ‖G (x₀ + (s - t₀) • b) s - G (x₀ + (s₁ - t₀) • b) s₁‖ := norm_sub_le _ _
      _ ≤ ε := by linarith

private theorem continuousOn_char_slice {F : Type*} [SeminormedAddCommGroup F] {G : E → ℝ → F}
    (hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (b x : E) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ContinuousOn (fun s => G (x + (s - t) • b) s) (uIcc a c) := by
  have hmap : Continuous (fun s : ℝ => (x + (s - t) • b, s)) := by fun_prop
  refine hG.comp hmap.continuousOn fun s hs => ?_
  change 0 ≤ s
  exact le_trans (le_min ha hc) hs.1

private theorem intervalIntegrable_char_slice {F : Type*} [NormedAddCommGroup F] {G : E → ℝ → F}
    (hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (b x : E) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IntervalIntegrable (fun s => G (x + (s - t) • b) s) volume a c :=
  (continuousOn_char_slice hG b x ha hc).intervalIntegrable

/-- Continuity on `E × [0, ∞)` of the integrated spatial derivative
`(x, t) ↦ ∫₀ᵗ Df(x + (s - t) b, s) ds`. -/
private theorem continuousOn_integral_df {Df : E → ℝ → E →L[ℝ] ℝ}
    (hDf_cont : ContinuousOn (fun p : E × ℝ => Df p.1 p.2) {p : E × ℝ | 0 ≤ p.2}) (b : E) :
    ContinuousOn
      (fun p : E × ℝ => ∫ s in (0 : ℝ)..p.2, Df (p.1 + (s - p.2) • b) s)
      {p : E × ℝ | 0 ≤ p.2} := by
  intro ⟨x₀, t₀⟩ ht₀
  change 0 ≤ t₀ at ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := uniform_perturbation_along_segment hDf_cont b x₀ ht₀
    (ε := (ε / 2) / (t₀ + 1)) (div_pos (half_pos hε) (by linarith))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hDf_cont (x₀, t₀) ht₀) 1 zero_lt_one
  let M : ℝ := ‖Df x₀ t₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (δ₁ / (‖b‖ + 1)) (min (r₂ / (‖b‖ + 1)) ((ε / 2) / M))
  have hδ_pos : 0 < δ := by
    refine lt_min (div_pos hδ₁_pos (by positivity)) (lt_min ?_ (div_pos (half_pos hε) hM_pos))
    exact div_pos hr₂_pos (by positivity)
  refine ⟨δ, hδ_pos, fun ⟨x, t⟩ ht hdist => ?_⟩
  change 0 ≤ t at ht
  have hb1 : 0 < ‖b‖ + 1 := by positivity
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hdist
  rcases hdist with ⟨hdx, hdt⟩
  have hh_norm : ‖(x - x₀) - (t - t₀) • b‖ < δ₁ := by
    calc ‖(x - x₀) - (t - t₀) • b‖
        ≤ ‖x - x₀‖ + ‖(t - t₀) • b‖ := norm_sub_le _ _
      _ = ‖x - x₀‖ + |t - t₀| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < δ + δ * ‖b‖ := add_lt_add_of_lt_of_le hdx
          (mul_le_mul_of_nonneg_right hdt.le (norm_nonneg b))
      _ = δ * (‖b‖ + 1) := by ring
      _ ≤ (δ₁ / (‖b‖ + 1)) * (‖b‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hb1.le
      _ = δ₁ := div_mul_cancel₀ δ₁ hb1.ne'
  have hint_0_t0 : IntervalIntegrable (fun s => Df (x + (s - t) • b) s) volume 0 t₀ :=
    intervalIntegrable_char_slice hDf_cont b x le_rfl ht₀
  have hint_t0_t : IntervalIntegrable (fun s => Df (x + (s - t) • b) s) volume t₀ t :=
    intervalIntegrable_char_slice hDf_cont b x ht₀ ht
  have hint0_0_t0 : IntervalIntegrable (fun s => Df (x₀ + (s - t₀) • b) s) volume 0 t₀ :=
    intervalIntegrable_char_slice hDf_cont b x₀ le_rfl ht₀
  have hsplit : (∫ s in (0 : ℝ)..t, Df (x + (s - t) • b) s) -
      (∫ s in (0 : ℝ)..t₀, Df (x₀ + (s - t₀) • b) s) =
      (∫ s in (0 : ℝ)..t₀, (Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s)) +
        ∫ s in t₀..t, Df (x + (s - t) • b) s := by
    rw [← integral_add_adjacent_intervals hint_0_t0 hint_t0_t, integral_sub hint_0_t0 hint0_0_t0]
    abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ s in (0 : ℝ)..t₀, (Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s)‖ ≤
      ε / 2 := by
    have hbound : ∀ s ∈ Ι (0 : ℝ) t₀,
        ‖Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s‖ ≤ (ε / 2) / (t₀ + 1) := by
      intro s hs
      rw [uIoc_of_le ht₀] at hs
      have hs_Icc : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1.le, hs.2⟩
      have hshift : x + (s - t) • b = x₀ + (s - t₀) • b + ((x - x₀) - (t - t₀) • b) := by
        rw [sub_smul, sub_smul, sub_smul]
        abel
      rw [hshift]
      exact hδ₁ s hs_Icc _ hh_norm
    calc ‖∫ s in (0 : ℝ)..t₀, (Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s)‖
        ≤ ((ε / 2) / (t₀ + 1)) * |t₀ - 0| := norm_integral_le_of_norm_le_const hbound
      _ = ((ε / 2) / (t₀ + 1)) * t₀ := by rw [sub_zero, abs_of_nonneg ht₀]
      _ ≤ ((ε / 2) / (t₀ + 1)) * (t₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (half_pos hε).le (by linarith))
      _ = ε / 2 := div_mul_cancel₀ _ (by linarith)
  have hterm2 : ‖∫ s in t₀..t, Df (x + (s - t) • b) s‖ < ε / 2 := by
    have hbound : ∀ s ∈ Ι t₀ t, ‖Df (x + (s - t) • b) s‖ ≤ M := by
      intro s hs
      have hs_uIcc : s ∈ uIcc t₀ t := uIoc_subset_uIcc hs
      have hs_nonneg : 0 ≤ s := le_trans (le_min ht₀ ht) hs_uIcc.1
      have hst : |s - t| ≤ |t - t₀| := by
        rw [uIcc] at hs_uIcc
        rcases le_total t₀ t with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at hs_uIcc
          rw [abs_of_nonpos (by linarith [hs_uIcc.2]), abs_of_nonneg (by linarith)]
          linarith [hs_uIcc.1]
        · simp only [min_eq_right hle, max_eq_left hle] at hs_uIcc
          rw [abs_of_nonneg (by linarith [hs_uIcc.1]), abs_of_nonpos (by linarith)]
          linarith [hs_uIcc.2]
      have hst0 : |s - t₀| ≤ |t - t₀| := by
        rw [uIcc] at hs_uIcc
        rcases le_total t₀ t with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at hs_uIcc
          rw [abs_of_nonneg (by linarith [hs_uIcc.1]), abs_of_nonneg (by linarith)]
          linarith [hs_uIcc.2]
        · simp only [min_eq_right hle, max_eq_left hle] at hs_uIcc
          rw [abs_of_nonpos (by linarith [hs_uIcc.2]), abs_of_nonpos (by linarith)]
          linarith [hs_uIcc.1]
      have hdist_s : dist (x + (s - t) • b, s) (x₀, t₀) < r₂ := by
        rw [Prod.dist_eq]
        have hδ_r2 : δ * (‖b‖ + 1) ≤ r₂ := by
          calc δ * (‖b‖ + 1)
              ≤ (r₂ / (‖b‖ + 1)) * (‖b‖ + 1) :=
                mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hb1.le
            _ = r₂ := div_mul_cancel₀ r₂ hb1.ne'
        refine max_lt ?_ ?_
        · rw [dist_eq_norm]
          calc ‖x + (s - t) • b - x₀‖
              = ‖(x - x₀) + (s - t) • b‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖(s - t) • b‖ := norm_add_le _ _
            _ = ‖x - x₀‖ + |s - t| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖x - x₀‖ + |t - t₀| * ‖b‖ := by gcongr
            _ < δ + δ * ‖b‖ := add_lt_add_of_lt_of_le hdx
                (mul_le_mul_of_nonneg_right hdt.le (norm_nonneg b))
            _ = δ * (‖b‖ + 1) := by ring
            _ ≤ r₂ := hδ_r2
        · rw [Real.dist_eq]
          calc |s - t₀| ≤ |t - t₀| := hst0
            _ < δ := hdt
            _ = δ * 1 := (mul_one _).symm
            _ ≤ δ * (‖b‖ + 1) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg b]) hδ_pos.le
            _ ≤ r₂ := hδ_r2
      have hnear := hr₂ hs_nonneg hdist_s
      rw [dist_eq_norm] at hnear
      calc ‖Df (x + (s - t) • b) s‖
          ≤ ‖Df x₀ t₀‖ + ‖Df (x + (s - t) • b) s - Df x₀ t₀‖ := by
            simpa [add_comm] using norm_le_insert' (Df (x + (s - t) • b) s) (Df x₀ t₀)
        _ ≤ ‖Df x₀ t₀‖ + 1 := by linarith
    have hdt_M : M * |t - t₀| < ε / 2 := by
      have hdt' : |t - t₀| < (ε / 2) / M :=
        lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
      calc M * |t - t₀| < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hdt' hM_pos
        _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
    exact lt_of_le_of_lt (norm_integral_le_of_norm_le_const hbound) hdt_M
  calc ‖(∫ s in (0 : ℝ)..t₀, (Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s)) +
          ∫ s in t₀..t, Df (x + (s - t) • b) s‖
      ≤ ‖∫ s in (0 : ℝ)..t₀, (Df (x + (s - t) • b) s - Df (x₀ + (s - t₀) • b) s)‖ +
          ‖∫ s in t₀..t, Df (x + (s - t) • b) s‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ = ε := add_halves _

/-- Joint Fréchet derivative within `E × [0, ∞)` of the Duhamel integral
`W(x, t) = ∫₀ᵗ f(x + (s - t) b, s) ds`. -/
private theorem hasFDerivWithinAt_duhamel {f : E → ℝ → ℝ} {Df : E → ℝ → E →L[ℝ] ℝ}
    (hf_cont : ContinuousOn (fun p : E × ℝ => f p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (hf_fderiv : ∀ x : E, ∀ t : ℝ, 0 ≤ t → HasFDerivAt (fun y => f y t) (Df x t) x)
    (hDf_cont : ContinuousOn (fun p : E × ℝ => Df p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (b x₀ : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let L : E →L[ℝ] ℝ := ∫ s in (0 : ℝ)..t₀, Df (x₀ + (s - t₀) • b) s
    HasFDerivWithinAt
      (fun p : E × ℝ => ∫ s in (0 : ℝ)..p.2, f (p.1 + (s - p.2) • b) s)
      (L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (f x₀ t₀ - L b) • ContinuousLinearMap.snd ℝ E ℝ)
      {p : E × ℝ | 0 ≤ p.2} (x₀, t₀) := by
  intro L
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hb1 : 0 < ‖b‖ + 1 := by positivity
  let ε₁ : ℝ := c / 2
  have hε₁ : 0 < ε₁ := half_pos hc
  let ε₂ : ℝ := (c / 2) / ((t₀ + 1) * (‖b‖ + 1))
  have hε₂ : 0 < ε₂ := div_pos (half_pos hc) (mul_pos (by linarith) hb1)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont (x₀, t₀) ht₀) ε₁ hε₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    uniform_perturbation_along_segment hDf_cont b x₀ ht₀ hε₂
  let δ : ℝ := min (r₁ / (‖b‖ + 1)) (δ₂ / (‖b‖ + 1))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hr₁_pos hb1) (div_pos hδ₂_pos hb1)
  filter_upwards [inter_mem_nhdsWithin {p : E × ℝ | 0 ≤ p.2} (ball_mem_nhds (x₀, t₀) hδ_pos)] with
    ⟨x, t⟩ hxt
  rcases hxt with ⟨ht, hball⟩
  change 0 ≤ t at ht
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hball
  rcases hball with ⟨hdx, hdt⟩
  let pnorm : ℝ := ‖(x, t) - (x₀, t₀)‖
  have hdx_le : ‖x - x₀‖ ≤ pnorm := le_max_left _ _
  have hdt_le : |t - t₀| ≤ pnorm := le_max_right _ _
  let h : E := (x - x₀) - (t - t₀) • b
  have hh_le : ‖h‖ ≤ (‖b‖ + 1) * pnorm := by
    calc ‖h‖ ≤ ‖x - x₀‖ + ‖(t - t₀) • b‖ := norm_sub_le _ _
      _ = ‖x - x₀‖ + |t - t₀| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ pnorm + pnorm * ‖b‖ :=
          add_le_add hdx_le (mul_le_mul_of_nonneg_right hdt_le (norm_nonneg b))
      _ = (‖b‖ + 1) * pnorm := by ring
  have hh_lt : ‖h‖ < δ₂ := by
    calc ‖h‖ ≤ ‖x - x₀‖ + ‖(t - t₀) • b‖ := norm_sub_le _ _
      _ = ‖x - x₀‖ + |t - t₀| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < δ + δ * ‖b‖ :=
          add_lt_add_of_lt_of_le hdx (mul_le_mul_of_nonneg_right hdt.le (norm_nonneg b))
      _ = δ * (‖b‖ + 1) := by ring
      _ ≤ (δ₂ / (‖b‖ + 1)) * (‖b‖ + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hb1.le
      _ = δ₂ := div_mul_cancel₀ δ₂ hb1.ne'
  have hint_0_t0 : IntervalIntegrable (fun s => f (x + (s - t) • b) s) volume 0 t₀ :=
    intervalIntegrable_char_slice hf_cont b x le_rfl ht₀
  have hint_t0_t : IntervalIntegrable (fun s => f (x + (s - t) • b) s) volume t₀ t :=
    intervalIntegrable_char_slice hf_cont b x ht₀ ht
  have hint0_0_t0 : IntervalIntegrable (fun s => f (x₀ + (s - t₀) • b) s) volume 0 t₀ :=
    intervalIntegrable_char_slice hf_cont b x₀ le_rfl ht₀
  have hint_Df : IntervalIntegrable (fun s => Df (x₀ + (s - t₀) • b) s) volume 0 t₀ :=
    intervalIntegrable_char_slice hDf_cont b x₀ le_rfl ht₀
  have hint_Dfh : IntervalIntegrable (fun s => Df (x₀ + (s - t₀) • b) s h) volume 0 t₀ := by
    have hcont : ContinuousOn (fun s => (ContinuousLinearMap.apply ℝ ℝ h)
        (Df (x₀ + (s - t₀) • b) s)) (uIcc 0 t₀) :=
      (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn
        (continuousOn_char_slice hDf_cont b x₀ le_rfl ht₀)
    exact hcont.intervalIntegrable
  have hL_apply : L h = ∫ s in (0 : ℝ)..t₀, Df (x₀ + (s - t₀) • b) s h :=
    ContinuousLinearMap.intervalIntegral_apply hint_Df h
  have hlin_eq : (L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (f x₀ t₀ - L b) • ContinuousLinearMap.snd ℝ E ℝ) ((x, t) - (x₀, t₀)) =
      L h + f x₀ t₀ * (t - t₀) := by
    simp [h, map_sub, map_smul]
    ring
  have hconst_int : f x₀ t₀ * (t - t₀) = ∫ _s in t₀..t, f x₀ t₀ := by
    simp [mul_comm]
  have hrem_eq : (∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s) -
      (∫ s in (0 : ℝ)..t₀, f (x₀ + (s - t₀) • b) s) -
      (L.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (f x₀ t₀ - L b) • ContinuousLinearMap.snd ℝ E ℝ) ((x, t) - (x₀, t₀)) =
      (∫ s in (0 : ℝ)..t₀,
        (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)) +
      ∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀) := by
    have hsub1 : (∫ s in (0 : ℝ)..t₀,
        (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)) =
        ((∫ s in (0 : ℝ)..t₀, f (x + (s - t) • b) s) -
          ∫ s in (0 : ℝ)..t₀, f (x₀ + (s - t₀) • b) s) -
        ∫ s in (0 : ℝ)..t₀, Df (x₀ + (s - t₀) • b) s h := by
      rw [← integral_sub hint_0_t0 hint0_0_t0, ← integral_sub (hint_0_t0.sub hint0_0_t0) hint_Dfh]
    have hsub2 : (∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀)) =
        (∫ s in t₀..t, f (x + (s - t) • b) s) - ∫ _s in t₀..t, f x₀ t₀ :=
      integral_sub hint_t0_t intervalIntegrable_const
    rw [hlin_eq, hL_apply, hconst_int, ← integral_add_adjacent_intervals hint_0_t0 hint_t0_t,
      hsub1, hsub2]
    ring
  rw [hrem_eq]
  have hrem1 : ‖∫ s in (0 : ℝ)..t₀,
      (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)‖ ≤
      (c / 2) * pnorm := by
    have hbound : ∀ s ∈ Ι (0 : ℝ) t₀,
        ‖f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h‖ ≤
          ε₂ * ‖h‖ := by
      intro s hs
      rw [uIoc_of_le ht₀] at hs
      have hs_Icc : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1.le, hs.2⟩
      let y₀ : E := x₀ + (s - t₀) • b
      have hshift : x + (s - t) • b = y₀ + h := by
        simp only [y₀, h, sub_smul]
        abel
      rw [hshift]
      let g_s : E → ℝ := fun w => f (y₀ + w) s - Df y₀ s w
      have hg_diff : ∀ w ∈ ball (0 : E) δ₂,
          HasFDerivWithinAt g_s (Df (y₀ + w) s - Df y₀ s) (ball 0 δ₂) w := by
        intro w _
        have hadd : HasFDerivAt (fun w' : E => y₀ + w') (ContinuousLinearMap.id ℝ E) w :=
          (hasFDerivAt_id w).const_add y₀
        have h1 : HasFDerivAt (fun w' => f (y₀ + w') s) (Df (y₀ + w) s) w :=
          (Df (y₀ + w) s).comp_id ▸ (hf_fderiv (y₀ + w) s hs_Icc.1).comp w hadd
        exact (h1.sub (Df y₀ s).hasFDerivAt).hasFDerivWithinAt
      have hg_norm : ∀ w ∈ ball (0 : E) δ₂, ‖Df (y₀ + w) s - Df y₀ s‖ ≤ ε₂ := by
        intro w hw
        rw [mem_ball_zero_iff] at hw
        exact hδ₂ s hs_Icc w hw
      have hmvt := (convex_ball (0 : E) δ₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hg_diff hg_norm (mem_ball_self hδ₂_pos) (mem_ball_zero_iff.mpr hh_lt)
      have hg_val : g_s h - g_s 0 = f (y₀ + h) s - f y₀ s - Df y₀ s h := by
        simp only [g_s, add_zero, map_zero, sub_zero]
        ring
      simpa [hg_val, sub_zero] using hmvt
    calc ‖∫ s in (0 : ℝ)..t₀,
            (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)‖
        ≤ (ε₂ * ‖h‖) * |t₀ - 0| := norm_integral_le_of_norm_le_const hbound
      _ = t₀ * ε₂ * ‖h‖ := by rw [sub_zero, abs_of_nonneg ht₀]; ring
      _ ≤ t₀ * ε₂ * ((‖b‖ + 1) * pnorm) :=
          mul_le_mul_of_nonneg_left hh_le (mul_nonneg ht₀ hε₂.le)
      _ ≤ (t₀ + 1) * ε₂ * ((‖b‖ + 1) * pnorm) := by
          have : 0 ≤ ε₂ * ((‖b‖ + 1) * pnorm) :=
            mul_nonneg hε₂.le (mul_nonneg hb1.le (norm_nonneg _))
          nlinarith
      _ = (c / 2) * pnorm := by
          simp only [ε₂]
          have hden : (t₀ + 1) * (‖b‖ + 1) ≠ 0 := (mul_pos (by linarith) hb1).ne'
          field_simp [hden]
  have hrem2 : ‖∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀)‖ ≤ (c / 2) * pnorm := by
    have hbound : ∀ s ∈ Ι t₀ t, ‖f (x + (s - t) • b) s - f x₀ t₀‖ ≤ ε₁ := by
      intro s hs
      have hs_uIcc : s ∈ uIcc t₀ t := uIoc_subset_uIcc hs
      have hs_nonneg : 0 ≤ s := le_trans (le_min ht₀ ht) hs_uIcc.1
      have hst : |s - t| ≤ |t - t₀| := by
        rw [uIcc] at hs_uIcc
        rcases le_total t₀ t with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at hs_uIcc
          rw [abs_of_nonpos (by linarith [hs_uIcc.2]), abs_of_nonneg (by linarith)]
          linarith [hs_uIcc.1]
        · simp only [min_eq_right hle, max_eq_left hle] at hs_uIcc
          rw [abs_of_nonneg (by linarith [hs_uIcc.1]), abs_of_nonpos (by linarith)]
          linarith [hs_uIcc.2]
      have hst0 : |s - t₀| ≤ |t - t₀| := by
        rw [uIcc] at hs_uIcc
        rcases le_total t₀ t with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at hs_uIcc
          rw [abs_of_nonneg (by linarith [hs_uIcc.1]), abs_of_nonneg (by linarith)]
          linarith [hs_uIcc.2]
        · simp only [min_eq_right hle, max_eq_left hle] at hs_uIcc
          rw [abs_of_nonpos (by linarith [hs_uIcc.2]), abs_of_nonpos (by linarith)]
          linarith [hs_uIcc.1]
      have hdist_s : dist (x + (s - t) • b, s) (x₀, t₀) < r₁ := by
        rw [Prod.dist_eq]
        have hδ_r1 : δ * (‖b‖ + 1) ≤ r₁ := by
          calc δ * (‖b‖ + 1) ≤ (r₁ / (‖b‖ + 1)) * (‖b‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hb1.le
            _ = r₁ := div_mul_cancel₀ r₁ hb1.ne'
        refine max_lt ?_ ?_
        · rw [dist_eq_norm]
          calc ‖x + (s - t) • b - x₀‖
              = ‖(x - x₀) + (s - t) • b‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖(s - t) • b‖ := norm_add_le _ _
            _ = ‖x - x₀‖ + |s - t| * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖x - x₀‖ + |t - t₀| * ‖b‖ := by gcongr
            _ < δ + δ * ‖b‖ :=
                add_lt_add_of_lt_of_le hdx (mul_le_mul_of_nonneg_right hdt.le (norm_nonneg b))
            _ = δ * (‖b‖ + 1) := by ring
            _ ≤ r₁ := hδ_r1
        · rw [Real.dist_eq]
          calc |s - t₀| ≤ |t - t₀| := hst0
            _ < δ := hdt
            _ = δ * 1 := (mul_one _).symm
            _ ≤ δ * (‖b‖ + 1) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg b]) hδ_pos.le
            _ ≤ r₁ := hδ_r1
      exact le_of_lt (by simpa [dist_eq_norm] using hr₁ hs_nonneg hdist_s)
    calc ‖∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀)‖
        ≤ ε₁ * |t - t₀| := norm_integral_le_of_norm_le_const hbound
      _ ≤ (c / 2) * pnorm := mul_le_mul_of_nonneg_left hdt_le hε₁.le
  calc ‖(∫ s in (0 : ℝ)..t₀,
          (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)) +
          ∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀)‖
      ≤ ‖∫ s in (0 : ℝ)..t₀,
          (f (x + (s - t) • b) s - f (x₀ + (s - t₀) • b) s - Df (x₀ + (s - t₀) • b) s h)‖ +
          ‖∫ s in t₀..t, (f (x + (s - t) • b) s - f x₀ t₀)‖ := norm_add_le _ _
    _ ≤ (c / 2) * pnorm + (c / 2) * pnorm := add_le_add hrem1 hrem2
    _ = c * ‖(x, t) - (x₀, t₀)‖ := by ring

end Helpers

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): homogeneous transport solution formula.**
For `g : E → ℝ` of class `C¹` on a real normed space `E` and `b ∈ E`, the function
`u(x, t) = g(x - t b)` is of class `C¹` on `E × [0, ∞)`, satisfies `u(x, 0) = g(x)`, and solves
`u_t + Du(b) = 0` on `E × (0, ∞)`.

Evans states this on `ℝⁿ` with `b · Du` for the Euclidean inner product with the spatial gradient;
on a real normed space `E`, `Du : E →L[ℝ] ℝ` is the spatial Fréchet derivative (`HasFDerivAt`) and
`Du b` is the directional derivative along `b`, which coincides with `b · Du` on `ℝⁿ`. -/
private theorem transport_homogeneous_solution_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E) {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    let u : E → ℝ → ℝ := fun x t => g (x - t • b)
    ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2} ∧
      (∀ x : E, u x 0 = g x) ∧
      ∀ x : E, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : E →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = 0 := by
  dsimp only
  have hshift : ContDiff ℝ 1 (fun p : E × ℝ => p.1 - p.2 • b) :=
    contDiff_fst.sub (contDiff_snd.smul contDiff_const)
  refine ⟨(hg.comp hshift).contDiffOn, fun x => by simp, fun x t _ => ?_⟩
  let Dg : E →L[ℝ] ℝ := fderiv ℝ g (x - t • b)
  have hDg : HasFDerivAt g Dg (x - t • b) :=
    (hg.differentiable one_ne_zero (x - t • b)).hasFDerivAt
  refine ⟨-Dg b, Dg, ?_, ?_, by ring⟩
  · have hline : HasDerivAt (fun s : ℝ => x - s • b) (-b) t := by
      have h1 : HasDerivAt (fun s : ℝ => x - s • b) (0 - (1 : ℝ) • b) t :=
        (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).smul_const b)
      rwa [one_smul, zero_sub] at h1
    have hval : Dg (-b) = -Dg b := map_neg Dg b
    exact hval ▸ hDg.comp_hasDerivAt t hline
  · have hspace : HasFDerivAt (fun y : E => y - t • b) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const (t • b)
    exact Dg.comp_id ▸ hDg.comp x hspace

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): uniqueness for the homogeneous transport
equation.** Any `C¹` function `u` on `E × [0, ∞)` satisfying `u(x, 0) = g(x)` and
`u_t + Du(b) = 0` on `E × (0, ∞)` is given by `u(x, t) = g(x - t b)` for all `x ∈ E` and `t ≥ 0`.

As in `transport_homogeneous_solution`, `E` is any real normed space, partial derivatives are given
by `HasDerivAt` and `HasFDerivAt`, and `C¹` regularity on `E × [0, ∞)` is expressed via
`ContDiffOn ℝ 1` on `{p : E × ℝ | 0 ≤ p.2}`, justifying differentiation along the characteristic
line `s ↦ (x + s b, t + s)` and continuity up to `t = 0`. -/
private theorem transport_homogeneous_unique_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E) {g : E → ℝ} {u : E → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (hu_init : ∀ x : E, u x 0 = g x)
    (hu_pde : ∀ x : E, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : E →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = 0) :
    ∀ x : E, ∀ t : ℝ, 0 ≤ t → u x t = g (x - t • b) := by
  intro x t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hu_init x
  · let z : ℝ → ℝ := fun s => u (x + s • b) (t + s)
    have hz_cont : ContinuousOn z (Icc (-t) 0) := by
      have hline : Continuous (fun s : ℝ => (x + s • b, t + s)) := by fun_prop
      refine hu_reg.continuousOn.comp hline.continuousOn fun s hs => ?_
      change 0 ≤ t + s
      linarith [hs.1]
    have hz_deriv : ∀ s ∈ Ioo (-t) 0, HasDerivAt z 0 s := by
      intro s hs
      have hts : 0 < t + s := by linarith [hs.1]
      obtain ⟨ut, Du, hut, hDu, hpde⟩ := hu_pde (x + s • b) (t + s) hts
      have hchar := hasDerivAt_along_characteristic hu_reg hts hut hDu
      rwa [hpde] at hchar
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (by linarith : -t ≤ 0) hz_cont hz_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hftc
    have hz0 : z 0 = u x t := by simp [z]
    have hzt : z (-t) = g (x - t • b) := by
      simp [z, neg_smul, sub_eq_add_neg, hu_init]
    linarith

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): nonhomogeneous transport solution formula.**
For `g : E → ℝ` of class `C¹` and `f : E → ℝ → ℝ` continuous on `E × [0, ∞)` with spatial Fréchet
derivative `Df` continuous on `E × [0, ∞)`, Duhamel's formula
`u(x, t) = g(x - t b) + ∫₀ᵗ f(x + (s - t) b, s) ds` defines a `C¹` function on `E × [0, ∞)` that
satisfies `u(x, 0) = g(x)` and solves `u_t + Du(b) = f` on `E × (0, ∞)`.

Evans derives formula (5) on `ℝⁿ` without stating separate regularity hypotheses on `f`; joint
continuity of `f` and continuous spatial Fréchet differentiability on `E × [0, ∞)` are the exact
hypotheses needed to differentiate the integral in both `x` and `t` (no time derivative of `f` is
needed since `t` enters the integrand only through `x + (s - t) b`). -/
private theorem transport_nonhomogeneous_solution_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    {f : E → ℝ → ℝ} {Df : E → ℝ → E →L[ℝ] ℝ}
    (hf_cont : ContinuousOn (fun p : E × ℝ => f p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (hf_fderiv : ∀ x : E, ∀ t : ℝ, 0 ≤ t → HasFDerivAt (fun y => f y t) (Df x t) x)
    (hDf_cont : ContinuousOn (fun p : E × ℝ => Df p.1 p.2) {p : E × ℝ | 0 ≤ p.2}) :
    let u : E → ℝ → ℝ := fun x t => g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s
    ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2} ∧
      (∀ x : E, u x 0 = g x) ∧
      ∀ x : E, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : E →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = f x t := by
  dsimp only
  obtain ⟨hg_reg, _, hg_pde⟩ := transport_homogeneous_solution_normed b hg
  let W : E × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..p.2, f (p.1 + (s - p.2) • b) s
  let Lmap : E × ℝ → E →L[ℝ] ℝ := fun p => ∫ s in (0 : ℝ)..p.2, Df (p.1 + (s - p.2) • b) s
  let W' : E × ℝ → E × ℝ →L[ℝ] ℝ := fun p =>
    (Lmap p).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (f p.1 p.2 - Lmap p b) • ContinuousLinearMap.snd ℝ E ℝ
  have hL_cont : ContinuousOn Lmap {p : E × ℝ | 0 ≤ p.2} :=
    continuousOn_integral_df hDf_cont b
  have hW'_cont : ContinuousOn W' {p : E × ℝ | 0 ≤ p.2} := by
    have hcomp : ContinuousOn (fun p => (Lmap p).comp (ContinuousLinearMap.fst ℝ E ℝ))
        {p : E × ℝ | 0 ≤ p.2} :=
      (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)
        |>.continuous.comp_continuousOn hL_cont
    have hLb : ContinuousOn (fun p => Lmap p b) {p : E × ℝ | 0 ≤ p.2} :=
      (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp_continuousOn hL_cont
    exact hcomp.add ((hf_cont.sub hLb).smul continuousOn_const)
  have hW_reg : ContDiffOn ℝ 1 W {p : E × ℝ | 0 ≤ p.2} := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn uniqueDiffOn_halfSpace]
    refine ⟨by simp, W', contDiffOn_zero.mpr hW'_cont, ?_⟩
    rintro ⟨x₀, t₀⟩ ht₀
    exact hasFDerivWithinAt_duhamel hf_cont hf_fderiv hDf_cont b x₀ ht₀
  refine ⟨hg_reg.add hW_reg, fun x => by simp, fun x t ht => ?_⟩
  obtain ⟨ut_g, Du_g, hut_g, hDu_g, hpde_g⟩ := hg_pde x t ht
  have hW_fderiv : HasFDerivAt W (W' (x, t)) (x, t) :=
    (hasFDerivWithinAt_duhamel hf_cont hf_fderiv hDf_cont b x ht.le).hasFDerivAt
      (halfSpace_mem_nhds ht)
  have hinr : HasDerivAt (fun s : ℝ => (x, s)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hW_t : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f (x + (r - s) • b) r)
      (f x t - Lmap (x, t) b) t := by
    have hval : W' (x, t) (0, 1) = f x t - Lmap (x, t) b := by simp [W']
    exact hval ▸ hW_fderiv.comp_hasDerivAt t hinr
  have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hW_x : HasFDerivAt (fun y => ∫ r in (0 : ℝ)..t, f (y + (r - t) • b) r) (Lmap (x, t)) x := by
    have hcomp := hW_fderiv.comp x hinl
    have heq : (W' (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) = Lmap (x, t) := by
      ext v
      simp [W']
    rwa [heq] at hcomp
  refine ⟨ut_g + (f x t - Lmap (x, t) b), Du_g + Lmap (x, t), hut_g.add hW_t, hDu_g.add hW_x, ?_⟩
  simp only [add_apply]
  linarith

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): uniqueness for the nonhomogeneous transport
equation.** For `f : E → ℝ → ℝ` continuous on `E × [0, ∞)`, any `C¹` function `u` on `E × [0, ∞)`
satisfying `u(x, 0) = g(x)` and `u_t + Du(b) = f` on `E × (0, ∞)` is given by Duhamel's formula
`u(x, t) = g(x - t b) + ∫₀ᵗ f(x + (s - t) b, s) ds` for all `x ∈ E` and `t ≥ 0`.

Uniqueness follows by differentiating `s ↦ u(x + s b, t + s)` on `[-t, 0]` and applying the
fundamental theorem of calculus; continuity of `f` on `E × [0, ∞)` guarantees that the
characteristic integral is well-defined and non-vacuous. -/
private theorem transport_nonhomogeneous_unique_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E) {g : E → ℝ} {f : E → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : E × ℝ => f p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    {u : E → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2})
    (hu_init : ∀ x : E, u x 0 = g x)
    (hu_pde : ∀ x : E, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : E →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = f x t) :
    ∀ x : E, ∀ t : ℝ, 0 ≤ t →
      u x t = g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s := by
  intro x t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hu_init x
  · let z : ℝ → ℝ := fun s => u (x + s • b) (t + s)
    let rhs : ℝ → ℝ := fun s => f (x + s • b) (t + s)
    have hz_cont : ContinuousOn z (Icc (-t) 0) := by
      have hline : Continuous (fun s : ℝ => (x + s • b, t + s)) := by fun_prop
      refine hu_reg.continuousOn.comp hline.continuousOn fun s hs => ?_
      change 0 ≤ t + s
      linarith [hs.1]
    have hrhs_cont : ContinuousOn rhs (uIcc (-t) 0) := by
      rw [uIcc_of_le (by linarith : -t ≤ 0)]
      have hline : Continuous (fun s : ℝ => (x + s • b, t + s)) := by fun_prop
      refine hf_cont.comp hline.continuousOn fun s hs => ?_
      change 0 ≤ t + s
      linarith [hs.1]
    have hz_deriv : ∀ s ∈ Ioo (-t) 0, HasDerivAt z (rhs s) s := by
      intro s hs
      have hts : 0 < t + s := by linarith [hs.1]
      obtain ⟨ut, Du, hut, hDu, hpde⟩ := hu_pde (x + s • b) (t + s) hts
      have hchar := hasDerivAt_along_characteristic hu_reg hts hut hDu
      rwa [hpde] at hchar
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (by linarith : -t ≤ 0) hz_cont hz_deriv
      hrhs_cont.intervalIntegrable
    have hz0 : z 0 = u x t := by simp [z]
    have hzt : z (-t) = g (x - t • b) := by
      simp [z, neg_smul, sub_eq_add_neg, hu_init]
    have hchange : (∫ s in (-t)..(0 : ℝ), rhs s) =
        ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s := by
      have heq : rhs = fun s => (fun r => f (x + (r - t) • b) r) (s + t) := by
        ext s
        simp [rhs, add_comm t s]
      rw [heq, integral_comp_add_right]
      simp
    linarith

/-! ### The theorems on `ℝⁿ`, as Evans states them -/

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): homogeneous transport solution formula.** -/
theorem transport_homogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t => g (x - t • b)
    ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
      (∀ x, u x 0 = g x) ∧
      ∀ x, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = 0 :=
  transport_homogeneous_solution_normed b hg

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): uniqueness for the homogeneous transport
equation.** -/
theorem transport_homogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
    (hu_init : ∀ x, u x 0 = g x)
    (hu_pde : ∀ x, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = 0) :
    ∀ x, ∀ t : ℝ, 0 ≤ t → u x t = g (x - t • b) :=
  transport_homogeneous_unique_normed b hu_reg hu_init hu_pde

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): nonhomogeneous transport solution
formula.** -/
theorem transport_nonhomogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Df : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2})
    (hf_fderiv : ∀ x, ∀ t : ℝ, 0 ≤ t → HasFDerivAt (fun y => f y t) (Df x t) x)
    (hDf_cont : ContinuousOn (Function.uncurry Df) {p | 0 ≤ p.2}) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t => g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s
    ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
      (∀ x, u x 0 = g x) ∧
      ∀ x, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = f x t :=
  transport_nonhomogeneous_solution_normed b hg hf_cont hf_fderiv hDf_cont

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): uniqueness for the nonhomogeneous transport
equation.** -/
theorem transport_nonhomogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2})
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
    (hu_init : ∀ x, u x 0 = g x)
    (hu_pde : ∀ x, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = f x t) :
    ∀ x, ∀ t : ℝ, 0 ≤ t →
      u x t = g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s :=
  transport_nonhomogeneous_unique_normed b hf_cont hu_reg hu_init hu_pde

end PDEBase.FokkerPlanck
