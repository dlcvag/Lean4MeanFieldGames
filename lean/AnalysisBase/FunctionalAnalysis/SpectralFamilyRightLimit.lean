/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SpectralIntegral

/-! # The right limit `E(μ + 0)` of a spectral family

The strong right limit `SpectralFamily.rightLimit` of a spectral family `E`, as `λ ↘ μ`
(Friedman, *Foundations of Modern Analysis*, §6.7–6.8): it exists, is an orthogonal projection,
sits between `E a` for `a ≤ μ` and `E b` for `μ < b`, and equals `E μ` iff `E` is continuous at
`μ` from the right. -/

open scoped InnerProductSpace Topology

open Filter Set

namespace AnalysisBase.FunctionalAnalysis

section RightLimit

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {m M : ℝ}

/-- For an orthogonal projection `P`, `‖P x‖ ^ 2 = RCLike.re ⟪P x, x⟫_𝕜`. -/
private lemma re_inner_proj_eq_norm_sq {P : H →L[𝕜] H} (hP : IsStarProjection P) (x : H) :
    RCLike.re ⟪P x, x⟫_𝕜 = ‖P x‖ ^ 2 := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) (P x) x
  have h2 : P (P x) = P x := by
    simpa only [mul_apply_eq_comp] using congrArg (fun U => U x) hP.isIdempotentElem.eq
  have heq : ⟪P x, P x⟫_𝕜 = ⟪P x, x⟫_𝕜 := by
    calc ⟪P x, P x⟫_𝕜 = ⟪P (P x), x⟫_𝕜 := hsym.symm
      _ = ⟪P x, x⟫_𝕜 := by rw [h2]
  simpa only [inner_self_eq_norm_sq, RCLike.ofReal_pow, RCLike.ofReal_re] using
    congrArg RCLike.re heq.symm

namespace SpectralFamilySpectrum

/-- Orthogonal projection `P` is a contraction: `‖P x‖ ≤ ‖x‖`. -/
lemma norm_isStarProjection_apply_le {P : H →L[𝕜] H} (hP : IsStarProjection P)
    (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have hle1 : P ≤ 1 := by
    rw [ContinuousLinearMap.le_def]
    exact isPositive_of_isStarProjection (isStarProjection_one_sub hP)
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ‖P x‖ ^ 2 = RCLike.re ⟪P x, x⟫_𝕜 := (re_inner_proj_eq_norm_sq hP x).symm
      _ ≤ RCLike.re ⟪(1 : H →L[𝕜] H) x, x⟫_𝕜 := re_inner_le_of_le hle1 x
      _ = ‖x‖ ^ 2 := by rw [one_apply_eq_self, inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

end SpectralFamilySpectrum

open SpectralFamilySpectrum

/-- For `a ≤ b`, `‖(E b - E a) x‖ ^ 2 = RCLike.re ⟪E b x, x⟫_𝕜 - RCLike.re ⟪E a x, x⟫_𝕜`. -/
private lemma norm_proj_sub_sq (E : SpectralFamily 𝕜 H m M) {a b : ℝ} (hab : a ≤ b) (x : H) :
    ‖(E b - E a) x‖ ^ 2 = RCLike.re ⟪E b x, x⟫_𝕜 - RCLike.re ⟪E a x, x⟫_𝕜 := by
  rw [← re_inner_proj_eq_norm_sq (E.isStarProjection_sub hab) x, sub_apply, inner_sub_left,
    map_sub]

/-- For any spectral family `E`, the strong right limit `lim_{λ ↘ μ} E λ x` exists for every
`μ : ℝ` and `x : H`. -/
private lemma exists_tendsto_right (E : SpectralFamily 𝕜 H m M) (μ : ℝ) (x : H) :
    ∃ y : H, Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 y) := by
  let g : ℝ → ℝ := fun lam => RCLike.re ⟪E lam x, x⟫_𝕜
  have hg_mono : Monotone g := fun a b hab => re_inner_le_of_le (E.mono hab) x
  have hre_nonneg : ∀ lam : ℝ, 0 ≤ g lam := fun lam =>
    (isPositive_of_isStarProjection (E.isStarProjection lam)).re_inner_nonneg_left x
  let S_vals : Set ℝ := g '' Set.Ioi μ
  have hS_ne : S_vals.Nonempty := ⟨g (μ + 1), μ + 1, show μ < μ + 1 by linarith, rfl⟩
  have hS_bdd : BddBelow S_vals := ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact hre_nonneg lam⟩
  have hcauchy : Cauchy (Filter.map (fun lam => E lam x) (𝓝[>] μ)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨lam₀, hlam₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hS_ne (show sInf S_vals < sInf S_vals + ε ^ 2 / 2 by
        have : 0 < ε ^ 2 / 2 := by positivity
        linarith)
    refine ⟨(fun lam => E lam x) '' Set.Ioo μ lam₀,
      Filter.image_mem_map (Ioo_mem_nhdsGT hlam₀), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    have hga : sInf S_vals ≤ g a := csInf_le hS_bdd ⟨a, ha.1, rfl⟩
    have hgb : sInf S_vals ≤ g b := csInf_le hS_bdd ⟨b, hb.1, rfl⟩
    have hga_hi : g a ≤ g lam₀ := hg_mono ha.2.le
    have hgb_hi : g b ≤ g lam₀ := hg_mono hb.2.le
    have hsq : ‖E a x - E b x‖ ^ 2 < ε ^ 2 := by
      rcases le_total a b with hab | hba
      · rw [norm_sub_rev]
        have heq := norm_proj_sub_sq E hab x
        rw [sub_apply] at heq
        rw [heq]
        dsimp only [g] at hga hgb_hi hlt
        nlinarith
      · have heq := norm_proj_sub_sq E hba x
        rw [sub_apply] at heq
        rw [heq]
        dsimp only [g] at hgb hga_hi hlt
        nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  exact cauchy_iff_exists_le_nhds.mp hcauchy

/-- **Strong right limit `E(μ + 0)` of a spectral family** (Friedman, §§6.7–6.8): for each `μ : ℝ`,
the bounded linear operator sending `x : H` to `lim_{λ ↘ μ} E λ x`. -/
noncomputable def SpectralFamily.rightLimit (E : SpectralFamily 𝕜 H m M) (μ : ℝ) : H →L[𝕜] H :=
  let lim := fun x : H => (exists_tendsto_right E μ x).choose
  have hlim : ∀ x : H, Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 (lim x)) :=
    fun x => (exists_tendsto_right E μ x).choose_spec
  LinearMap.mkContinuous
    { toFun := lim
      map_add' := fun x y => by
        have h1 := hlim (x + y)
        have h2 := (hlim x).add (hlim y)
        have heq : (fun lam => E lam (x + y)) = fun lam => E lam x + E lam y := by
          ext lam; simp only [map_add]
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c x => by
        have h1 := hlim (c • x)
        have h2 := (hlim x).const_smul c
        have heq : (fun lam => E lam (c • x)) = fun lam => c • E lam x := by
          ext lam; simp only [map_smul]
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
    1
    fun x => by
      rw [one_mul]
      refine le_of_tendsto (hlim x).norm ?_
      exact Eventually.of_forall fun lam =>
        norm_isStarProjection_apply_le (E.isStarProjection lam) x

/-- Pointwise defining limit for `E.rightLimit`: `E λ x → E(μ + 0) x` as `λ ↘ μ`. -/
theorem SpectralFamily.tendsto_rightLimit (E : SpectralFamily 𝕜 H m M) (μ : ℝ) (x : H) :
    Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 (E.rightLimit μ x)) :=
  (exists_tendsto_right E μ x).choose_spec

/-- The strong right limit `E.rightLimit μ` is an orthogonal projection. -/
theorem SpectralFamily.isStarProjection_rightLimit (E : SpectralFamily 𝕜 H m M) (μ : ℝ) :
    IsStarProjection (E.rightLimit μ) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext x
    rw [mul_apply_eq_comp]
    let R := E.rightLimit μ
    have hR : ∀ z : H, Tendsto (fun lam => E lam z) (𝓝[>] μ) (𝓝 (R z)) :=
      fun z => E.tendsto_rightLimit μ z
    have hsq_tend : Tendsto (fun lam => E lam (E lam x)) (𝓝[>] μ) (𝓝 (R (R x))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := (Metric.tendsto_nhds.mp (hR x)) (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp (hR (R x))) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with lam hl1 hl2
      rw [dist_eq_norm] at hl1 hl2 ⊢
      calc ‖E lam (E lam x) - R (R x)‖
          = ‖E lam (E lam x - R x) + (E lam (R x) - R (R x))‖ := by
              rw [map_sub]; abel_nf
        _ ≤ ‖E lam (E lam x - R x)‖ + ‖E lam (R x) - R (R x)‖ := norm_add_le _ _
        _ ≤ ‖E lam x - R x‖ + ‖E lam (R x) - R (R x)‖ := by
              gcongr
              exact norm_isStarProjection_apply_le (E.isStarProjection lam) _
        _ < ε / 2 + ε / 2 := add_lt_add hl1 hl2
        _ = ε := add_halves ε
    have heq : (fun lam => E lam (E lam x)) = fun lam => E lam x := by
      ext lam
      simpa only [mul_apply_eq_comp] using
        congrArg (fun U => U x) (E.isStarProjection lam).isIdempotentElem.eq
    rw [heq] at hsq_tend
    exact tendsto_nhds_unique hsq_tend (hR x)
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    have h1 : Tendsto (fun lam => ⟪E lam x, y⟫_𝕜) (𝓝[>] μ) (𝓝 ⟪E.rightLimit μ x, y⟫_𝕜) :=
      Tendsto.inner (E.tendsto_rightLimit μ x) tendsto_const_nhds
    have h2 : Tendsto (fun lam => ⟪x, E lam y⟫_𝕜) (𝓝[>] μ) (𝓝 ⟪x, E.rightLimit μ y⟫_𝕜) :=
      Tendsto.inner tendsto_const_nhds (E.tendsto_rightLimit μ y)
    have heq : (fun lam => ⟪E lam x, y⟫_𝕜) = fun lam => ⟪x, E lam y⟫_𝕜 := by
      ext lam
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (E.isStarProjection lam).isSelfAdjoint x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-- If `a ≤ μ`, then `E a ≤ E.rightLimit μ`. -/
theorem SpectralFamily.le_rightLimit (E : SpectralFamily 𝕜 H m M) {a μ : ℝ} (h : a ≤ μ) :
    E a ≤ E.rightLimit μ := by
  rw [le_iff_re_inner_le (E.isStarProjection a).isSelfAdjoint
    (E.isStarProjection_rightLimit μ).isSelfAdjoint]
  intro x
  have htend : Tendsto (fun lam => RCLike.re ⟪E lam x, x⟫_𝕜) (𝓝[>] μ)
      (𝓝 (RCLike.re ⟪E.rightLimit μ x, x⟫_𝕜)) :=
    (RCLike.continuous_re.tendsto _).comp ((E.tendsto_rightLimit μ x).inner tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact re_inner_le_of_le (E.mono (h.trans (le_of_lt hlam))) x

/-- If `μ < b`, then `E.rightLimit μ ≤ E b`. -/
theorem SpectralFamily.rightLimit_le_of_lt (E : SpectralFamily 𝕜 H m M) {μ b : ℝ} (h : μ < b) :
    E.rightLimit μ ≤ E b := by
  rw [le_iff_re_inner_le (E.isStarProjection_rightLimit μ).isSelfAdjoint
    (E.isStarProjection b).isSelfAdjoint]
  intro x
  have htend : Tendsto (fun lam => RCLike.re ⟪E lam x, x⟫_𝕜) (𝓝[>] μ)
      (𝓝 (RCLike.re ⟪E.rightLimit μ x, x⟫_𝕜)) :=
    (RCLike.continuous_re.tendsto _).comp ((E.tendsto_rightLimit μ x).inner tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT h] with lam hlam
  exact re_inner_le_of_le (E.mono hlam.2.le) x

/-- For any `μ : ℝ`, `E.rightLimit μ - E μ` is an orthogonal projection. -/
theorem SpectralFamily.isStarProjection_rightLimit_sub (E : SpectralFamily 𝕜 H m M) (μ : ℝ) :
    IsStarProjection (E.rightLimit μ - E μ) := by
  have hP := E.isStarProjection μ
  have hQ := E.isStarProjection_rightLimit μ
  have hmul := mul_eq_of_isStarProjection_le hP hQ (E.le_rightLimit le_rfl)
  refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
  rw [IsIdempotentElem, sub_mul, mul_sub (E.rightLimit μ), mul_sub (E μ),
    hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq, hmul.1, hmul.2]
  abel

/-- `E.rightLimit μ = E μ` iff `t ↦ E t x` is continuous at `μ` for every `x : H`. -/
theorem SpectralFamily.rightLimit_eq_self_iff_forall_continuousAt
    (E : SpectralFamily 𝕜 H m M) (μ : ℝ) :
    E.rightLimit μ = E μ ↔ ∀ x : H, ContinuousAt (fun lam => E lam x) μ := by
  constructor
  · intro heq x
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, ← nhdsLT_sup_nhdsGT]
    refine Filter.Tendsto.sup (E.tendsto_left μ x) ?_
    simpa only [heq] using E.tendsto_rightLimit μ x
  · intro hcont
    ext x
    have h1 : Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 (E μ x)) :=
      (hcont x).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (E.tendsto_rightLimit μ x) h1

end RightLimit

end AnalysisBase.FunctionalAnalysis
