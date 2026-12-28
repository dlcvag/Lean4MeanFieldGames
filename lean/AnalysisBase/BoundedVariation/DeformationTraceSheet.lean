/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceGraph
import AnalysisBase.BoundedVariation.BoxBVTestExt

/-! # The sheet of a transversal direction over the graph variable

Temam and Strang, *Functions of bounded deformation* (1980), Lemma 1.1, along a transversal
direction `α = (α₀, α')` of the graph of a `C`-Lipschitz `a`, `C ‖α'‖ < α₀`. With
`β = α₀⁻¹ α'` and `ã` the tilted graph, the line of direction `α` through the point `(a y, y)` of
the graph meets the tilted base at `y' = y - a y • β`, and conversely the graph point over the
tilted base point `y'` lies over `y = y' + ã y' • β` (`sheetBase`). The map `y' ↦ sheetBase y'` is
a homeomorphism of `E d` (`sheetHomeo`) which carries Lebesgue measure to
`α₀⁻¹ (α₀ - Da(y) α') dy` (`map_sheetBase`): this is the reparametrization of the trace by the
graph variable.

* `sheetBase`, `sheetBack`, `sheetHomeo`: the change of variable.
* `graphWeight a α y = α₀ - Da(y) α'`: the weight, positive almost everywhere.
* `integral_aboveGraph_dir`: `∫_{a y < s} DF α = - α₀ ∫ F(sheetPoint y') dy'`.
* `integral_sheetBase_smooth`: `α₀ ∫ G(sheetBase y') dy' = ∫ G(y) w(y) dy` for smooth `G`.
* `map_sheetBase`: the same as an identity of measures.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ}

/-- The weight `w(y) = α₀ - Da(y) α'` of the direction `α` along the graph of `a`. -/
def graphWeight (a : E d → ℝ) (α : ℝ × E d) (y : E d) : ℝ := α.1 - fderiv ℝ a y α.2

theorem measurable_graphWeight (a : E d → ℝ) (α : ℝ × E d) : Measurable (graphWeight a α) :=
  measurable_const.sub (measurable_fderiv_apply_const ℝ a α.2)

theorem transversal_norm_lt (hα : 0 < α.1) (hκ : C * ‖dirSlope α‖₊ < 1) :
    (C : ℝ) * ‖α.2‖ < α.1 := by
  have h1 : (C : ℝ) * ‖dirSlope α‖ < 1 := by exact_mod_cast hκ
  have h2 : ‖dirSlope α‖ = α.1⁻¹ * ‖α.2‖ := by
    rw [dirSlope, norm_smul, norm_inv, Real.norm_of_nonneg hα.le]
  rw [h2] at h1
  have : (C : ℝ) * ‖α.2‖ = α.1 * ((C : ℝ) * (α.1⁻¹ * ‖α.2‖)) := by
    field_simp
  rw [this]
  calc α.1 * ((C : ℝ) * (α.1⁻¹ * ‖α.2‖)) < α.1 * 1 := mul_lt_mul_of_pos_left h1 hα
    _ = α.1 := mul_one _

theorem abs_fderiv_apply_le (ha : LipschitzWith C a) (y v : E d) :
    |fderiv ℝ a y v| ≤ C * ‖v‖ := by
  have h1 : ‖fderiv ℝ a y‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ ha
  calc |fderiv ℝ a y v| = ‖fderiv ℝ a y v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ a y‖ * ‖v‖ := (fderiv ℝ a y).le_opNorm v
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The weight is bounded below by the transversality margin `α₀ - C ‖α'‖ > 0`. -/
theorem graphWeight_ge (ha : LipschitzWith C a) (y : E d) :
    α.1 - C * ‖α.2‖ ≤ graphWeight a α y := by
  have := abs_fderiv_apply_le ha y α.2
  unfold graphWeight
  linarith [(abs_le.1 this).2]

theorem graphWeight_le (ha : LipschitzWith C a) (y : E d) :
    graphWeight a α y ≤ α.1 + C * ‖α.2‖ := by
  have := abs_fderiv_apply_le ha y α.2
  unfold graphWeight
  linarith [(abs_le.1 this).1]

theorem abs_graphWeight_le (hα : 0 < α.1) (ha : LipschitzWith C a) (y : E d) :
    |graphWeight a α y| ≤ α.1 + C * ‖α.2‖ := by
  have h1 := abs_fderiv_apply_le ha y α.2
  unfold graphWeight
  calc |α.1 - fderiv ℝ a y α.2| ≤ |α.1| + |fderiv ℝ a y α.2| := abs_sub _ _
    _ ≤ α.1 + C * ‖α.2‖ := by rw [abs_of_pos hα]; linarith

theorem integrable_mul_graphWeight (hα : 0 < α.1) (ha : LipschitzWith C a) {f : E d → ℝ}
    (hf : Integrable f) : Integrable fun y => f y * graphWeight a α y :=
  hf.mul_bdd (measurable_graphWeight a α).aestronglyMeasurable (c := α.1 + C * ‖α.2‖)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_graphWeight_le hα ha y)

variable (hC : LipschitzWith C a) (hκ : C * ‖dirSlope α‖₊ < 1)

include hC hκ in
theorem tiltGraph_continuous : Continuous (tiltGraph hC (dirSlope α) hκ) :=
  (tiltGraph_lipschitz hC (dirSlope α) hκ).choose_spec.continuous

/-- The base point `y' + ã y' β` over which the graph point of the tilted base point `y'` lies. -/
def sheetBase (hC : LipschitzWith C a) (hκ : C * ‖dirSlope α‖₊ < 1) (y' : E d) : E d :=
  y' + tiltGraph hC (dirSlope α) hκ y' • dirSlope α

/-- The tilted base point `y - a y • β` of the line of direction `α` through `(a y, y)`. -/
def sheetBack (a : E d → ℝ) (α : ℝ × E d) (y : E d) : E d := y - a y • dirSlope α

theorem a_sheetBase (y' : E d) : a (sheetBase hC hκ y') = tiltGraph hC (dirSlope α) hκ y' :=
  (tiltGraph_fixed hC (dirSlope α) hκ y').symm

theorem sheetBack_sheetBase (y' : E d) : sheetBack a α (sheetBase hC hκ y') = y' := by
  unfold sheetBack
  rw [a_sheetBase hC hκ]
  simp [sheetBase]

theorem tiltGraph_sheetBack (y : E d) :
    tiltGraph hC (dirSlope α) hκ (sheetBack a α y) = a y := by
  have hCβ : (C : ℝ) * ‖dirSlope α‖ < 1 := by exact_mod_cast hκ
  set β := dirSlope α with hβ
  set t := a y with ht
  apply le_antisymm
  · refine le_of_forall_gt fun s hs => ?_
    -- for `s > t`, `a (y' + s β) < s`
    have h1 : a (sheetBack a α y + s • β) < s := by
      have hy : sheetBack a α y + s • β = y + (s - t) • β := by
        unfold sheetBack; rw [← hβ, sub_smul]; abel
      rw [hy]
      have h2 := hC.dist_le_mul (y + (s - t) • β) y
      rw [Real.dist_eq] at h2
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h2
      have h3 := (abs_le.1 h2).2
      have h4 : (C : ℝ) * (|s - t| * ‖β‖) < s - t := by
        rw [abs_of_pos (sub_pos.2 hs)]
        calc (C : ℝ) * ((s - t) * ‖β‖) = (s - t) * ((C : ℝ) * ‖β‖) := by ring
          _ < (s - t) * 1 := mul_lt_mul_of_pos_left hCβ (sub_pos.2 hs)
          _ = s - t := mul_one _
      linarith
    exact (tiltGraph_lt_iff hC β hκ _ s).1 h1
  · by_contra hlt
    rw [not_le] at hlt
    have := (tiltGraph_lt_iff hC β hκ (sheetBack a α y) t).2 hlt
    have hy : sheetBack a α y + t • β = y := by unfold sheetBack; rw [← hβ]; abel
    rw [hy] at this
    exact lt_irrefl _ this

theorem sheetBase_sheetBack (y : E d) : sheetBase hC hκ (sheetBack a α y) = y := by
  unfold sheetBase
  rw [tiltGraph_sheetBack hC hκ]
  simp [sheetBack]

include hC hκ in
theorem continuous_sheetBase : Continuous (sheetBase hC hκ) := by
  unfold sheetBase
  exact continuous_id.add ((tiltGraph_continuous hC hκ).smul continuous_const)

include hC in
theorem continuous_sheetBack : Continuous (sheetBack a α) := by
  unfold sheetBack
  exact continuous_id.sub (hC.continuous.smul continuous_const)

/-- The change of variable from the tilted base to the graph variable, as a homeomorphism. -/
def sheetHomeo : E d ≃ₜ E d where
  toFun := sheetBase hC hκ
  invFun := sheetBack a α
  left_inv := sheetBack_sheetBase hC hκ
  right_inv := sheetBase_sheetBack hC hκ
  continuous_toFun := continuous_sheetBase hC hκ
  continuous_invFun := continuous_sheetBack hC

include hC hκ in
/-- **The integral over the region above the graph along `α`.** For `F` smooth with compact
support, `∫_{a y < s} DF α = - α₀ ∫ F(sheetPoint y') dy'`. -/
theorem integral_aboveGraph_dir (hα : 0 < α.1) {F : ℝ × E d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    ∫ p in aboveGraph a, fderiv ℝ F p α =
      - (α.1 * ∫ y', F (untilt (dirSlope α) (tiltGraph hC (dirSlope α) hκ y', y'))) := by
  set β := dirSlope α with hβ
  set ã := tiltGraph hC β hκ with hã
  have hmp : MeasurePreserving (untilt β) (volume : Measure (ℝ × E d)) volume :=
    measurePreserving_untilt β
  have hemb : MeasurableEmbedding (untilt β) := (tiltHomeo β).symm.measurableEmbedding
  have hpre : (untilt β) ⁻¹' aboveGraph a = aboveGraph ã := by
    ext q
    have := tilt_mem_aboveGraph_iff hC β hκ (untilt β q)
    rw [tilt_untilt] at this
    exact this.symm
  have h1 := hmp.setIntegral_preimage_emb hemb (fun p => fderiv ℝ F p α) (aboveGraph a)
  rw [hpre] at h1
  rw [← h1]
  set Ψ : ℝ × E d → ℝ := fun q => F (untilt β q) with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
  have hΨc : HasCompactSupport Ψ := hFc.comp_homeomorph (tiltHomeo β).symm
  have hα2 : α = α.1 • ((1 : ℝ), β) := by
    refine Prod.ext (by simp) ?_
    simp [hβ, dirSlope, smul_smul, hα.ne']
  have h2 : ∀ q, fderiv ℝ F (untilt β q) α = α.1 * fderiv ℝ Ψ q (1, 0) := fun q => by
    rw [hΨ, fderiv_comp_untilt β hF q]
    calc fderiv ℝ F (untilt β q) α = fderiv ℝ F (untilt β q) (α.1 • ((1 : ℝ), β)) := by
          rw [← hα2]
      _ = _ := by rw [map_smul, smul_eq_mul]
  simp_rw [h2]
  rw [integral_const_mul, integral_aboveGraph_vertical (tiltGraph_continuous hC hκ)
    (hΨs.of_le (by simp)) hΨc]
  ring

/-! ### Extension of a test function of the graph variable -/

/-- A smooth function `G` of the graph variable with compact support is `F(a y, y)` for a smooth
`F` with compact support. -/
theorem exists_extension (ha : Continuous a) {G : E d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) :
    ∃ F : ℝ × E d → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ y, F (a y, y) = G y := by
  obtain ⟨M, hM⟩ := (hGc.isCompact.image ha).isBounded.subset_closedBall (0 : ℝ)
  let φ : ContDiffBump (0 : ℝ) := ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩
  refine ⟨fun p => φ p.1 * G p.2, φ.contDiff.comp contDiff_fst |>.mul (hG.comp contDiff_snd), ?_,
    fun y => ?_⟩
  · refine HasCompactSupport.intro (K := tsupport φ ×ˢ tsupport G)
      (φ.hasCompactSupport.prod hGc) fun p hp => ?_
    rw [mem_prod, not_and_or] at hp
    rcases hp with h | h
    · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  · by_cases hy : y ∈ tsupport G
    · have h1 : a y ∈ closedBall (0 : ℝ) (|M| + 1) := by
        have := hM (mem_image_of_mem a hy)
        rw [mem_closedBall_zero_iff] at this ⊢
        have := le_abs_self M
        have := (Real.norm_eq_abs (a y)) ▸ ‹‖a y‖ ≤ M›
        linarith [le_abs_self M]
      simp [φ.one_of_mem_closedBall h1]
    · simp [image_eq_zero_of_notMem_tsupport hy]

include hC hκ in
/-- **The change of variable for smooth test functions**: `α₀ ∫ G(sheetBase y') dy' = ∫ G w`. -/
theorem integral_sheetBase_smooth (hα : 0 < α.1) {G : E d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) :
    α.1 * ∫ y', G (sheetBase hC hκ y') = ∫ y, G y * graphWeight a α y := by
  obtain ⟨F, hF, hFc, hFG⟩ := exists_extension hC.continuous hG hGc
  have h1 := integral_aboveGraph_dir hC hκ hα hF hFc
  have h2 := integral_aboveGraph_fderiv hC (hF.of_le (by simp)) hFc α
  have h3 : ∫ y', F (untilt (dirSlope α) (tiltGraph hC (dirSlope α) hκ y', y')) =
      ∫ y', G (sheetBase hC hκ y') := by
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only
    have : untilt (dirSlope α) (tiltGraph hC (dirSlope α) hκ y', y') =
        (a (sheetBase hC hκ y'), sheetBase hC hκ y') := by
      rw [a_sheetBase hC hκ]
      rfl
    rw [this, hFG]
  rw [h3] at h1
  have h4 : ∫ y, F (a y, y) * (fderiv ℝ a y α.2 - α.1) = - ∫ y, G y * graphWeight a α y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hFG, graphWeight]
    ring
  rw [h2, h4] at h1
  linarith

/-! ### Continuous test functions and the identity of measures -/

/-- A function bounded by `ε`, vanishing off a set of finite measure, has integral at most
`ε` times the measure of the set. -/
theorem abs_integral_le_of_support {f : E d → ℝ} {A : Set (E d)} (hA : volume A < ⊤)
    (hf : ∀ y, y ∉ A → f y = 0) {ε : ℝ} (hε : ∀ y, |f y| ≤ ε) :
    |∫ y, f y| ≤ ε * volume.real A := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have := norm_setIntegral_le_of_norm_le_const hA (fun y _ => (Real.norm_eq_abs _).symm ▸ hε y)
  simpa using this

include hC hκ in
/-- The preimage of a bounded set under `sheetBase` is bounded. -/
theorem isBounded_preimage_sheetBase {A : Set (E d)} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (sheetBase hC hκ ⁻¹' A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E d)
  have hK : IsCompact (sheetBack a α '' closedBall (0 : E d) R) :=
    (isCompact_closedBall 0 R).image (continuous_sheetBack hC)
  refine hK.isBounded.subset fun y' hy' =>
    ⟨sheetBase hC hκ y', hR hy', sheetBack_sheetBase hC hκ y'⟩

include hC hκ in
/-- **The change of variable for continuous test functions.** -/
theorem integral_sheetBase_continuous (hα : 0 < α.1) {H : E d → ℝ} (hH : Continuous H)
    (hHc : HasCompactSupport H) :
    α.1 * ∫ y', H (sheetBase hC hκ y') = ∫ y, H y * graphWeight a α y := by
  have hmargin := transversal_norm_lt hα hκ
  obtain ⟨R, hR⟩ := hHc.isCompact.isBounded.subset_closedBall (0 : E d)
  set U : Set (E d) := ball 0 (R + 1) with hU
  have hHU : tsupport H ⊆ U := fun x hx => by
    have := hR hx
    rw [mem_closedBall_zero_iff] at this
    rw [hU, mem_ball_zero_iff]
    linarith
  have hUo : IsOpen U := isOpen_ball
  set A : Set (E d) := sheetBase hC hκ ⁻¹' U with hA
  have hAm : volume A < ⊤ :=
    (isBounded_preimage_sheetBase hC hκ (isBounded_ball)).measure_lt_top
  have hUm : volume U < ⊤ := measure_ball_lt_top
  set K : ℝ := α.1 * volume.real A + (α.1 + C * ‖α.2‖) * volume.real U with hK
  have hwb : ∀ y, |graphWeight a α y| ≤ α.1 + C * ‖α.2‖ := abs_graphWeight_le hα hC
  have hSH : HasCompactSupport fun y' => H (sheetBase hC hκ y') :=
    hHc.comp_homeomorph (sheetHomeo hC hκ)
  have hHint : Integrable fun y' => H (sheetBase hC hκ y') :=
    (hH.comp (continuous_sheetBase hC hκ)).integrable_of_hasCompactSupport hSH
  have hHw : Integrable fun y => H y * graphWeight a α y :=
    integrable_mul_graphWeight hα hC (hH.integrable_of_hasCompactSupport hHc)
  have hbound : ∀ ε : ℝ, 0 < ε →
      |α.1 * (∫ y', H (sheetBase hC hκ y')) - ∫ y, H y * graphWeight a α y| ≤ ε * K := by
    intro ε hε
    obtain ⟨ψ, hψ, hψc, hψU, hψH⟩ := boxBV_exists_smooth_approx hUo hH hHc hHU hε
    have hsm := integral_sheetBase_smooth hC hκ hα hψ hψc
    have hψS : HasCompactSupport fun y' => ψ (sheetBase hC hκ y') :=
      hψc.comp_homeomorph (sheetHomeo hC hκ)
    have hψint : Integrable fun y' => ψ (sheetBase hC hκ y') :=
      (hψ.continuous.comp (continuous_sheetBase hC hκ)).integrable_of_hasCompactSupport hψS
    have hψw : Integrable fun y => ψ y * graphWeight a α y :=
      integrable_mul_graphWeight hα hC (hψ.continuous.integrable_of_hasCompactSupport hψc)
    have hD1 : |∫ y', (H (sheetBase hC hκ y') - ψ (sheetBase hC hκ y'))| ≤ ε * volume.real A := by
      refine abs_integral_le_of_support hAm (fun y' hy' => ?_) (fun y' => ?_)
      · have hn : sheetBase hC hκ y' ∉ U := hy'
        rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hHU h)),
          image_eq_zero_of_notMem_tsupport (fun h => hn (hψU h)), sub_zero]
      · rw [abs_sub_comm]; exact hψH _
    have hD2 : |∫ y, (H y - ψ y) * graphWeight a α y| ≤
        ε * (α.1 + C * ‖α.2‖) * volume.real U := by
      refine abs_integral_le_of_support hUm (fun y hy => ?_) (fun y => ?_)
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hHU h)),
          image_eq_zero_of_notMem_tsupport (fun h => hy (hψU h)), sub_zero, zero_mul]
      · rw [abs_mul]
        refine mul_le_mul ?_ (hwb y) (abs_nonneg _) hε.le
        rw [abs_sub_comm]; exact hψH y
    have e1 : ∫ y', (H (sheetBase hC hκ y') - ψ (sheetBase hC hκ y')) =
        (∫ y', H (sheetBase hC hκ y')) - ∫ y', ψ (sheetBase hC hκ y') :=
      integral_sub hHint hψint
    have e2 : ∫ y, (H y - ψ y) * graphWeight a α y =
        (∫ y, H y * graphWeight a α y) - ∫ y, ψ y * graphWeight a α y := by
      simp_rw [sub_mul]
      exact integral_sub hHw hψw
    rw [e1] at hD1
    rw [e2] at hD2
    have : α.1 * (∫ y', H (sheetBase hC hκ y')) - ∫ y, H y * graphWeight a α y =
        α.1 * ((∫ y', H (sheetBase hC hκ y')) - ∫ y', ψ (sheetBase hC hκ y')) -
          ((∫ y, H y * graphWeight a α y) - ∫ y, ψ y * graphWeight a α y) := by
      rw [mul_sub]; linarith [hsm]
    rw [this]
    calc _ ≤ |α.1 * ((∫ y', H (sheetBase hC hκ y')) - ∫ y', ψ (sheetBase hC hκ y'))| +
        |(∫ y, H y * graphWeight a α y) - ∫ y, ψ y * graphWeight a α y| := abs_sub _ _
      _ ≤ α.1 * (ε * volume.real A) + ε * (α.1 + C * ‖α.2‖) * volume.real U := by
        rw [abs_mul, abs_of_pos hα]
        exact add_le_add (mul_le_mul_of_nonneg_left hD1 hα.le) hD2
      _ = ε * K := by rw [hK]; ring
  have hzero : α.1 * (∫ y', H (sheetBase hC hκ y')) - ∫ y, H y * graphWeight a α y = 0 := by
    refine abs_nonpos_iff.1 ?_
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hK0 : 0 ≤ K := by
      rw [hK]
      have : 0 ≤ α.1 + C * ‖α.2‖ := by positivity
      positivity
    obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * K ≤ η := by
      refine ⟨η / (K + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact (hbound ε hε).trans (by linarith)
  exact sub_eq_zero.1 hzero

/-- The density of the image of Lebesgue measure under `sheetBase`. -/
def sheetDensity (a : E d → ℝ) (α : ℝ × E d) (y : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (graphWeight a α y / α.1)

theorem measurable_sheetDensity (a : E d → ℝ) (α : ℝ × E d) :
    Measurable (sheetDensity a α) :=
  ENNReal.measurable_ofReal.comp ((measurable_graphWeight a α).div_const _)

include hC hκ in
/-- **The image of Lebesgue measure under `sheetBase`**: `α₀⁻¹ (α₀ - Da(y) α') dy`. -/
theorem map_sheetBase (hα : 0 < α.1) :
    (volume : Measure (E d)).map (sheetBase hC hκ) = volume.withDensity (sheetDensity a α) := by
  have hmargin := transversal_norm_lt hα hκ
  have hSeq : sheetBase hC hκ = ⇑(sheetHomeo hC hκ) := rfl
  have hemb : MeasurableEmbedding (sheetBase hC hκ) := by
    rw [hSeq]; exact (sheetHomeo hC hκ).measurableEmbedding
  haveI : IsFiniteMeasureOnCompacts ((volume : Measure (E d)).map (sheetBase hC hκ)) := by
    rw [hSeq]; exact Measure.IsFiniteMeasureOnCompacts.map volume (sheetHomeo hC hκ)
  haveI : IsFiniteMeasureOnCompacts (volume.withDensity (sheetDensity a α)) := by
    refine ⟨fun K hK => ?_⟩
    rw [withDensity_apply _ hK.measurableSet]
    have hle : ∀ y, sheetDensity a α y ≤ ENNReal.ofReal ((α.1 + C * ‖α.2‖) / α.1) := fun y => by
      unfold sheetDensity
      refine ENNReal.ofReal_le_ofReal ?_
      exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) (abs_graphWeight_le hα hC y))
        hα.le
    calc ∫⁻ y in K, sheetDensity a α y ≤ ∫⁻ y in K, ENNReal.ofReal ((α.1 + C * ‖α.2‖) / α.1) :=
          setLIntegral_mono measurable_const fun y _ => hle y
      _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun H => ?_
  have h1 : ∫ x, H x ∂(volume : Measure (E d)).map (sheetBase hC hκ) =
      ∫ y', H (sheetBase hC hκ y') := hemb.integral_map _
  have h2 : ∫ x, H x ∂(volume.withDensity (sheetDensity a α)) =
      ∫ y, graphWeight a α y / α.1 * H y := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_sheetDensity a α)
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : 0 ≤ graphWeight a α y / α.1 :=
      div_nonneg (by linarith [graphWeight_ge hC (α := α) y]) hα.le
    simp [sheetDensity, ENNReal.toReal_ofReal this]
  rw [h1, h2]
  have h3 : α.1 * ∫ y', H (sheetBase hC hκ y') = ∫ y, H y * graphWeight a α y :=
    integral_sheetBase_continuous hC hκ hα H.continuous H.hasCompactSupport
  have : ∫ y, graphWeight a α y / α.1 * H y = α.1⁻¹ * ∫ y, H y * graphWeight a α y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    field_simp
  rw [this, ← h3]
  field_simp

include hC hκ in
/-- **Change of variables to the graph variable**, for every function `G`:
`α₀ ∫ G(sheetBase y') dy' = ∫ G(y) w(y) dy`. -/
theorem integral_sheetBase (hα : 0 < α.1) (G : E d → ℝ) :
    α.1 * ∫ y', G (sheetBase hC hκ y') = ∫ y, G y * graphWeight a α y := by
  have hSeq : sheetBase hC hκ = ⇑(sheetHomeo hC hκ) := rfl
  have hemb : MeasurableEmbedding (sheetBase hC hκ) := by
    rw [hSeq]; exact (sheetHomeo hC hκ).measurableEmbedding
  have h1 : ∫ y', G (sheetBase hC hκ y') = ∫ x, G x ∂(volume : Measure (E d)).map (sheetBase hC hκ)
      :=
    (hemb.integral_map _).symm
  rw [h1, map_sheetBase hC hκ hα, integral_withDensity_eq_integral_toReal_smul
    (measurable_sheetDensity a α) (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have : 0 ≤ graphWeight a α y / α.1 :=
    div_nonneg (by linarith [graphWeight_ge hC (α := α) y, transversal_norm_lt hα hκ]) hα.le
  simp only [sheetDensity, ENNReal.toReal_ofReal this, smul_eq_mul]
  field_simp

include hC hκ in
/-- Integrability transfers along `sheetBase`: `G ∘ sheetBase` is integrable iff `G w` is. -/
theorem integrable_comp_sheetBase_iff (hα : 0 < α.1) (G : E d → ℝ) :
    Integrable (fun y' => G (sheetBase hC hκ y')) ↔
      Integrable fun y => G y * graphWeight a α y := by
  have hSeq : sheetBase hC hκ = ⇑(sheetHomeo hC hκ) := rfl
  have hemb : MeasurableEmbedding (sheetBase hC hκ) := by
    rw [hSeq]; exact (sheetHomeo hC hκ).measurableEmbedding
  have h1 : Integrable (fun y' => G (sheetBase hC hκ y')) ↔
      Integrable G ((volume : Measure (E d)).map (sheetBase hC hκ)) :=
    (hemb.integrable_map_iff).symm
  rw [h1, map_sheetBase hC hκ hα, integrable_withDensity_iff_integrable_smul'
    (measurable_sheetDensity a α) (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  have hfun : (fun x => (sheetDensity a α x).toReal • G x) =
      fun y => α.1⁻¹ * (G y * graphWeight a α y) := by
    funext y
    have : 0 ≤ graphWeight a α y / α.1 :=
      div_nonneg (by linarith [graphWeight_ge hC (α := α) y, transversal_norm_lt hα hκ]) hα.le
    simp only [sheetDensity, ENNReal.toReal_ofReal this, smul_eq_mul]
    field_simp
  rw [hfun]
  exact integrable_const_mul_iff (IsUnit.mk0 _ (inv_ne_zero hα.ne')) _

/-! ### The trace in the graph variable -/

/-- The trace `g` (a function of the tilted base `y'`) as a function of the graph variable `y`:
`ĝ(y) = g(y - a y • β)`. -/
def graphTrace (a : E d → ℝ) (α : ℝ × E d) (g : E d → ℝ) (y : E d) : ℝ := g (sheetBack a α y)

variable {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}

theorem TraceDataDir.sheetPoint_eq (h : TraceDataDir C α a f μ) (y' : E d) :
    h.sheetPoint y' = (a (sheetBase h.lipschitz h.transversal y'),
      sheetBase h.lipschitz h.transversal y') := by
  rw [a_sheetBase h.lipschitz h.transversal]
  rfl

theorem graphTrace_sheetBase (h : TraceDataDir C α a f μ) (g : E d → ℝ) (y' : E d) :
    graphTrace a α g (sheetBase h.lipschitz h.transversal y') = g y' := by
  unfold graphTrace
  rw [sheetBack_sheetBase h.lipschitz h.transversal]

/-- **Green's formula (1.12) in the graph variable.** If `g` is the trace of `f` along `α`, then
for `φ` smooth with compact support in `ℝ × E d`,
`∫ f ∂_αφ + ∫ φ dμ = - ∫ ĝ(y) φ(a y, y) (α₀ - Da(y) α') dy`, where `ĝ(y) = g(y - a y • β)`. -/
theorem TraceDataDir.green_graph (h : TraceDataDir C α a f μ) {g : E d → ℝ} (hg : IsDirTrace h g)
    {φ : ℝ × E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ p, f p * fderiv ℝ φ p α) + jordanIntegral μ φ =
      - ∫ y, graphTrace a α g y * φ (a y, y) * graphWeight a α y := by
  rw [h.green hg hφ hφc]
  congr 1
  have := integral_sheetBase h.lipschitz h.transversal h.pos
    (fun y => graphTrace a α g y * φ (a y, y))
  rw [← this]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  rw [graphTrace_sheetBase h, ← TraceDataDir.sheetPoint_eq h]

/-- The trace in the graph variable, weighted by `α₀ - Da α'`, is integrable. -/
theorem TraceDataDir.integrable_graphTrace (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) :
    Integrable fun y => graphTrace a α g y * graphWeight a α y := by
  rw [← integrable_comp_sheetBase_iff h.lipschitz h.transversal h.pos (graphTrace a α g)]
  simpa [graphTrace_sheetBase h] using hg.1

/-- The `L¹` norm of the trace along `α` is the weighted `L¹` norm of the trace in the graph
variable: `α₀ ∫ |g| dy' = ∫ |ĝ| w dy`. -/
theorem TraceDataDir.integral_abs_graphTrace (h : TraceDataDir C α a f μ) (g : E d → ℝ) :
    α.1 * ∫ y', |g y'| = ∫ y, |graphTrace a α g y| * graphWeight a α y := by
  have := integral_sheetBase h.lipschitz h.transversal h.pos (fun y => |graphTrace a α g y|)
  simp only [graphTrace_sheetBase h] at this
  exact this

end

end AnalysisBase.BoundedVariation
