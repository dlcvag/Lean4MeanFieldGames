/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.BallPotentialEstimate
import AnalysisBase.Sobolev.MorreyC1Riesz

/-!
# Averages on balls and the integral form of Poincaré's inequality

Helper material for `AnalysisBase.Sobolev.MorreyC1`, following Evans–Gariepy, *Measure Theory and
Fine Properties of Functions* (revised ed. 2015), §4.5.

* `lintegral_potential_estimate_ball`: Lemma 4.1 (p. 164) in the form of an inequality between
  lower integrals over the open ball.
* `enorm_sub_setAverage_rpow_le`: the Jensen step `|c - (g)_B|^q ≤ (1/|B|) ∫_B |c - g|^q`.
* `ball_poincare_lintegral`: Theorem 4.9 (p. 164), for the integral of the `q`-th power, in
  dimension `n ≥ 1`.
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Potential estimate on balls**, as an inequality of lower integrals over the open ball
(Evans–Gariepy, Lemma 4.1). -/
theorem lintegral_potential_estimate_ball (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : E n) {r : ℝ}, 0 < r → ∀ {z : E n}, z ∈ closedBall x r →
        ∀ {f : E n → ℝ}, (∀ y ∈ closedBall x r, ContDiffAt ℝ 1 f y) →
          ∫⁻ y in ball x r, ‖f y - f z‖ₑ ^ p ≤
            ENNReal.ofReal (C * r ^ ((n : ℝ) + p - 1)) *
              ∫⁻ y in ball x r, ‖fderiv ℝ f y‖ₑ ^ p * ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun x r _ z _ f _ => ?_⟩
    have h0 : ∀ y : E 0, ‖f y - f z‖ₑ ^ p = 0 := fun y => by
      rw [Subsingleton.elim y z, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hp0]
    simp [h0]
  · obtain ⟨C, hC, hmain⟩ := ball_potential_estimate_c1 n hp
    refine ⟨C, hC, fun x r hr z hz f hf => ?_⟩
    have hcb := hmain x hr hz hf
    have hp0' : 0 ≤ p := hp0.le
    have hcont_f : ContinuousOn f (closedBall x r) :=
      fun y hy => (hf y hy).continuousAt.continuousWithinAt
    have hint_lhs : IntegrableOn (fun y => |f y - f z| ^ p) (closedBall x r) volume :=
      ((hcont_f.sub continuousOn_const).abs.rpow_const
        fun _ _ => Or.inr hp0').integrableOn_compact (isCompact_closedBall x r)
    have hint_rhs : IntegrableOn (fun y => ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ)))
        (closedBall x r) volume :=
      integrableOn_closedBall_riesz_rpow hn hp hr hz hf
    have hlhs_eq : ENNReal.ofReal (∫ y in closedBall x r, |f y - f z| ^ p) =
        ∫⁻ y in closedBall x r, ‖f y - f z‖ₑ ^ p ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun y => ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0']
    have hrhs_eq : ENNReal.ofReal (∫ w in closedBall x r,
        ‖fderiv ℝ f w‖ ^ p * ‖w - z‖ ^ (1 - (n : ℝ))) =
        ∫⁻ w in closedBall x r,
          ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ))) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ =>
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0', ofReal_norm]
    have hconst : 0 ≤ C * r ^ ((n : ℝ) + p - 1) := by positivity
    calc ∫⁻ y in ball x r, ‖f y - f z‖ₑ ^ p
        ≤ ∫⁻ y in closedBall x r, ‖f y - f z‖ₑ ^ p := lintegral_mono_set ball_subset_closedBall
      _ = ENNReal.ofReal (∫ y in closedBall x r, |f y - f z| ^ p) := hlhs_eq.symm
      _ ≤ ENNReal.ofReal (C * r ^ ((n : ℝ) + p - 1) * ∫ w in closedBall x r,
            ‖fderiv ℝ f w‖ ^ p * ‖w - z‖ ^ (1 - (n : ℝ))) := ENNReal.ofReal_le_ofReal hcb
      _ = ENNReal.ofReal (C * r ^ ((n : ℝ) + p - 1)) * ∫⁻ w in closedBall x r,
            ‖fderiv ℝ f w‖ₑ ^ p * ENNReal.ofReal (‖w - z‖ ^ (1 - (n : ℝ))) ∂volume := by
          rw [ENNReal.ofReal_mul hconst, hrhs_eq]
      _ = _ := by rw [Measure.restrict_congr_set (ball_ae_eq_closedBall hn x r)]

/-- The Jensen step in Poincaré's inequality: for `q ≥ 1`,
`|c - (g)_s|^q ≤ μ(s)⁻¹ ∫_s |c - g|^q`. -/
theorem enorm_sub_setAverage_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : μ s ≠ 0) (hs' : μ s ≠ ∞) {g : α → ℝ} (hg : IntegrableOn g s μ) {q : ℝ} (hq : 1 ≤ q)
    (c : ℝ) :
    ‖c - ⨍ z in s, g z ∂μ‖ₑ ^ q ≤ (μ s)⁻¹ * ∫⁻ z in s, ‖c - g z‖ₑ ^ q ∂μ := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set m : ℝ≥0∞ := μ s with hm
  have hmreal : 0 < μ.real s := ENNReal.toReal_pos hs hs'
  have hc : c - ⨍ z in s, g z ∂μ = (μ.real s)⁻¹ • ∫ z in s, (c - g z) ∂μ := by
    rw [setAverage_eq, integral_sub (integrableOn_const hs') hg, setIntegral_const, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hmreal.ne', one_mul]
  have hnorm : ‖c - ⨍ z in s, g z ∂μ‖ₑ ≤ m⁻¹ * ∫⁻ z in s, ‖c - g z‖ₑ ∂μ := by
    rw [hc, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hmreal.le),
      ENNReal.ofReal_inv_of_pos hmreal, Measure.real, ENNReal.ofReal_toReal hs']
    exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
  have hgm : AEStronglyMeasurable g (μ.restrict s) := hg.aestronglyMeasurable
  have hmeas : AEMeasurable (fun z => ‖c - g z‖ₑ) (μ.restrict s) :=
    (AEStronglyMeasurable.sub aestronglyMeasurable_const hgm).enorm
  have hjensen := lintegral_rpow_le_measure_mul (μ.restrict s) hq hmeas
  rw [Measure.restrict_apply_univ] at hjensen
  have hmq : m ^ (q - 1) = m ^ q * m⁻¹ := by
    rw [ENNReal.rpow_sub _ _ hs hs', ENNReal.rpow_one, div_eq_mul_inv]
  have hmq0 : m ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hs) hs').ne'
  have hmqt : m ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le hs'
  calc ‖c - ⨍ z in s, g z ∂μ‖ₑ ^ q
      ≤ (m⁻¹ * ∫⁻ z in s, ‖c - g z‖ₑ ∂μ) ^ q := ENNReal.rpow_le_rpow hnorm hq0.le
    _ = (m ^ q)⁻¹ * (∫⁻ z in s, ‖c - g z‖ₑ ∂μ) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.inv_rpow]
    _ ≤ (m ^ q)⁻¹ * (m ^ (q - 1) * ∫⁻ z in s, ‖c - g z‖ₑ ^ q ∂μ) :=
        mul_le_mul' le_rfl hjensen
    _ = m⁻¹ * ∫⁻ z in s, ‖c - g z‖ₑ ^ q ∂μ := by
        rw [hmq, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hmq0 hmqt, one_mul]

/-- **Poincaré's inequality on balls** (Evans–Gariepy, Theorem 4.9), in dimension `n ≥ 1`, for the
integral of the `q`-th power, `q ≥ 1`, with the lower integral over the open ball. -/
theorem ball_poincare_lintegral {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 1 ≤ q) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (x : E n) {r : ℝ}, 0 < r → ∀ {u : E n → ℝ},
        (∀ y ∈ closedBall x r, ContDiffAt ℝ 1 u y) →
        ∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z‖ₑ ^ q ≤
          ENNReal.ofReal (D * r ^ q) * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ^ q := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  obtain ⟨C, hC, hpot⟩ := lintegral_potential_estimate_ball n hq
  set α : ℝ := volume.real (ball (0 : E n) 1) with hα_def
  have hα : 0 < α :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨2 * n * C, by positivity, fun x r hr u hu => ?_⟩
  set B : Set (E n) := ball x r with hB
  have hMval : volume B = ENNReal.ofReal (r ^ n * α) := by
    rw [hB, Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hα_def, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hMpos : volume B ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hMfin : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hcont : ContinuousOn u (closedBall x r) :=
    fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hu_int : IntegrableOn u B :=
    (hcont.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hu_ae : AEStronglyMeasurable u (volume.restrict B) :=
    (hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  set K1 : ℝ≥0∞ := ENNReal.ofReal (C * r ^ ((n : ℝ) + q - 1)) with hK1
  set K2 : ℝ≥0∞ := ENNReal.ofReal (n * α * (2 * r)) with hK2
  set G : E n → ℝ≥0∞ := fun y => ‖fderiv ℝ u y‖ₑ ^ q with hG
  have hG_meas : Measurable G := (measurable_fderiv ℝ u).enorm.pow_const q
  have hker_meas : Measurable (fun w : E n × E n =>
      ENNReal.ofReal (‖w.1 - w.2‖ ^ (1 - (n : ℝ)))) :=
    ((measurable_fst.sub measurable_snd).norm.pow_const _).ennreal_ofReal
  have hker_z : ∀ y : E n, Measurable (fun z : E n => ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ)))) :=
    fun y => ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal
  -- the kernel `|y - z|^(1-n)` has integral at most `n α(n) 2r` over the ball
  have hker_int : ∀ y ∈ B, ∫⁻ z in B, ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ))) ≤ K2 := by
    intro y hy
    have hsub : B ⊆ ball y (2 * r) := fun z hz => by
      rw [mem_ball]
      calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
        _ < r + r := add_lt_add (mem_ball.mp hz) (by rw [dist_comm]; exact mem_ball.mp hy)
        _ = 2 * r := by ring
    calc ∫⁻ z in B, ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ)))
        ≤ ∫⁻ z in ball y (2 * r), ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ))) :=
          lintegral_mono_set hsub
      _ = ∫⁻ z in ball y (2 * r), ENNReal.ofReal (‖z - y‖ ^ (1 - (n : ℝ))) :=
          lintegral_congr fun z => by rw [norm_sub_rev]
      _ = ENNReal.ofReal ((n : ℝ) * α * ((2 * r) ^ ((n : ℝ) + (1 - n)) / ((n : ℝ) + (1 - n)))) :=
          lintegral_ball_sub_norm_rpow hn (by linarith) y (by positivity)
      _ = K2 := by
          rw [hK2, show (n : ℝ) + (1 - n) = 1 by ring, Real.rpow_one, div_one]
  have hF_meas : AEMeasurable (Function.uncurry fun y z : E n => ‖u y - u z‖ₑ ^ q)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have h1 : AEStronglyMeasurable (fun w : E n × E n => u w.1)
        ((volume.restrict B).prod (volume.restrict B)) :=
      hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun w : E n × E n => u w.2)
        ((volume.restrict B).prod (volume.restrict B)) :=
      hu_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.sub h2).enorm.pow_const q
  have hH_meas : AEMeasurable (Function.uncurry fun z y : E n =>
      G y * ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ))))
      ((volume.restrict B).prod (volume.restrict B)) :=
    ((hG_meas.comp measurable_snd).mul (hker_meas.comp (measurable_snd.prodMk measurable_fst))
      ).aemeasurable
  have hconst : (volume B)⁻¹ * (K1 * K2) = ENNReal.ofReal (2 * n * C * r ^ q) := by
    have hrn : 0 < r ^ n * α := by positivity
    have hexp : r ^ ((n : ℝ) + q - 1) * r = r ^ n * r ^ q := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel, Real.rpow_add hr, Real.rpow_natCast]
    rw [hMval, ← ENNReal.ofReal_inv_of_pos hrn, hK1, hK2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc (r ^ n * α)⁻¹ * (C * r ^ ((n : ℝ) + q - 1) * (n * α * (2 * r)))
        = (r ^ n * α)⁻¹ * (2 * n * C * α) * (r ^ ((n : ℝ) + q - 1) * r) := by ring
      _ = (r ^ n * α)⁻¹ * (2 * n * C * α) * (r ^ n * r ^ q) := by rw [hexp]
      _ = 2 * n * C * r ^ q := by field_simp
  calc ∫⁻ y in B, ‖u y - ⨍ z in B, u z‖ₑ ^ q
      ≤ ∫⁻ y in B, (volume B)⁻¹ * ∫⁻ z in B, ‖u y - u z‖ₑ ^ q :=
        lintegral_mono fun y => enorm_sub_setAverage_rpow_le hMpos hMfin hu_int hq (u y)
    _ = (volume B)⁻¹ * ∫⁻ y in B, ∫⁻ z in B, ‖u y - u z‖ₑ ^ q :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hMpos)
    _ = (volume B)⁻¹ * ∫⁻ z in B, ∫⁻ y in B, ‖u y - u z‖ₑ ^ q := by
        rw [lintegral_lintegral_swap hF_meas]
    _ ≤ (volume B)⁻¹ * ∫⁻ z in B, K1 * ∫⁻ y in B,
          G y * ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ))) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun z hz =>
          hpot x hr (ball_subset_closedBall hz) hu)
    _ = (volume B)⁻¹ * (K1 * ∫⁻ z in B, ∫⁻ y in B,
          G y * ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = (volume B)⁻¹ * (K1 * ∫⁻ y in B,
          G y * ∫⁻ z in B, ENNReal.ofReal (‖y - z‖ ^ (1 - (n : ℝ)))) := by
        rw [lintegral_lintegral_swap hH_meas]
        refine congrArg _ (congrArg _ (lintegral_congr fun y => ?_))
        rw [lintegral_const_mul _ (hker_z y)]
    _ ≤ (volume B)⁻¹ * (K1 * ∫⁻ y in B, G y * K2) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (setLIntegral_mono' measurableSet_ball fun y hy => mul_le_mul' le_rfl (hker_int y hy)))
    _ = ((volume B)⁻¹ * (K1 * K2)) * ∫⁻ y in B, G y := by
        rw [lintegral_mul_const _ hG_meas]
        ring
    _ = ENNReal.ofReal (2 * n * C * r ^ q) * ∫⁻ y in B, ‖fderiv ℝ u y‖ₑ ^ q := by
        rw [hconst]

end AnalysisBase.Sobolev
