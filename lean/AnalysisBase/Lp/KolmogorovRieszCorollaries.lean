/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.KolmogorovRieszTop
import AnalysisBase.Lp.Young

/-!
# Local and Endpoint Corollaries of the Kolmogorov–Riesz Compactness Theorem

This module proves the local and endpoint forms of the Kolmogorov–Riesz–Fréchet compactness theorem
and its corollaries from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), §4.5, printed pp. 111–114, for `1 ≤ p < ∞` (including `p = 1`),
with a project extension of the sufficient tightness criterion to `p = ∞`:

* `AnalysisBase.Lp.kolmogorov_riesz_local` (`Kolmogorov-Riesz-Local`, Brezis Theorem 4.26,
  printed p. 111): the restriction to any measurable set `Ω ⊆ ℝᵈ` of finite measure of a bounded,
  uniformly translation-equicontinuous family in `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`) has compact closure in
  `Lᵖ(Ω)`.
* `AnalysisBase.Lp.kolmogorov_riesz_tight` (`Kolmogorov-Riesz-Tight`, Brezis Corollary 4.27,
  printed p. 113, with the project endpoint): a bounded, uniformly translation-equicontinuous
  family in `Lᵖ(ℝᵈ)` (`1 ≤ p ≤ ∞`)
  whose `Lᵖ` norms outside bounded measurable sets are uniformly small has compact closure in
  `Lᵖ(ℝᵈ)`.
* `AnalysisBase.Lp.convolution_compactness` (`Convolution-Compactness`, Brezis Corollary 4.28,
  printed p. 114): convolution with a fixed kernel `G ∈ L¹(ℝᵈ)` maps any bounded family in
  `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`) into `Lᵖ(ℝᵈ)`, and its restriction to any measurable set `Ω ⊆ ℝᵈ` of
  finite measure has compact closure in `Lᵖ(Ω)`.
-/

noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace AnalysisBase.Lp

/-! ### Helper lemmas for local Kolmogorov–Riesz -/

/-- Elementary `ENNReal` power inequality `(a + b) ^ p ≤ 2 ^ p * a ^ p + 2 ^ p * b ^ p` for
`0 ≤ p`. -/
private lemma rpow_add_le_two_rpow_mul_add (a b : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * a ^ p + 2 ^ p * b ^ p := by
  have hab : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow hab hp
    _ = 2 ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg 2 (max a b) hp
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases max_choice a b with hmax | hmax
        · rw [hmax]; exact self_le_add_right _ _
        · rw [hmax]; exact self_le_add_left _ _
    _ = 2 ^ p * a ^ p + 2 ^ p * b ^ p := mul_add _ _ _

/-- Averaging over translations in a ball `B(0, δ)` controls the `Lᵖ` integral of `f` on any
set `A ⊆ ℝᵈ` in terms of the translation modulus and the measure of `A`. -/
private lemma lintegral_rpow_restrict_le_of_translation {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {δ η M : ℝ} (h_trans : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal η ^ p)
    (h_norm : ∫⁻ x, ‖f x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal M ^ p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.restrict A)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ) ≤
      2 ^ p * ENNReal.ofReal η ^ p * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ) +
      2 ^ p * ENNReal.ofReal M ^ p * volume A := by
  have hp_nn : 0 ≤ p := zero_le_one.trans hp
  let Bδ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 δ
  let μA : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict A
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Bδ
  have h_ptwise : ∀ x h : EuclideanSpace ℝ (Fin d),
      ‖f x‖ₑ ^ p ≤ 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p + 2 ^ p * ‖f (x + h)‖ₑ ^ p := by
    intro x h
    have h_tri : ‖f x‖ₑ ≤ ‖f (x + h) - f x‖ₑ + ‖f (x + h)‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : f x = f (x + h) - (f (x + h) - f x) := by ring
      calc |f x| = |f (x + h) - (f (x + h) - f x)| := by rw [← heq]
        _ ≤ |f (x + h)| + |f (x + h) - f x| := abs_sub _ _
        _ = |f (x + h) - f x| + |f (x + h)| := add_comm _ _
    exact (ENNReal.rpow_le_rpow h_tri hp_nn).trans (rpow_add_le_two_rpow_mul_add _ _ hp_nn)
  have hF2_meas : Measurable (Function.uncurry
      fun (h x : EuclideanSpace ℝ (Fin d)) => 2 ^ p * ‖f (x + h)‖ₑ ^ p) :=
    measurable_const.mul ((hf.comp (measurable_snd.add measurable_fst)).enorm.pow_const p)
  have h_lhs : ∫⁻ _h, (∫⁻ x, ‖f x‖ₑ ^ p ∂μA) ∂μB =
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μA) * volume Bδ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have h_term1 : ∫⁻ h, (∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) ∂μB ≤
      2 ^ p * ENNReal.ofReal η ^ p * volume Bδ := by
    have h_in : ∀ h ∈ Bδ,
        ∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA ≤ 2 ^ p * ENNReal.ofReal η ^ p := by
      intro h hh
      have hh_norm : ‖h‖ < δ := by simpa [Bδ, Metric.mem_ball, dist_zero_right] using hh
      have h_meas_x : Measurable (fun x => ‖f (x + h) - f x‖ₑ ^ p) :=
        ((hf.comp (measurable_id.add_const h)).sub hf).enorm.pow_const p
      rw [lintegral_const_mul _ h_meas_x]
      gcongr
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (h_trans h hh_norm)
    calc ∫⁻ h, (∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) ∂μB
        ≤ ∫⁻ _h, 2 ^ p * ENNReal.ofReal η ^ p ∂μB :=
          setLIntegral_mono' measurableSet_ball h_in
      _ = 2 ^ p * ENNReal.ofReal η ^ p * volume Bδ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  have h_term2 : ∫⁻ h, (∫⁻ x, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μA) ∂μB ≤
      2 ^ p * ENNReal.ofReal M ^ p * volume A := by
    rw [lintegral_lintegral_swap hF2_meas.aemeasurable]
    have h_in : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ h, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μB ≤ 2 ^ p * ENNReal.ofReal M ^ p := by
      intro x
      have h_meas_h : Measurable (fun h => ‖f (x + h)‖ₑ ^ p) :=
        (hf.comp (measurable_const.add measurable_id)).enorm.pow_const p
      rw [lintegral_const_mul _ h_meas_h]
      gcongr
      calc ∫⁻ h, ‖f (x + h)‖ₑ ^ p ∂μB
          ≤ ∫⁻ h, ‖f (x + h)‖ₑ ^ p ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ y, ‖f y‖ₑ ^ p ∂volume := lintegral_add_left_eq_self (fun y => ‖f y‖ₑ ^ p) x
        _ ≤ ENNReal.ofReal M ^ p := h_norm
    calc ∫⁻ x, (∫⁻ h, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μB) ∂μA
        ≤ ∫⁻ _x, 2 ^ p * ENNReal.ofReal M ^ p ∂μA := lintegral_mono h_in
      _ = 2 ^ p * ENNReal.ofReal M ^ p * volume A := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  have h_inner_add : ∀ h : EuclideanSpace ℝ (Fin d),
      ∫⁻ x, (2 ^ p * ‖f (x + h) - f x‖ₑ ^ p + 2 ^ p * ‖f (x + h)‖ₑ ^ p) ∂μA =
        (∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) +
          ∫⁻ x, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μA := by
    intro h
    exact lintegral_add_left
      (measurable_const.mul (((hf.comp (measurable_id.add_const h)).sub hf).enorm.pow_const p)) _
  have h_outer_meas : Measurable
      (fun h : EuclideanSpace ℝ (Fin d) => ∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) := by
    have hF1 : Measurable (Function.uncurry
        fun (h x : EuclideanSpace ℝ (Fin d)) => 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p) :=
      measurable_const.mul
        (((hf.comp (measurable_snd.add measurable_fst)).sub
          (hf.comp measurable_snd)).enorm.pow_const p)
    exact hF1.lintegral_prod_right'
  rw [← h_lhs]
  calc ∫⁻ h, (∫⁻ x, ‖f x‖ₑ ^ p ∂μA) ∂μB
      ≤ ∫⁻ h, (∫⁻ x, (2 ^ p * ‖f (x + h) - f x‖ₑ ^ p + 2 ^ p * ‖f (x + h)‖ₑ ^ p) ∂μA) ∂μB :=
        lintegral_mono fun h => lintegral_mono fun x => h_ptwise x h
    _ = ∫⁻ h, ((∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) +
          ∫⁻ x, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μA) ∂μB :=
        lintegral_congr h_inner_add
    _ = (∫⁻ h, (∫⁻ x, 2 ^ p * ‖f (x + h) - f x‖ₑ ^ p ∂μA) ∂μB) +
          ∫⁻ h, (∫⁻ x, 2 ^ p * ‖f (x + h)‖ₑ ^ p ∂μA) ∂μB :=
        lintegral_add_left h_outer_meas _
    _ ≤ 2 ^ p * ENNReal.ofReal η ^ p * volume Bδ + 2 ^ p * ENNReal.ofReal M ^ p * volume A :=
        add_le_add h_term1 h_term2

/-- On a measurable set `Ω` of finite measure, a bounded, uniformly translation-equicontinuous
family in `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`) has uniformly small `Lᵖ(Ω \ closedBall 0 R)` norm for large `R`. -/
private lemma uniform_eLpNorm_restrict_diff_closedBall_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp (f i) p volume)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ i,
      eLpNorm (f i) p (volume.restrict (Ω \ Metric.closedBall 0 R)) ≤ ENNReal.ofReal ε := by
  have hp_one : 1 ≤ p := Fact.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_one
  have hp_ne_zero : p ≠ 0 := hp_pos.ne'
  set p₀ : ℝ := p.toReal
  have hp₀_one : 1 ≤ p₀ := by simpa [p₀] using ENNReal.toReal_mono hp_top hp_one
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀_one
  set η : ℝ := ε / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := h_trans η hη_pos
  let Bδ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 δ
  have hBδ_pos : 0 < volume Bδ := Metric.measure_ball_pos volume 0 hδ_pos
  have hBδ_ne_zero : volume Bδ ≠ 0 := hBδ_pos.ne'
  have hBδ_ne_top : volume Bδ ≠ ⊤ := measure_ball_lt_top.ne
  let Aseq : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => Ω \ Metric.closedBall 0 (n : ℝ)
  have hA_anti : Antitone Aseq := fun m n hmn =>
    sdiff_subset_sdiff_right (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hA_meas : ∀ n, NullMeasurableSet (Aseq n) volume := fun n =>
    (hΩ_meas.diff measurableSet_closedBall).nullMeasurableSet
  have hA_fin : ∃ n, volume (Aseq n) ≠ ⊤ :=
    ⟨0, ((measure_mono sdiff_subset).trans_lt hΩ_fin).ne⟩
  have hA_iInter : (⋂ n : ℕ, Aseq n) = ∅ := by
    ext x
    simp only [mem_iInter, Aseq, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine ⟨n, fun hx => hx.2 ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  have h_tendsto : Tendsto (fun n => volume (Aseq n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
    rwa [hA_iInter, measure_empty] at h
  set thresh : ℝ≥0∞ := ENNReal.ofReal ((η / M) ^ p₀) * volume Bδ
  have hthresh_pos : 0 < thresh := by
    refine ENNReal.mul_pos ?_ hBδ_ne_zero
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hη_pos hM_pos) p₀)).ne'
  obtain ⟨N, hN⟩ := (Tendsto.eventually_lt_const hthresh_pos h_tendsto).exists
  set R : ℝ := max (N : ℝ) 1
  refine ⟨R, lt_of_lt_of_le one_pos (le_max_right _ _), fun i => ?_⟩
  have hR_sub : Ω \ Metric.closedBall 0 R ⊆ Aseq N :=
    sdiff_subset_sdiff_right (Metric.closedBall_subset_closedBall (le_max_left _ _))
  refine (eLpNorm_mono_measure (f i) (Measure.restrict_mono hR_sub le_rfl)).trans ?_
  set f' : EuclideanSpace ℝ (Fin d) → ℝ := (hf i).aestronglyMeasurable.mk (f i)
  have hf'_meas : Measurable f' := (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_ae : f i =ᵐ[volume] f' := (hf i).aestronglyMeasurable.ae_eq_mk
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hf'_ae),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top hf'_meas.aestronglyMeasurable]
  have h_trans_lint : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      ∫⁻ x, ‖f' (x + h) - f' x‖ₑ ^ p₀ ∂volume ≤ ENNReal.ofReal η ^ p₀ := by
    intro h hh
    have h_shift_ae : (fun x => f' (x + h)) =ᵐ[volume] fun x => f i (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf'_ae.symm
    have h_diff_ae : (fun x => f' (x + h) - f' x) =ᵐ[volume] fun x => f i (x + h) - f i x := by
      filter_upwards [h_shift_ae, hf'_ae.symm] with x hx1 hx2
      rw [hx1, hx2]
    have h_elp : eLpNorm (fun x => f' (x + h) - f' x) p volume ≤ ENNReal.ofReal η := by
      rw [eLpNorm_congr_ae h_diff_ae]
      exact (hδ h hh i).le
    have h_meas_diff : Measurable (fun x => f' (x + h) - f' x) :=
      (hf'_meas.comp (measurable_id.add_const h)).sub hf'_meas
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top
      h_meas_diff.aestronglyMeasurable] at h_elp
    have h_pow := ENNReal.rpow_le_rpow h_elp hp₀_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one] at h_pow
  have h_norm_lint : ∫⁻ x, ‖f' x‖ₑ ^ p₀ ∂volume ≤ ENNReal.ofReal M ^ p₀ := by
    have h_elp : eLpNorm f' p volume ≤ ENNReal.ofReal M := by
      rw [← eLpNorm_congr_ae hf'_ae]
      exact hM i
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top
      hf'_meas.aestronglyMeasurable] at h_elp
    have h_pow := ENNReal.rpow_le_rpow h_elp hp₀_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one] at h_pow
  have h_main := lintegral_rpow_restrict_le_of_translation (A := Aseq N) hp₀_one hf'_meas
    h_trans_lint h_norm_lint
  have h_second_term :
      2 ^ p₀ * ENNReal.ofReal M ^ p₀ * volume (Aseq N) ≤
        2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ := by
    have h_prod : ENNReal.ofReal M ^ p₀ * ENNReal.ofReal ((η / M) ^ p₀) =
        ENNReal.ofReal η ^ p₀ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hM_pos.le hp₀_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hη_pos.le hp₀_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le p₀),
        ← Real.mul_rpow hM_pos.le (div_nonneg hη_pos.le hM_pos.le),
        mul_div_cancel₀ _ hM_pos.ne']
    calc 2 ^ p₀ * ENNReal.ofReal M ^ p₀ * volume (Aseq N)
        ≤ 2 ^ p₀ * ENNReal.ofReal M ^ p₀ * thresh := by gcongr
      _ = 2 ^ p₀ * (ENNReal.ofReal M ^ p₀ * ENNReal.ofReal ((η / M) ^ p₀)) * volume Bδ := by
          dsimp [thresh]; ring
      _ = 2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ := by rw [h_prod]
  have h_two_rpow : (2 : ℝ≥0∞) ≤ 2 ^ p₀ := by
    conv_lhs => rw [← ENNReal.rpow_one 2]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp₀_one
  have h_four_eq : 2 ^ p₀ * 2 ^ p₀ * ENNReal.ofReal η ^ p₀ = ENNReal.ofReal ε ^ p₀ := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hη_pos.le hp₀_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hε.le hp₀_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) p₀),
      ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) hη_pos.le]
    congr 2
    dsimp [η]
    ring
  have h_sum_bd :
      (∫⁻ x, ‖f' x‖ₑ ^ p₀ ∂(volume.restrict (Aseq N))) * volume Bδ ≤
        ENNReal.ofReal ε ^ p₀ * volume Bδ := by
    calc (∫⁻ x, ‖f' x‖ₑ ^ p₀ ∂(volume.restrict (Aseq N))) * volume Bδ
        ≤ 2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ +
            2 ^ p₀ * ENNReal.ofReal M ^ p₀ * volume (Aseq N) := h_main
      _ ≤ 2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ +
            2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ := add_le_add le_rfl h_second_term
      _ = 2 * 2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ := by ring
      _ ≤ 2 ^ p₀ * 2 ^ p₀ * ENNReal.ofReal η ^ p₀ * volume Bδ := by gcongr
      _ = ENNReal.ofReal ε ^ p₀ * volume Bδ := by rw [h_four_eq]
  have h_lint_bd :
      ∫⁻ x, ‖f' x‖ₑ ^ p₀ ∂(volume.restrict (Aseq N)) ≤ ENNReal.ofReal ε ^ p₀ := by
    rwa [mul_comm _ (volume Bδ), mul_comm _ (volume Bδ),
      ENNReal.mul_le_mul_iff_right hBδ_ne_zero hBδ_ne_top] at h_sum_bd
  calc (∫⁻ x, ‖f' x‖ₑ ^ p₀ ∂(volume.restrict (Aseq N))) ^ (1 / p₀)
      ≤ (ENNReal.ofReal ε ^ p₀) ^ (1 / p₀) :=
        ENNReal.rpow_le_rpow h_lint_bd (one_div_nonneg.mpr hp₀_pos.le)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one]

/-- Pointwise multiplication by a bounded measurable function preserves `MemLp` with an explicit
`eLpNorm` bound. -/
private lemma eLpNorm_mul_of_abs_le {d : ℕ} {p : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : AEStronglyMeasurable c μ) (hu : AEStronglyMeasurable u μ)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x, |c x| ≤ C) :
    eLpNorm (fun x => c x * u x) p μ ≤ ENNReal.ofReal C * eLpNorm u p μ := by
  calc eLpNorm (fun x => c x * u x) p μ
      ≤ eLpNorm (C • u) p μ := by
        refine eLpNorm_mono_enorm (hc.mul hu) fun x => ?_
        rw [Pi.smul_apply, enorm_mul, enorm_smul, Real.enorm_eq_ofReal_abs (c x),
          Real.enorm_of_nonneg hC]
        gcongr
        exact hc_bd x
    _ = ENNReal.ofReal C * eLpNorm u p μ := by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC]

/-- A totally bounded subset of a complete metric space has compact closure. -/
private lemma isCompact_closure_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {s : Set X} (hs : TotallyBounded s) :
    IsCompact (closure s) :=
  isCompact_iff_totallyBounded_isComplete.mpr ⟨hs.closure, isClosed_closure.isComplete⟩

/-- Multiplying a bounded, uniformly translation-equicontinuous family in `Lᵖ(ℝᵈ)` (`1 ≤ p < ∞`)
by a smooth bump function `χ : ContDiffBump 0` yields a totally bounded family in `Lᵖ(ℝᵈ)`, by the
global Kolmogorov–Riesz theorem `totallyBounded_iff_kolmogorov_riesz`. -/
private lemma totallyBounded_mul_contDiffBump {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M)
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε) :
    ∃ hg : ∀ i, MemLp (fun x => χ x * f i x) p volume,
      TotallyBounded (Set.range fun i => (hg i).toLp (fun x => χ x * f i x)) := by
  have hp_one : 1 ≤ p := Fact.out
  have hχ_abs : ∀ x : EuclideanSpace ℝ (Fin d), |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hχ_meas : AEStronglyMeasurable χ volume := χ.continuous.aestronglyMeasurable
  have hg_bd : ∀ i, eLpNorm (fun x => χ x * f i x) p volume ≤ eLpNorm (f i) p volume := by
    intro i
    simpa using eLpNorm_mul_of_abs_le (p := p) hχ_meas (hf i).aestronglyMeasurable
      zero_le_one hχ_abs
  have hg : ∀ i, MemLp (fun x => χ x * f i x) p volume :=
    fun i => (hg_bd i).trans_lt (hf i).eLpNorm_lt_top
  refine ⟨hg, (totallyBounded_iff_kolmogorov_riesz hp_top hg).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Lp.norm_toLp]
    have h_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hg_bd i).trans (hM i))
    rwa [ENNReal.toReal_ofReal hM_pos.le] at h_le
  · intro ε hε
    refine ⟨χ.rOut, χ.rOut_pos, fun i => ?_⟩
    have h_zero : (fun x => χ x * f i x) =ᵐ[volume.restrict (Metric.closedBall 0 χ.rOut)ᶜ] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      have hx_not_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) χ.rOut :=
        fun h => hx (Metric.ball_subset_closedBall h)
      have hχ_zero : χ x = 0 := by
        by_contra hne
        exact hx_not_ball (χ.support_eq ▸ hne)
      simp [hχ_zero]
    rw [eLpNorm_congr_ae h_zero, eLpNorm_zero]
    exact ENNReal.ofReal_pos.mpr hε
  · intro ε hε
    have hε3_pos : 0 < ε / 3 := by positivity
    have hεM_pos : 0 < ε / (3 * M) := div_pos hε (by positivity)
    have hχ_uc : UniformContinuous χ :=
      χ.hasCompactSupport.uniformContinuous_of_continuous χ.continuous
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hχ_uc (ε / (3 * M)) hεM_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := h_trans (ε / 3) hε3_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun h hh i => ?_⟩
    have hh₁ : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
    have hh₂ : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
    have h_decomp : (fun x => χ (x + h) * f i (x + h) - χ x * f i x) =
        (fun x => χ (x + h) * (f i (x + h) - f i x)) +
        (fun x => (χ (x + h) - χ x) * f i x) := by
      ext x; dsimp; ring
    rw [h_decomp]
    have hχ_shift_meas : AEStronglyMeasurable (fun x => χ (x + h)) volume :=
      (χ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    have hfi_diff_meas : AEStronglyMeasurable (fun x => f i (x + h) - f i x) volume :=
      ((hf i).comp_measurePreserving
        (measurePreserving_add_right volume h)).aestronglyMeasurable.sub
        (hf i).aestronglyMeasurable
    have h_part1 :
        eLpNorm (fun x => χ (x + h) * (f i (x + h) - f i x)) p volume ≤
          ENNReal.ofReal (ε / 3) := by
      have h1 := eLpNorm_mul_of_abs_le (p := p) hχ_shift_meas hfi_diff_meas
        zero_le_one (fun x => hχ_abs (x + h))
      rw [ENNReal.ofReal_one, one_mul] at h1
      exact h1.trans (hδ₂ h hh₂ i).le
    have h_part2 :
        eLpNorm (fun x => (χ (x + h) - χ x) * f i x) p volume ≤
          ENNReal.ofReal (ε / 3) := by
      have h_diff_bd : ∀ x, |χ (x + h) - χ x| ≤ ε / (3 * M) := by
        intro x
        have h_dist : dist (x + h) x < δ₁ := by simpa [dist_add_self_left] using hh₁
        exact (Real.dist_eq (χ (x + h)) (χ x) ▸ hδ₁ h_dist).le
      have h2 := eLpNorm_mul_of_abs_le (p := p) (hχ_shift_meas.sub hχ_meas)
        (hf i).aestronglyMeasurable hεM_pos.le h_diff_bd
      calc eLpNorm (fun x => (χ (x + h) - χ x) * f i x) p volume
          ≤ ENNReal.ofReal (ε / (3 * M)) * eLpNorm (f i) p volume := h2
        _ ≤ ENNReal.ofReal (ε / (3 * M)) * ENNReal.ofReal M := by gcongr; exact hM i
        _ = ENNReal.ofReal (ε / 3) := by
            rw [← ENNReal.ofReal_mul hεM_pos.le]
            congr 1
            field_simp [hM_pos.ne']
    calc eLpNorm ((fun x => χ (x + h) * (f i (x + h) - f i x)) +
            fun x => (χ (x + h) - χ x) * f i x) p volume
        ≤ eLpNorm (fun x => χ (x + h) * (f i (x + h) - f i x)) p volume +
            eLpNorm (fun x => (χ (x + h) - χ x) * f i x) p volume := eLpNorm_add_le hp_one
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add h_part1 h_part2
      _ = ENNReal.ofReal (2 * ε / 3) := by
          rw [← ENNReal.ofReal_add hε3_pos.le hε3_pos.le]
          congr 1; ring
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-! ### Main results -/

/-- **Local Kolmogorov–Riesz compactness theorem** (Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations*, Theorem 4.26, printed p. 111).
For `1 ≤ p < ∞`, if a family `(f i)` in `Lᵖ(ℝᵈ)` is bounded and uniformly continuous under
translation, then for every measurable set `Ω ⊆ ℝᵈ` with finite measure, the closure of the
restricted family `(f i)|_Ω` in `Lᵖ(Ω)` is compact. -/
theorem kolmogorov_riesz_local {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) :
    IsCompact (closure (Set.range fun i => ((hf i).restrict Ω).toLp (f i))) := by
  refine isCompact_closure_of_totallyBounded ?_
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp h_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal M := by
    intro i
    have h_norm : ‖(hf i).toLp (f i)‖ ≤ M :=
      (hM₀ ((hf i).toLp (f i)) ⟨i, rfl⟩).trans (le_max_left _ _)
    rw [Lp.norm_toLp] at h_norm
    rw [← ENNReal.ofReal_toReal (hf i).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal h_norm
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, hR_pos, hR_tail⟩ :=
    uniform_eLpNorm_restrict_diff_closedBall_le hp_top hf hM_pos hM h_trans hΩ_meas hΩ_fin hε2
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R, R + 1, hR_pos, lt_add_one R⟩
  obtain ⟨hg, h_tb_g⟩ := totallyBounded_mul_contDiffBump hp_top χ hf hM_pos hM h_trans
  obtain ⟨U, hU_fin, hU_cov⟩ := Metric.totallyBounded_iff.mp h_tb_g (ε / 2) hε2
  let resΩ : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℝ p (volume.restrict Ω) :=
    fun u => ((Lp.memLp u).restrict Ω).toLp u
  refine ⟨resΩ '' U, hU_fin.image _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨u, huU, hu_dist⟩ := Set.mem_iUnion₂.mp (hU_cov ⟨i, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨resΩ u, ⟨u, huU, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  set fiΩ : Lp ℝ p (volume.restrict Ω) := ((hf i).restrict Ω).toLp (f i)
  set gi : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hg i).toLp (fun x => χ x * f i x)
  have h_dist1 : dist fiΩ (resΩ gi) ≤ ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def]
    have h_sub_ae : ⇑(fiΩ - resΩ gi) =ᵐ[volume.restrict Ω] fun x => f i x - χ x * f i x := by
      have hgi_ae : ⇑(resΩ gi) =ᵐ[volume.restrict Ω] fun x => χ x * f i x :=
        (((Lp.memLp gi).restrict Ω).coeFn_toLp).trans (ae_restrict_of_ae (hg i).coeFn_toLp)
      filter_upwards [Lp.coeFn_sub fiΩ (resΩ gi), ((hf i).restrict Ω).coeFn_toLp, hgi_ae]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [eLpNorm_congr_ae h_sub_ae]
    set Bc : Set (EuclideanSpace ℝ (Fin d)) := (Metric.closedBall 0 R)ᶜ
    have hBc_meas : MeasurableSet Bc := measurableSet_closedBall.compl
    have h_ind_eq : (fun x => f i x - χ x * f i x) =
        Bc.indicator (fun x => f i x - χ x * f i x) := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · have hxBc : x ∉ Bc := fun h => h hx
        have hχ1 : χ x = 1 := χ.one_of_mem_closedBall hx
        simp [hxBc, hχ1]
      · simp [Bc, hx]
    have h_elp_le :
        eLpNorm (fun x => f i x - χ x * f i x) p (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 2) := by
      conv_lhs => rw [h_ind_eq]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hBc_meas.nullMeasurableSet,
        Measure.restrict_restrict hBc_meas]
      have h_inter_eq : Bc ∩ Ω = Ω \ Metric.closedBall 0 R := by
        ext x; simp [Bc, Set.mem_sdiff, and_comm]
      rw [h_inter_eq]
      have h_diff_meas : AEStronglyMeasurable (fun x => f i x - χ x * f i x)
          (volume.restrict (Ω \ Metric.closedBall 0 R)) :=
        ((hf i).aestronglyMeasurable.sub (hg i).aestronglyMeasurable).restrict
      refine (eLpNorm_mono_enorm h_diff_meas fun x => ?_).trans (hR_tail i)
      have h_eq : f i x - χ x * f i x = (1 - χ x) * f i x := by ring
      have h1χ_nn : 0 ≤ 1 - χ x := sub_nonneg.mpr χ.le_one
      have h1χ_le : |1 - χ x| ≤ 1 := by
        rw [abs_of_nonneg h1χ_nn]
        linarith [χ.nonneg' x]
      rw [h_eq, enorm_mul, Real.enorm_eq_ofReal_abs (1 - χ x)]
      calc ENNReal.ofReal |1 - χ x| * ‖f i x‖ₑ
          ≤ ENNReal.ofReal 1 * ‖f i x‖ₑ := by gcongr
        _ = ‖f i x‖ₑ := by simp
    have h_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_elp_le
    rwa [ENNReal.toReal_ofReal hε2.le] at h_real
  have h_dist2 : dist (resΩ gi) (resΩ u) < ε / 2 := by
    have h_noninc : dist (resΩ gi) (resΩ u) ≤ dist gi u := by
      rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
      have h_ae1 : ⇑(resΩ gi - resΩ u) =ᵐ[volume.restrict Ω] fun x => gi x - u x := by
        filter_upwards [Lp.coeFn_sub (resΩ gi) (resΩ u),
          ((Lp.memLp gi).restrict Ω).coeFn_toLp,
          ((Lp.memLp u).restrict Ω).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have h_ae2 : ⇑(gi - u) =ᵐ[volume] fun x => gi x - u x :=
        Lp.coeFn_sub gi u
      rw [eLpNorm_congr_ae h_ae1, eLpNorm_congr_ae h_ae2]
      refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self)
      rw [← eLpNorm_congr_ae h_ae2]
      exact Lp.eLpNorm_ne_top (gi - u)
    exact h_noninc.trans_lt (Metric.mem_ball.mp hu_dist)
  calc dist fiΩ (resΩ u)
      ≤ dist fiΩ (resΩ gi) + dist (resΩ gi) (resΩ u) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_dist1 h_dist2
    _ = ε := add_halves ε

/-- **Kolmogorov–Riesz compactness theorem under tightness** (Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Corollary 4.27, printed p. 113,
for finite exponents; the infinity endpoint is a project extension).
For `1 ≤ p ≤ ∞`, if a family `(f i)` in `Lᵖ(ℝᵈ)` is bounded, uniformly continuous under
translation, and tight outside bounded measurable sets (for every `ε > 0` there is a bounded
measurable set `Ω ⊆ ℝᵈ` such that `‖f i‖_{Lᵖ(ℝᵈ \ Ω)} < ε` for all `i`), then the closure of the
family in `Lᵖ(ℝᵈ)` is compact. -/
theorem kolmogorov_riesz_tight {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    (h_tight : ∀ ε : ℝ, 0 < ε → ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ ∀ i,
        eLpNorm (f i) p (volume.restrict Ωᶜ) < ENNReal.ofReal ε) :
    IsCompact (closure (Set.range fun i => (hf i).toLp (f i))) := by
  have h_tails : HasUniformLpTails p f := by
    intro ε hε
    obtain ⟨Ω, hΩ_bdd, _, hΩ_tail⟩ := h_tight ε hε
    obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set R : ℝ := max R₀ 1
    refine ⟨R, lt_of_lt_of_le one_pos (le_max_right _ _), fun i => ?_⟩
    have h_compl : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆ Ωᶜ :=
      compl_subset_compl.mpr (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
    exact (eLpNorm_mono_measure (f i) (Measure.restrict_mono h_compl le_rfl)).trans_lt (hΩ_tail i)
  apply isCompact_closure_of_totallyBounded
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact totallyBounded_of_kolmogorov_riesz_top hf h_bdd h_tails h_trans
  · exact (totallyBounded_iff_kolmogorov_riesz hp_top hf).mpr ⟨h_bdd, h_tails, h_trans⟩

/-- **Compactness of convolution with an `L¹` kernel** (Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations*, Corollary 4.28, printed p. 114).
For `1 ≤ p < ∞`, let `G ∈ L¹(ℝᵈ)` and let `(u i)` be a bounded family in `Lᵖ(ℝᵈ)`. Then
`G ⋆ u i ∈ Lᵖ(ℝᵈ)` for every `i`, and for every measurable set `Ω ⊆ ℝᵈ` with finite measure, the
closure of the restricted family `(G ⋆ u i)|_Ω` in `Lᵖ(Ω)` is compact. -/
theorem convolution_compactness {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ∀ i, MemLp (u i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hu i).toLp (u i)))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) :
    ∃ hconv : ∀ i, MemLp (G ⋆[lsmul ℝ ℝ, volume] u i) p volume,
      IsCompact (closure (Set.range fun i =>
        ((hconv i).restrict Ω).toLp (G ⋆[lsmul ℝ ℝ, volume] u i))) := by
  have hp_one : 1 ≤ p := Fact.out
  have hG_mem : MemLp G 1 volume := memLp_one_iff_integrable.mpr hG
  have hyoung : ∀ i,
      (∀ᵐ x, ConvolutionExistsAt G (u i) x (lsmul ℝ ℝ) volume) ∧
        MemLp (G ⋆[lsmul ℝ ℝ, volume] u i) p volume ∧
        eLpNorm (G ⋆[lsmul ℝ ℝ, volume] u i) p volume ≤
          eLpNorm G 1 volume * eLpNorm (u i) p volume :=
    fun i => young_convolution_euclidean (r := p) le_rfl hp_one (by simp) hG_mem (hu i)
  have hconv : ∀ i, MemLp (G ⋆[lsmul ℝ ℝ, volume] u i) p volume := fun i => (hyoung i).2.1
  refine ⟨hconv, ?_⟩
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp h_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu_le : ∀ i, eLpNorm (u i) p volume ≤ ENNReal.ofReal M := by
    intro i
    have h_norm : ‖(hu i).toLp (u i)‖ ≤ M :=
      (hM₀ ((hu i).toLp (u i)) ⟨i, rfl⟩).trans (le_max_left _ _)
    rw [Lp.norm_toLp] at h_norm
    rw [← ENNReal.ofReal_toReal (hu i).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal h_norm
  have hconv_bdd : Bornology.IsBounded
      (Set.range fun i => (hconv i).toLp (G ⋆[lsmul ℝ ℝ, volume] u i)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(eLpNorm G 1 volume).toReal * M, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Lp.norm_toLp]
    have h_bd : eLpNorm (G ⋆[lsmul ℝ ℝ, volume] u i) p volume ≤
        ENNReal.ofReal ((eLpNorm G 1 volume).toReal * M) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hG_mem.eLpNorm_lt_top.ne]
      exact (hyoung i).2.2.trans (by gcongr; exact hu_le i)
    have h_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_bd
    rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hM_pos.le)] at h_real
  have hG_trans : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      eLpNorm (fun x => G (x + h) - G x) 1 volume < ENNReal.ofReal ε₀ := by
    have h_tb_G : TotallyBounded (Set.range fun _ : Unit => hG_mem.toLp G) :=
      (Set.toFinite _).totallyBounded
    have h_kr_G :=
      ((totallyBounded_iff_kolmogorov_riesz ENNReal.one_ne_top (fun _ : Unit => hG_mem)).mp
        h_tb_G).2.2
    intro ε₀ hε₀
    obtain ⟨δ, hδ_pos, hδ⟩ := h_kr_G ε₀ hε₀
    exact ⟨δ, hδ_pos, fun h hh => hδ h hh ()⟩
  have hconv_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
        eLpNorm
          (fun x => (G ⋆[lsmul ℝ ℝ, volume] u i) (x + h) - (G ⋆[lsmul ℝ ℝ, volume] u i) x)
          p volume < ENNReal.ofReal ε := by
    intro ε hε
    have hεM_pos : 0 < ε / M := div_pos hε hM_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := hG_trans (ε / M) hεM_pos
    refine ⟨δ, hδ_pos, fun h hh i => ?_⟩
    let Gh : EuclideanSpace ℝ (Fin d) → ℝ := fun y => G (y + h)
    let ΔG : EuclideanSpace ℝ (Fin d) → ℝ := fun y => G (y + h) - G y
    have hGh_mem : MemLp Gh 1 volume :=
      hG_mem.comp_measurePreserving (measurePreserving_add_right volume h)
    have hΔG_mem : MemLp ΔG 1 volume := hGh_mem.sub hG_mem
    have hyoung_Gh := young_convolution_euclidean (r := p) le_rfl hp_one (by simp) hGh_mem (hu i)
    have hyoung_ΔG := young_convolution_euclidean (r := p) le_rfl hp_one (by simp) hΔG_mem (hu i)
    have h_ae_eq :
        (fun x => (G ⋆[lsmul ℝ ℝ, volume] u i) (x + h) - (G ⋆[lsmul ℝ ℝ, volume] u i) x) =ᵐ[volume]
          (ΔG ⋆[lsmul ℝ ℝ, volume] u i) := by
      filter_upwards [hyoung_Gh.1, (hyoung i).1] with x hx_Gh hx_G
      have h_shift_int :
          (G ⋆[lsmul ℝ ℝ, volume] u i) (x + h) = (Gh ⋆[lsmul ℝ ℝ, volume] u i) x := by
        simp only [convolution_lsmul, smul_eq_mul, Gh]
        have h_eq_fn :
            (fun y => G (y + h) * u i (x - y)) =
              fun y => G (y + h) * u i ((x + h) - (y + h)) := by
          ext y; congr 2; abel
        rw [h_eq_fn, integral_add_right_eq_self (fun z => G z * u i ((x + h) - z)) h]
      rw [h_shift_int]
      simp only [convolution_lsmul, smul_eq_mul, Gh, ΔG]
      have hint1 : Integrable (fun y => G (y + h) * u i (x - y)) volume := by
        simpa [ConvolutionExistsAt, Gh] using hx_Gh
      have hint2 : Integrable (fun y => G y * u i (x - y)) volume := by
        simpa [ConvolutionExistsAt] using hx_G
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp; ring
    rw [eLpNorm_congr_ae h_ae_eq]
    calc eLpNorm (ΔG ⋆[lsmul ℝ ℝ, volume] u i) p volume
        ≤ eLpNorm ΔG 1 volume * eLpNorm (u i) p volume := hyoung_ΔG.2.2
      _ ≤ eLpNorm ΔG 1 volume * ENNReal.ofReal M := by gcongr; exact hu_le i
      _ < ENNReal.ofReal (ε / M) * ENNReal.ofReal M :=
          (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.mpr hM_pos).ne'
            ENNReal.ofReal_ne_top).mpr (hδ h hh)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hεM_pos.le, div_mul_cancel₀ _ hM_pos.ne']
  exact kolmogorov_riesz_local hp_top hconv hconv_bdd hconv_trans hΩ_meas hΩ_fin

end AnalysisBase.Lp
