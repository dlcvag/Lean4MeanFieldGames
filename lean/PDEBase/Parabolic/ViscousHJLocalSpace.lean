/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.ViscousHJLocalForcing
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Viscous Hamilton–Jacobi, local existence: the Duhamel image and its bounds

Second file of three (see `ViscousHJLocalForcing`).  The jets of `S(t) u₀ + ∫ S(t-s) f ds`, their
bounds and continuity, the time of existence, and the map on triples with its estimates.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

/-! ### The heat semigroup of the initial datum -/

section Semigroup

variable {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}

theorem InitialDatum.nonneg (hu₀ : InitialDatum u₀ A0 A1 A2) : 0 ≤ A0 ∧ 0 ≤ A1 ∧ 0 ≤ A2 :=
  ⟨(norm_nonneg _).trans (hu₀.bound0 0), (norm_nonneg _).trans (hu₀.bound1 0),
    (norm_nonneg _).trans (hu₀.bound2 0)⟩

theorem sext_slice_zero (g : Eucl n → ℝ) :
    (fun y => heatSemigroupExt ε g (y, 0)) = g := funext fun y => by simp [heatSemigroupExt]

theorem sext_slice_pos (g : Eucl n → ℝ) {t : ℝ} (ht : 0 < t) :
    (fun y => heatSemigroupExt ε g (y, t)) = fun y => heatCauchy g y (ε * t) :=
  funext fun y => heatSemigroupExt_of_pos ε g y ht

theorem sext_fderiv (hε : 0 < ε) {g : Eucl n → ℝ} (hg : ContDiff ℝ 1 g) {M L : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) (hL : ∀ y, ‖fderiv ℝ g y‖ ≤ L) {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    DifferentiableAt ℝ (fun y => heatSemigroupExt ε g (y, t)) x ∧
      (∀ v, fderiv ℝ (fun y => heatSemigroupExt ε g (y, t)) x v =
        heatSemigroupExt ε (fun y => fderiv ℝ g y v) (x, t)) ∧
      ‖fderiv ℝ (fun y => heatSemigroupExt ε g (y, t)) x‖ ≤ L := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [sext_slice_zero]
    exact ⟨(hg.differentiable (by norm_num)) x, fun v => by simp [heatSemigroupExt], hL x⟩
  · rw [sext_slice_pos g h]
    obtain ⟨hd, hv, hn⟩ := fderiv_heatCauchy_eq hg hM hL x (mul_pos hε h)
    refine ⟨hd, fun v => ?_, hn⟩
    rw [hv v]
    exact (heatSemigroupExt_of_pos ε _ x h).symm

theorem datum_dir (hu₀ : InitialDatum u₀ A0 A1 A2) (e : Eucl n) :
    ContDiff ℝ 1 (fun y => fderiv ℝ u₀ y e) ∧ (∀ y, ‖fderiv ℝ u₀ y e‖ ≤ A1 * ‖e‖) ∧
      (∀ y e', fderiv ℝ (fun z => fderiv ℝ u₀ z e) y e' = fderiv ℝ (fderiv ℝ u₀) y e' e) ∧
      (∀ y, ‖fderiv ℝ (fun z => fderiv ℝ u₀ z e) y‖ ≤ A2 * ‖e‖) := by
  have hG : ContDiff ℝ 1 (fderiv ℝ u₀) := hu₀.contDiff.fderiv_right (by norm_num)
  have hd : ∀ y e', fderiv ℝ (fun z => fderiv ℝ u₀ z e) y e' = fderiv ℝ (fderiv ℝ u₀) y e' e :=
    fun y e' => (fderiv_apply_aux (hG.differentiable (by norm_num) y) e e').symm
  refine ⟨hG.clm_apply contDiff_const, fun y => ?_, hd, fun y => ?_⟩
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hu₀.bound1 y) (norm_nonneg e))
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hu₀.nonneg.2.2) (norm_nonneg e))
      fun e' => ?_
    rw [hd]
    calc ‖fderiv ℝ (fderiv ℝ u₀) y e' e‖ ≤ ‖fderiv ℝ (fderiv ℝ u₀) y e'‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u₀) y‖ * ‖e'‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (A2 * ‖e'‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu₀.bound2 y) (norm_nonneg _))
            (norm_nonneg _)
      _ = A2 * ‖e‖ * ‖e'‖ := by ring

theorem sext_fderiv_second (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) {t : ℝ} (ht : 0 ≤ t)
    (x : Eucl n) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x‖ ≤ A2 ∧
      ∀ e e', fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x e' e =
        heatSemigroupExt ε (fun y => fderiv ℝ (fderiv ℝ u₀) y e' e) (x, t) := by
  have hg1 : ContDiff ℝ 1 u₀ := hu₀.contDiff.of_le (by norm_num)
  have hG : ContDiff ℝ 1 (fderiv ℝ u₀) := hu₀.contDiff.fderiv_right (by norm_num)
  have hfirst : ∀ y e, fderiv ℝ (fun z => heatSemigroupExt ε u₀ (z, t)) y e =
      heatSemigroupExt ε (fun z => fderiv ℝ u₀ z e) (y, t) := fun y e =>
    (sext_fderiv hε hg1 hu₀.bound0 hu₀.bound1 ht y).2.1 e
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x‖ ≤ A2 := by
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [sext_slice_zero]
      exact ⟨hG.differentiable (by norm_num) x, hu₀.bound2 x⟩
    · rw [sext_slice_pos u₀ h]
      exact fderiv_fderiv_heatCauchy_norm_le hu₀.contDiff hu₀.bound0 hu₀.bound1 hu₀.bound2 x
        (mul_pos hε h)
  refine ⟨hdiff.1, hdiff.2, fun e e' => ?_⟩
  rw [fderiv_apply_aux hdiff.1 e e']
  have hfun : (fun z => fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t)) z e) =
      fun z => heatSemigroupExt ε (fun y => fderiv ℝ u₀ y e) (z, t) := funext fun z => hfirst z e
  rw [hfun]
  obtain ⟨hc, hb1, hd, hb2⟩ := datum_dir hu₀ e
  have := (sext_fderiv hε hc hb1 hb2 ht x).2.1 e'
  rw [this]
  congr 2
  funext y
  exact hd y e'

theorem continuousOn_sext_dx1 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (T : ℝ) :
    ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, p.2)) p.1)
      (univ ×ˢ Icc 0 T) := by
  have hg1 : ContDiff ℝ 1 u₀ := hu₀.contDiff.of_le (by norm_num)
  refine continuousOn_clm_apply.mpr fun e => ?_
  obtain ⟨hc, hb1, -, -⟩ := datum_dir hu₀ e
  refine (continuousOn_heatSemigroupExt (T := T) hε hc.continuous hb1).congr fun p hp => ?_
  exact (sext_fderiv hε hg1 hu₀.bound0 hu₀.bound1 hp.2.1 p.1).2.1 e

theorem continuousOn_sext_dx2 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (T : ℝ) :
    ContinuousOn (fun p : Eucl n × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, p.2))) p.1) (univ ×ˢ Icc 0 T) := by
  refine continuousOn_clm_apply.mpr fun e' => continuousOn_clm_apply.mpr fun e => ?_
  have hG : ContDiff ℝ 1 (fderiv ℝ u₀) := hu₀.contDiff.fderiv_right (by norm_num)
  have hGG : Continuous (fderiv ℝ (fderiv ℝ u₀)) := hG.continuous_fderiv (by norm_num)
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ u₀) y e' e) :=
    (hGG.clm_apply continuous_const).clm_apply continuous_const
  have hb : ∀ y, ‖fderiv ℝ (fderiv ℝ u₀) y e' e‖ ≤ A2 * ‖e'‖ * ‖e‖ := fun y =>
    calc ‖fderiv ℝ (fderiv ℝ u₀) y e' e‖ ≤ ‖fderiv ℝ (fderiv ℝ u₀) y e'‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u₀) y‖ * ‖e'‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (A2 * ‖e'‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu₀.bound2 y) (norm_nonneg _))
            (norm_nonneg _)
  refine (continuousOn_heatSemigroupExt (T := T) hε hc hb).congr fun p hp => ?_
  exact (sext_fderiv_second hε hu₀ hp.2.1 p.1).2.2 e e'

end Semigroup

/-! ### The Duhamel part -/

section DuhamelPart

variable {n : ℕ} {ε : ℝ} {g : Eucl n × ℝ → ℝ} {M L : ℝ}

theorem duh_slice_zero (ε : ℝ) (g : Eucl n × ℝ → ℝ) :
    (fun y => heatDuhamelBounded ε g y 0) = fun _ => 0 :=
  funext fun y => by simp [heatDuhamelBounded]

theorem duhamel_diff (hε : 0 < ε) (hg : IsDuhamelForcing g M L) {t : ℝ} (ht : 0 ≤ t)
    (x : Eucl n) :
    DifferentiableAt ℝ (fun y => heatDuhamelBounded ε g y t) x ∧
      (∀ e, fderiv ℝ (fun y => heatDuhamelBounded ε g y t) x e =
        heatDuhamelBounded ε (dirDeriv g e) x t) ∧
      ‖fderiv ℝ (fun y => heatDuhamelBounded ε g y t) x‖ ≤
        2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [duh_slice_zero]
    refine ⟨differentiableAt_const _, fun e => by simp [heatDuhamelBounded], by simp⟩
  · exact ⟨(hasFDerivAt_heatDuhamelBounded hε hg.cont hg.bound x h).differentiableAt,
      hasFDerivAt_heatDuhamelBounded_forcing hε hg x h, norm_fderiv_heatDuhamelBounded_le hε hg x h⟩

theorem duhamel_diff2 (hε : 0 < ε) (hg : IsDuhamelForcing g M L) {t : ℝ} (ht : 0 ≤ t)
    (x : Eucl n) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y t)) x ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y t)) x‖ ≤
        2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [duh_slice_zero]
    have h0 : fderiv ℝ (fun _ : Eucl n => (0 : ℝ)) = fun _ => 0 := by
      funext y; exact fderiv_const_apply _
    rw [h0]
    refine ⟨differentiableAt_const _, ?_⟩
    simp
  · refine ⟨?_, norm_fderiv_fderiv_heatDuhamelBounded_le hε hg x h⟩
    exact ((contDiff_two_heatDuhamelBounded hε hg h).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x

theorem continuousOn_duh_dx1 (hε : 0 < ε) (hg : IsDuhamelForcing g M L) :
    ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => heatDuhamelBounded ε g y p.2) p.1)
      (univ ×ˢ Ici 0) := by
  refine continuousOn_clm_apply.mpr fun e => ?_
  refine (continuousOn_heatDuhamelBounded hε (hg.dir_cont e) (fun p => hg.dir_bound e p)).congr
    fun p hp => ?_
  exact (duhamel_diff hε hg hp.2 p.1).2.1 e

theorem continuousOn_duh_dx2 (hε : 0 < ε) (hg : IsDuhamelForcing g M L) :
    ContinuousOn (fun p : Eucl n × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y p.2)) p.1) (univ ×ˢ Ici 0) := by
  rintro ⟨x₀, t₀⟩ hp
  have ht₀ : 0 ≤ t₀ := hp.2
  rcases ht₀.eq_or_lt with h | h
  · subst h
    have hval : fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y 0)) x₀ = 0 := by
      rw [duh_slice_zero]
      have h0 : fderiv ℝ (fun _ : Eucl n => (0 : ℝ)) = fun _ => 0 := by
        funext y; exact fderiv_const_apply _
      rw [h0]
      exact fderiv_const_apply _
    show ContinuousWithinAt _ _ _
    unfold ContinuousWithinAt
    simp only [hval]
    refine squeeze_zero_norm' (a := fun p : Eucl n × ℝ => 2 * 2 ^ ((n : ℝ) / 2) * √(p.2 / ε) * L)
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (duhamel_diff2 hε hg hp.2 p.1).2
    · have hc : Continuous (fun p : Eucl n × ℝ => 2 * 2 ^ ((n : ℝ) / 2) * √(p.2 / ε) * L) :=
        (continuous_const.mul (continuous_snd.div_const ε).sqrt).mul continuous_const
      have := hc.tendsto (x₀, (0 : ℝ))
      simp only [zero_div, Real.sqrt_zero, mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  · have hopen : ContinuousOn (fun p : Eucl n × ℝ =>
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y p.2)) p.1) (univ ×ˢ Ioi 0) :=
      continuousOn_clm_apply.mpr fun e' => continuousOn_clm_apply.mpr fun e =>
        continuousOn_fderiv_fderiv_apply_heatDuhamelBounded hε hg e e'
    exact (hopen.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show (x₀, t₀) ∈ (univ : Set (Eucl n)) ×ˢ Ioi (0 : ℝ) from ⟨trivial, h⟩))).continuousWithinAt

end DuhamelPart

/-! ### The jets of the Duhamel image -/

section Total

variable {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} {g : Eucl n × ℝ → ℝ} {M L : ℝ}

theorem total_dx1 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    dx1 (heatSemigroupDuhamel ε u₀ g) x t =
      fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t)) x +
        fderiv ℝ (fun y => heatDuhamelBounded ε g y t) x :=
  fderiv_fun_add (sext_fderiv hε (hu₀.contDiff.of_le (by norm_num)) hu₀.bound0 hu₀.bound1 ht x).1
    (duhamel_diff hε hg ht x).1

theorem total_dx2 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    dx2 (heatSemigroupDuhamel ε u₀ g) x t =
      fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t))) x +
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε g y t)) x := by
  have h1 : fderiv ℝ (fun y => heatSemigroupDuhamel ε u₀ g (y, t)) =
      fun y => fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t)) y +
        fderiv ℝ (fun y => heatDuhamelBounded ε g y t) y :=
    funext fun y => total_dx1 hε hu₀ hg ht y
  unfold dx2
  rw [h1]
  exact fderiv_fun_add (sext_fderiv_second hε hu₀ ht x).1 (duhamel_diff2 hε hg ht x).1

theorem total_diff1 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    DifferentiableAt ℝ (fun y => heatSemigroupDuhamel ε u₀ g (y, t)) x :=
  (sext_fderiv hε (hu₀.contDiff.of_le (by norm_num)) hu₀.bound0 hu₀.bound1 ht x).1.add
    (duhamel_diff hε hg ht x).1

theorem total_diff2 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => heatSemigroupDuhamel ε u₀ g (y, t))) x := by
  have h1 : fderiv ℝ (fun y => heatSemigroupDuhamel ε u₀ g (y, t)) =
      fun y => fderiv ℝ (fun y => heatSemigroupExt ε u₀ (y, t)) y +
        fderiv ℝ (fun y => heatDuhamelBounded ε g y t) y :=
    funext fun y => total_dx1 hε hu₀ hg ht y
  rw [h1]
  exact (sext_fderiv_second hε hu₀ ht x).1.add (duhamel_diff2 hε hg ht x).1

theorem total_bound0 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    ‖heatSemigroupDuhamel ε u₀ g (x, t)‖ ≤ A0 + t * M := by
  have h1 : ‖heatSemigroupExt ε u₀ (x, t)‖ ≤ A0 := by
    rcases ht.eq_or_lt with h | h
    · subst h
      simpa [heatSemigroupExt] using hu₀.bound0 x
    · rw [heatSemigroupExt_of_pos ε u₀ x h]
      exact heatCauchy_norm_le hu₀.contDiff.continuous hu₀.bound0 x (mul_pos hε h)
  have h2 := norm_heatDuhamelBounded_le hε hg.cont hg.bound x ht
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem total_bound1 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    ‖dx1 (heatSemigroupDuhamel ε u₀ g) x t‖ ≤ A1 + 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * M := by
  rw [total_dx1 hε hu₀ hg ht x]
  exact (norm_add_le _ _).trans (add_le_add
    (sext_fderiv hε (hu₀.contDiff.of_le (by norm_num)) hu₀.bound0 hu₀.bound1 ht x).2.2
    (duhamel_diff hε hg ht x).2.2)

theorem total_bound2 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2) (hg : IsDuhamelForcing g M L)
    {t : ℝ} (ht : 0 ≤ t) (x : Eucl n) :
    ‖dx2 (heatSemigroupDuhamel ε u₀ g) x t‖ ≤ A2 + 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * L := by
  rw [total_dx2 hε hu₀ hg ht x]
  exact (norm_add_le _ _).trans (add_le_add (sext_fderiv_second hε hu₀ ht x).2.1
    (duhamel_diff2 hε hg ht x).2)

theorem total_continuousOn0 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2)
    (hg : IsDuhamelForcing g M L) (T : ℝ) :
    ContinuousOn (heatSemigroupDuhamel ε u₀ g) (univ ×ˢ Icc 0 T) :=
  (continuousOn_heatSemigroupExt hε hu₀.contDiff.continuous hu₀.bound0).add
    ((continuousOn_heatDuhamelBounded hε hg.cont hg.bound).mono
      (prod_mono subset_rfl Icc_subset_Ici_self))

theorem total_continuousOn1 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2)
    (hg : IsDuhamelForcing g M L) (T : ℝ) :
    ContinuousOn (fun p : Eucl n × ℝ => dx1 (heatSemigroupDuhamel ε u₀ g) p.1 p.2)
      (univ ×ˢ Icc 0 T) :=
  ((continuousOn_sext_dx1 hε hu₀ T).add ((continuousOn_duh_dx1 hε hg).mono
    (prod_mono subset_rfl Icc_subset_Ici_self))).congr fun p hp =>
      total_dx1 hε hu₀ hg hp.2.1 p.1

theorem total_continuousOn2 (hε : 0 < ε) (hu₀ : InitialDatum u₀ A0 A1 A2)
    (hg : IsDuhamelForcing g M L) (T : ℝ) :
    ContinuousOn (fun p : Eucl n × ℝ => dx2 (heatSemigroupDuhamel ε u₀ g) p.1 p.2)
      (univ ×ˢ Icc 0 T) :=
  ((continuousOn_sext_dx2 hε hu₀ T).add ((continuousOn_duh_dx2 hε hg).mono
    (prod_mono subset_rfl Icc_subset_Ici_self))).congr fun p hp =>
      total_dx2 hε hu₀ hg hp.2.1 p.1

end Total

/-! ### The linearity of the Duhamel integral -/

section Linear

variable {n : ℕ} {ε : ℝ}

theorem heatCauchy_sub_fun {f g : Eucl n → ℝ} (hf : Continuous f) (hg : Continuous g) {Mf Mg : ℝ}
    (hMf : ∀ y, ‖f y‖ ≤ Mf) (hMg : ∀ y, ‖g y‖ ≤ Mg) (x : Eucl n) {s : ℝ} (hs : 0 < s) :
    heatCauchy (fun y => f y - g y) x s = heatCauchy f x s - heatCauchy g x s := by
  unfold heatCauchy
  simp only [mul_sub]
  refine integral_sub ?_ ?_
  · exact (integrable_heatKernel_sub hs x).bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall hMf) |>.congr (Eventually.of_forall fun y => mul_comm _ _)
  · exact (integrable_heatKernel_sub hs x).bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall hMg) |>.congr (Eventually.of_forall fun y => mul_comm _ _)

theorem heatDuhamelBounded_sub {f₁ f₂ : Eucl n × ℝ → ℝ} {M₁ L₁ M₂ L₂ : ℝ}
    (hε : 0 < ε) (h₁ : IsDuhamelForcing f₁ M₁ L₁) (h₂ : IsDuhamelForcing f₂ M₂ L₂)
    (x : Eucl n) {t : ℝ} (ht : 0 ≤ t) :
    heatDuhamelBounded ε (fun p => f₁ p - f₂ p) x t =
      heatDuhamelBounded ε f₁ x t - heatDuhamelBounded ε f₂ x t := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp [heatDuhamelBounded]
  unfold heatDuhamelBounded
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_duhamel_integrand hε h₁.cont h₁.bound x h)
    (intervalIntegrable_duhamel_integrand hε h₂.cont h₂.bound x h)]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    have := (Set.countable_singleton t).ae_notMem volume
    filter_upwards [this] with s hs using hs
  filter_upwards [hne] with s hs hmem
  rw [Set.uIoc_of_le h.le] at hmem
  have hst : 0 < ε * (t - s) := mul_pos hε (sub_pos.mpr (lt_of_le_of_ne hmem.2 hs))
  exact heatCauchy_sub_fun (h₁.cont.comp (continuous_id.prodMk continuous_const))
    (h₂.cont.comp (continuous_id.prodMk continuous_const)) (fun y => h₁.bound _)
    (fun y => h₂.bound _) x hst

theorem isDuhamelForcing_sub {f₁ f₂ : Eucl n × ℝ → ℝ} {M₁ L₁ M₂ L₂ M L : ℝ}
    (h₁ : IsDuhamelForcing f₁ M₁ L₁) (h₂ : IsDuhamelForcing f₂ M₂ L₂)
    (hM : ∀ p, ‖f₁ p - f₂ p‖ ≤ M)
    (hL : ∀ p : Eucl n × ℝ, ‖fderiv ℝ (fun y => f₁ (y, p.2)) p.1 -
      fderiv ℝ (fun y => f₂ (y, p.2)) p.1‖ ≤ L) :
    IsDuhamelForcing (fun p => f₁ p - f₂ p) M L := by
  have hfd : ∀ p : Eucl n × ℝ, fderiv ℝ (fun y => f₁ (y, p.2) - f₂ (y, p.2)) p.1 =
      fderiv ℝ (fun y => f₁ (y, p.2)) p.1 - fderiv ℝ (fun y => f₂ (y, p.2)) p.1 := fun p =>
    fderiv_fun_sub ((h₁.smooth p.2).differentiable (by norm_num) p.1)
      ((h₂.smooth p.2).differentiable (by norm_num) p.1)
  refine
    { cont := h₁.cont.sub h₂.cont
      bound := hM
      smooth := fun s => (h₁.smooth s).sub (h₂.smooth s)
      dcont := ?_
      dbound := fun p => ?_ }
  · simp only [hfd]
    exact h₁.dcont.sub h₂.dcont
  · simp only [hfd]
    exact hL p

end Linear

/-! ### The time of existence and the constants -/

/-- `K = 1 + C₀ + (C₁ + C₂)(A₂ + 1)`, a common bound for the constants in the estimates. -/
def localConst (A2 C0 C1 C2 : ℝ) : ℝ := 1 + C0 + (C1 + C2) * (A2 + 1)

/-- The time of existence: `τ = min (1/(2K)) (ε / (4 c₁ K)²)` with `c₁ = 2^{n/2}`. It depends
only on `n`, `ε`, `A₂` and the bounds `C₀, C₁, C₂` of `H` and its first two derivatives on
`ℝⁿ × B(0, A₁ + 1)`. -/
def localTime (n : ℕ) (ε A2 C0 C1 C2 : ℝ) : ℝ :=
  min (1 / (2 * localConst A2 C0 C1 C2))
    (ε / (4 * 2 ^ ((n : ℝ) / 2) * localConst A2 C0 C1 C2) ^ 2)

theorem one_le_localConst {A2 C0 C1 C2 : ℝ} (hA2 : 0 ≤ A2) (h0 : 0 ≤ C0) (h1 : 0 ≤ C1)
    (h2 : 0 ≤ C2) : 1 ≤ localConst A2 C0 C1 C2 := by
  unfold localConst
  nlinarith [mul_nonneg (add_nonneg h1 h2) (by linarith : (0 : ℝ) ≤ A2 + 1)]

theorem localTime_pos {n : ℕ} {ε A2 C0 C1 C2 : ℝ} (hε : 0 < ε)
    (hK : 1 ≤ localConst A2 C0 C1 C2) : 0 < localTime n ε A2 C0 C1 C2 := by
  have hK0 : 0 < localConst A2 C0 C1 C2 := by linarith
  unfold localTime
  exact lt_min (by positivity) (by positivity)

theorem theta_le_of_le_localTime {n : ℕ} {ε A2 C0 C1 C2 t : ℝ} (hε : 0 < ε)
    (hK : 1 ≤ localConst A2 C0 C1 C2) (ht0 : 0 ≤ t) (ht : t ≤ localTime n ε A2 C0 C1 C2) :
    2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) ≤ 1 / (2 * localConst A2 C0 C1 C2) := by
  set K := localConst A2 C0 C1 C2 with hKdef
  have hK0 : 0 < K := by linarith
  set c : ℝ := 2 ^ ((n : ℝ) / 2) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by positivity)
  have hc0 : 0 < c := by linarith
  have h1 : t ≤ ε / (4 * c * K) ^ 2 := ht.trans (min_le_right _ _)
  have h2 : t / ε ≤ (1 / (4 * c * K)) ^ 2 := by
    rw [div_le_iff₀ hε]
    calc t ≤ ε / (4 * c * K) ^ 2 := h1
      _ = (1 / (4 * c * K)) ^ 2 * ε := by field_simp
  have h3 : √(t / ε) ≤ 1 / (4 * c * K) := by
    calc √(t / ε) ≤ √((1 / (4 * c * K)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 1 / (4 * c * K) := Real.sqrt_sq (by positivity)
  calc 2 * c * √(t / ε) ≤ 2 * c * (1 / (4 * c * K)) := by gcongr
    _ = 1 / (2 * K) := by
      first
        | (field_simp; ring)
        | field_simp

/-- The hypotheses of the local existence theorem: `ε > 0`, the initial datum, the Hamiltonian
with its bounds on `ℝⁿ × B(0, A₁ + 1)`, and `τ` the time of existence. -/
structure LocalHyp {n : ℕ} (ε : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ)
    (A0 A1 A2 C0 C1 C2 τ : ℝ) : Prop where
  hε : 0 < ε
  datum : InitialDatum u₀ A0 A1 A2
  hamC : ContDiff ℝ 2 (hamF H)
  hamB : HamBounds H (A1 + 1) C0 C1 C2
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  C2_nonneg : 0 ≤ C2
  hτ : τ = localTime n ε A2 C0 C1 C2

section Iterate

variable {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem LocalHyp.K_ge (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    1 ≤ localConst A2 C0 C1 C2 :=
  one_le_localConst hL.datum.nonneg.2.2 hL.C0_nonneg hL.C1_nonneg hL.C2_nonneg

theorem LocalHyp.tau_pos (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) : 0 < τ := by
  rw [hL.hτ]; exact localTime_pos hL.hε hL.K_ge

theorem LocalHyp.theta_le (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ τ) : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) ≤ 1 / (2 * localConst A2 C0 C1 C2) :=
  theta_le_of_le_localTime hL.hε hL.K_ge ht0 (hL.hτ ▸ ht)

theorem LocalHyp.tau_le (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    τ ≤ 1 / (2 * localConst A2 C0 C1 C2) := by
  rw [hL.hτ]; exact min_le_left _ _

theorem LocalHyp.coeff_le (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {θ C : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / (2 * localConst A2 C0 C1 C2)) (hC0 : 0 ≤ C) (hC : C ≤ localConst A2 C0 C1 C2) :
    θ * C ≤ 1 / 2 := by
  have hK0 : 0 < localConst A2 C0 C1 C2 := by linarith [hL.K_ge]
  calc θ * C ≤ (1 / (2 * localConst A2 C0 C1 C2)) * localConst A2 C0 C1 C2 :=
        mul_le_mul hθ hC hC0 (by positivity)
    _ = 1 / 2 := by field_simp

theorem LocalHyp.C0_le_K (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    C0 ≤ localConst A2 C0 C1 C2 := by
  have := hL.datum.nonneg.2.2
  unfold localConst
  nlinarith [mul_nonneg (add_nonneg hL.C1_nonneg hL.C2_nonneg) (by linarith : (0 : ℝ) ≤ A2 + 1)]

theorem LocalHyp.C1B_le_K (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    C1 * (A2 + 1) ≤ localConst A2 C0 C1 C2 := by
  have := hL.datum.nonneg.2.2
  unfold localConst
  nlinarith [mul_nonneg hL.C2_nonneg (by linarith : (0 : ℝ) ≤ A2 + 1), hL.C0_nonneg]

theorem LocalHyp.C1_le_K (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    C1 ≤ localConst A2 C0 C1 C2 := by
  have := hL.datum.nonneg.2.2
  have h1 := hL.C1B_le_K
  nlinarith [hL.C1_nonneg]

theorem LocalHyp.C12B_le_K (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    C1 + C2 * (A2 + 1) ≤ localConst A2 C0 C1 C2 := by
  have := hL.datum.nonneg.2.2
  unfold localConst
  nlinarith [hL.C1_nonneg, hL.C0_nonneg, mul_nonneg hL.C1_nonneg this]

theorem LocalHyp.forcing (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) :
    IsDuhamelForcing (viscousForcing H s.2.1) C0 (C1 * (A2 + 1)) :=
  isDuhamelForcing_viscous hL.hamC hL.hamB (by linarith [hL.datum.nonneg.2.2])
    s.2.1.continuous s.2.2.continuous hs.hasQ (fun p => hs.boundP p.1 p.2)
    (fun p => hs.boundQ p.1 p.2)

/-- The image `S(t) u₀ + ∫₀ᵗ S(t - s) (-H(·, P(s))) ds`. -/
def phiFun (ε : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → ℝ :=
  heatSemigroupDuhamel ε u₀ (viscousForcing H s.2.1)

theorem LocalHyp.phi_bound0 (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖phiFun ε u₀ H s (x, t)‖ ≤ A0 + τ * C0 := by
  have h := total_bound0 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have : t * C0 ≤ τ * C0 := mul_le_mul_of_nonneg_right ht.2 hL.C0_nonneg
  exact h.trans (by linarith)

theorem LocalHyp.phi_bound1 (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖dx1 (phiFun ε u₀ H s) x t‖ ≤ A1 + 1 := by
  have h := total_bound1 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have hθ := hL.theta_le ht.1 ht.2
  have : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * C0 ≤ 1 / 2 :=
    hL.coeff_le (by positivity) hθ hL.C0_nonneg hL.C0_le_K
  exact h.trans (by linarith)

theorem LocalHyp.phi_bound2 (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖dx2 (phiFun ε u₀ H s) x t‖ ≤ A2 + 1 := by
  have h := total_bound2 hL.hε hL.datum (hL.forcing hs) ht.1 x
  have hθ := hL.theta_le ht.1 ht.2
  have : 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (C1 * (A2 + 1)) ≤ 1 / 2 :=
    hL.coeff_le (by positivity) hθ (mul_nonneg hL.C1_nonneg (by linarith [hL.datum.nonneg.2.2]))
      hL.C1B_le_K
  exact h.trans (by linarith)

/-- The clamped image, as a function on `ℝⁿ × ℝ`. -/
def newU (ε : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → ℝ := fun p => phiFun ε u₀ H s (p.1, clampTime τ p.2)

def newP (ε : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) := fun p => dx1 (phiFun ε u₀ H s) p.1 (clampTime τ p.2)

def newQ (ε : ℝ) (u₀ : Eucl n → ℝ) (H : Eucl n → Eucl n → ℝ) (τ : ℝ) (s : TripleSpace n) :
    Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) :=
  fun p => dx2 (phiFun ε u₀ H s) p.1 (clampTime τ p.2)

theorem continuous_clamp_comp {α : Type*} [TopologicalSpace α] {G : Eucl n × ℝ → α} {T : ℝ}
    (hT : 0 ≤ T) (hG : ContinuousOn G (univ ×ˢ Icc 0 T)) :
    Continuous (fun p : Eucl n × ℝ => G (p.1, clampTime T p.2)) :=
  hG.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
    (fun p => ⟨trivial, clampTime_mem hT p.2⟩)

theorem LocalHyp.newU_continuous (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) : Continuous (newU ε u₀ H τ s) :=
  continuous_clamp_comp hL.tau_pos.le (total_continuousOn0 hL.hε hL.datum (hL.forcing hs) τ)

theorem LocalHyp.newP_continuous (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) : Continuous (newP ε u₀ H τ s) :=
  continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx1 (phiFun ε u₀ H s) p.1 p.2)
    hL.tau_pos.le (total_continuousOn1 hL.hε hL.datum (hL.forcing hs) τ)

theorem LocalHyp.newQ_continuous (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) : Continuous (newQ ε u₀ H τ s) :=
  continuous_clamp_comp (G := fun p : Eucl n × ℝ => dx2 (phiFun ε u₀ H s) p.1 p.2)
    hL.tau_pos.le (total_continuousOn2 hL.hε hL.datum (hL.forcing hs) τ)

/-- The image triple. -/
def newTriple (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) (s : TripleSpace n)
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) : TripleSpace n :=
  (BoundedContinuousFunction.ofNormedAddCommGroup (newU ε u₀ H τ s) (hL.newU_continuous hs)
      (A0 + τ * C0) (fun p => hL.phi_bound0 hs (clampTime_mem hL.tau_pos.le p.2) p.1),
    BoundedContinuousFunction.ofNormedAddCommGroup (newP ε u₀ H τ s) (hL.newP_continuous hs)
      (A1 + 1) (fun p => hL.phi_bound1 hs (clampTime_mem hL.tau_pos.le p.2) p.1),
    BoundedContinuousFunction.ofNormedAddCommGroup (newQ ε u₀ H τ s) (hL.newQ_continuous hs)
      (A2 + 1) (fun p => hL.phi_bound2 hs (clampTime_mem hL.tau_pos.le p.2) p.1))

theorem clampTime_idem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime T (clampTime T t) = clampTime T t :=
  clampTime_of_mem (clampTime_mem hT t)

theorem LocalHyp.newTriple_mem (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) :
    InSpace τ (A1 + 1) (A2 + 1) (newTriple hL s hs) := by
  have hτ := hL.tau_pos.le
  refine
    { time_u := fun x t => ?_
      time_P := fun x t => ?_
      time_Q := fun x t => ?_
      hasP := fun x t => ?_
      hasQ := fun x t => ?_
      boundP := fun x t => ?_
      boundQ := fun x t => ?_ }
  · show newU ε u₀ H τ s (x, t) = newU ε u₀ H τ s (x, clampTime τ t)
    simp only [newU, clampTime_idem hτ]
  · show newP ε u₀ H τ s (x, t) = newP ε u₀ H τ s (x, clampTime τ t)
    simp only [newP, clampTime_idem hτ]
  · show newQ ε u₀ H τ s (x, t) = newQ ε u₀ H τ s (x, clampTime τ t)
    simp only [newQ, clampTime_idem hτ]
  · have h := (total_diff1 hL.hε hL.datum (hL.forcing hs) (clampTime_mem hτ t).1 x).hasFDerivAt
    exact h
  · have h := (total_diff2 hL.hε hL.datum (hL.forcing hs) (clampTime_mem hτ t).1 x).hasFDerivAt
    exact h
  · exact hL.phi_bound1 hs (clampTime_mem hτ t) x
  · exact hL.phi_bound2 hs (clampTime_mem hτ t) x

end Iterate

end PDEBase.Parabolic

end
