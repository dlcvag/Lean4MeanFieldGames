/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.HarmonicUnimodal.CauchyFourier

/-!
# Slit-circle geometry and the normalized nonvanishing derivative

Median-level choice on the circle and the nonvanishing of `f'(0)` after normalizing the
boundary data.
-/

noncomputable section

namespace PDEBase.Elliptic

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

lemma slitCircle_mem_slitPlane {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hz1 : z ≠ 1) :
    -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hn : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
    simpa [Complex.normSq_apply, sq] using hn
  have him0 : z.im = 0 := by simpa using him
  have hre_nonneg : 0 ≤ z.re := by simpa using hre
  have hsq : z.re ^ 2 = 1 := by simpa [him0] using hnorm
  have hre1 : z.re = 1 := by nlinarith
  exact hz1 (Complex.ext hre1 him0)

/-- Homeomorphism between the circle minus `1` and an open interval of angles. -/
def slitCircleHomeomorph :
    Ioo (0 : ℝ) (2 * Real.pi) ≃ₜ {z : ℂ // z ∈ sphere (0 : ℂ) 1 ∧ z ≠ 1} where
  toFun θ := ⟨Complex.exp ((θ : ℝ) * Complex.I), by
    refine ⟨?_, ?_⟩
    · simp [Complex.norm_exp_ofReal_mul_I]
    · intro h
      have hC : Circle.exp (θ : ℝ) = 1 := Circle.ext (by simpa [Circle.coe_exp] using h)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hC
      rcases le_or_gt n 0 with hn0 | hn1
      · have : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hn0) Real.two_pi_pos.le
        linarith [θ.2.1]
      · have hn_ge1 : (1 : ℝ) ≤ n := Int.cast_one_le_of_pos hn1
        have : 2 * Real.pi ≤ (n : ℝ) * (2 * Real.pi) :=
          le_mul_of_one_le_left Real.two_pi_pos.le hn_ge1
        linarith [θ.2.2]⟩
  invFun z := ⟨Complex.arg (-z.1) + Real.pi, by
    have hslit := slitCircle_mem_slitPlane z.2.1 z.2.2
    obtain ⟨hne_pi, _⟩ := Complex.mem_slitPlane_iff_arg.1 hslit
    have hmem := Complex.arg_mem_Ioc (-z.1)
    have hlt_pi : (-z.1).arg < Real.pi := lt_of_le_of_ne hmem.2 hne_pi
    exact ⟨by linarith [hmem.1], by linarith⟩⟩
  left_inv θ := by
    refine Subtype.ext ?_
    dsimp only
    have hexp : -Complex.exp ((θ : ℝ) * Complex.I) =
        Complex.exp (((θ : ℝ) - Real.pi : ℝ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    rw [hexp, Complex.arg_exp_mul_I]
    have hmem : (θ : ℝ) - Real.pi ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
    rw [(toIocMod_eq_self Real.two_pi_pos).2 hmem]
    ring
  right_inv z := by
    refine Subtype.ext ?_
    dsimp only
    have hnorm : ‖-z.1‖ = 1 := by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 z.2.1
    have h1 := Complex.norm_mul_exp_arg_mul_I (-z.1)
    rw [hnorm, Complex.ofReal_one, one_mul] at h1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h1]
    ring
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.add ?_ continuous_const) _
    rw [continuous_iff_continuousAt]
    intro z
    have hneg : Continuous fun w : {w : ℂ // w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1} => -(w : ℂ) :=
      continuous_subtype_val.neg
    exact (Complex.continuousAt_arg (slitCircle_mem_slitPlane z.2.1 z.2.2)).comp
      (f := fun w : {w : ℂ // w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1} => -(w : ℂ)) hneg.continuousAt

/-- Length of the set of angles where `u` on the circle exceeds the level `c`. -/
def circleLengthGt (u : ℂ → ℝ) (c : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), if c < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0

/-- Length of the set of angles where `u` on the circle is below the level `c`. -/
def circleLengthLt (u : ℂ → ℝ) (c : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), if u (Complex.exp (θ * Complex.I)) < c then (1 : ℝ) else 0

lemma circleLength_integrable_gt (u : ℂ → ℝ) (hu : ContinuousOn u (sphere (0 : ℂ) 1))
    (c : ℝ) :
    IntervalIntegrable (fun θ : ℝ => if c < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0)
      volume 0 (2 * Real.pi) := by
  have hc : Continuous fun θ : ℝ => u (Complex.exp (θ * Complex.I)) :=
    hu.comp_continuous (by fun_prop) fun θ => by simp [Complex.norm_exp_ofReal_mul_I]
  have hm : AEStronglyMeasurable
      (fun θ : ℝ => if c < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0)
      (volume.restrict (Ι 0 (2 * Real.pi))) :=
    (Measurable.ite (measurableSet_lt measurable_const hc.measurable)
      measurable_const measurable_const).aestronglyMeasurable
  refine (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi)
    (c := (1 : ℝ))).mono_fun hm (Eventually.of_forall fun θ => ?_)
  by_cases h : c < u (Complex.exp (θ * Complex.I)) <;> simp [h]

lemma circleLength_integrable_lt (u : ℂ → ℝ) (hu : ContinuousOn u (sphere (0 : ℂ) 1))
    (c : ℝ) :
    IntervalIntegrable (fun θ : ℝ => if u (Complex.exp (θ * Complex.I)) < c then (1 : ℝ) else 0)
      volume 0 (2 * Real.pi) := by
  simpa [neg_lt_neg_iff] using circleLength_integrable_gt (-u) hu.neg (-c)

lemma circleLength_add_le (u : ℂ → ℝ) (hu : ContinuousOn u (sphere (0 : ℂ) 1)) (c : ℝ) :
    circleLengthGt u c + circleLengthLt u c ≤ 2 * Real.pi := by
  rw [circleLengthGt, circleLengthLt,
    ← intervalIntegral.integral_add (circleLength_integrable_gt u hu c)
      (circleLength_integrable_lt u hu c)]
  have hconst : ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    simp
  refine le_trans ?_ hconst.le
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((circleLength_integrable_gt u hu c).add (circleLength_integrable_lt u hu c))
    (intervalIntegrable_const (c := (1 : ℝ))) fun θ _ => ?_
  by_cases h1 : c < u (Complex.exp (θ * Complex.I)) <;>
    by_cases h2 : u (Complex.exp (θ * Complex.I)) < c
  · exfalso; linarith
  · simp [h1, not_lt.2 h1.le]
  · simp [h1, h2]
  · simp [h1, h2]

lemma exists_median_level_sphere {u : ℂ → ℝ} (hu : ContinuousOn u (sphere (0 : ℂ) 1)) :
    ∃ c₀ : ℝ, circleLengthGt u c₀ ≤ Real.pi ∧ circleLengthLt u c₀ ≤ Real.pi := by
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨p, -, hp_min⟩ := hcomp.exists_isMinOn hne hu
  obtain ⟨q, -, hq_max⟩ := hcomp.exists_isMaxOn hne hu
  let m : ℝ := u p
  let M : ℝ := u q
  let S : Set ℝ := {c : ℝ | Real.pi ≤ circleLengthGt u c}
  have hS_ne : S.Nonempty := by
    refine ⟨m - 1, ?_⟩
    have heq : circleLengthGt u (m - 1) = 2 * Real.pi := by
      have h1 : ∀ θ ∈ [[0, 2 * Real.pi]],
          (if m - 1 < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0) = 1 :=
        fun θ _ => by
          have hlt : m - 1 < u (Complex.exp (θ * Complex.I)) := lt_of_lt_of_le (by linarith)
            (hp_min (by simp [Complex.norm_exp_ofReal_mul_I]))
          simp [hlt]
      calc circleLengthGt u (m - 1) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
            intervalIntegral.integral_congr h1
        _ = 2 * Real.pi := by simp
    change Real.pi ≤ circleLengthGt u (m - 1); linarith [heq, Real.pi_pos]
  have hS_bdd : BddAbove S := by
    refine ⟨M, fun c hc => ?_⟩
    by_contra hM
    have hc_gt : M < c := lt_of_not_ge hM
    have heq0 : circleLengthGt u c = 0 := by
      have h0 : ∀ θ ∈ [[0, 2 * Real.pi]],
          (if c < u (Complex.exp (θ * Complex.I)) then (1 : ℝ) else 0) = 0 :=
        fun θ _ => by
          have hle : u (Complex.exp (θ * Complex.I)) ≤ c :=
            (hq_max (by simp [Complex.norm_exp_ofReal_mul_I])).trans hc_gt.le
          simp [not_lt.2 hle]
      calc circleLengthGt u c = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
            intervalIntegral.integral_congr h0
        _ = 0 := by simp
    change Real.pi ≤ circleLengthGt u c at hc; linarith [heq0, Real.pi_pos]
  let c₀ : ℝ := sSup S
  refine ⟨c₀, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => circleLengthGt u (c₀ + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (circleLengthGt u c₀)) := by
      simp only [circleLengthGt, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (circleLength_integrable_gt u hu _).1.aestronglyMeasurable)
        ((intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi)
          (c := (1 : ℝ))).1)
        (fun n => Eventually.of_forall fun θ => by split_ifs <;> norm_num)
        (Eventually.of_forall fun θ => ?_)
      by_cases hc : c₀ < u (Complex.exp (θ * Complex.I))
      · rw [ite_eq_left_iff.2 fun h => False.elim (h hc)]
        have hpos : 0 < u (Complex.exp (θ * Complex.I)) - c₀ := sub_pos.2 hc
        have hsmall : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsmall.eventually (gt_mem_nhds hpos)] with n hn
        exact (ite_eq_left_iff.2 fun h => False.elim (h (by linarith))).symm
      · rw [ite_eq_right_iff.2 fun h => False.elim (hc h)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        refine (ite_eq_right_iff.2 fun h => False.elim ?_).symm
        linarith [not_lt.1 hc, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    refine le_of_tendsto' hlim fun n => ?_
    have hnot : c₀ + 1 / ((n : ℝ) + 1) ∉ S := fun hmem =>
      not_lt_of_ge (le_csSup hS_bdd hmem)
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact (lt_of_not_ge hnot).le
  · have hlim : Tendsto (fun n : ℕ => circleLengthLt u (c₀ - 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (circleLengthLt u c₀)) := by
      simp only [circleLengthLt, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (circleLength_integrable_lt u hu _).1.aestronglyMeasurable)
        ((intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi)
          (c := (1 : ℝ))).1)
        (fun n => Eventually.of_forall fun θ => by split_ifs <;> norm_num)
        (Eventually.of_forall fun θ => ?_)
      by_cases hc : u (Complex.exp (θ * Complex.I)) < c₀
      · rw [ite_eq_left_iff.2 fun h => False.elim (h hc)]
        have hpos : 0 < c₀ - u (Complex.exp (θ * Complex.I)) := sub_pos.2 hc
        have hsmall : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsmall.eventually (gt_mem_nhds hpos)] with n hn
        exact (ite_eq_left_iff.2 fun h => False.elim (h (by linarith))).symm
      · rw [ite_eq_right_iff.2 fun h => False.elim (hc h)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        refine (ite_eq_right_iff.2 fun h => False.elim ?_).symm
        linarith [not_lt.1 hc, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    refine le_of_tendsto' hlim fun n => ?_
    have hlt_c0 : c₀ - 1 / ((n : ℝ) + 1) < c₀ := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨d, hdS, hbd⟩ := exists_lt_of_lt_csSup hS_ne hlt_c0
    have hd_lt : circleLengthLt u d ≤ Real.pi := by
      have := circleLength_add_le u hu d
      have hd_gt : Real.pi ≤ circleLengthGt u d := hdS
      linarith
    have hmono_lt : circleLengthLt u (c₀ - 1 / ((n : ℝ) + 1)) ≤ circleLengthLt u d := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (circleLength_integrable_lt u hu _) (circleLength_integrable_lt u hu _) fun θ _ => ?_
      by_cases h1 : u (Complex.exp (θ * Complex.I)) < c₀ - 1 / ((n : ℝ) + 1)
      · rw [ite_eq_left_iff.2 (fun h => False.elim (h h1)),
          ite_eq_left_iff.2 (fun h => False.elim (h (h1.trans hbd)))]
      · rw [ite_eq_right_iff.2 (fun h => False.elim (h1 h))]
        by_cases h2 : u (Complex.exp (θ * Complex.I)) < d
        · rw [ite_eq_left_iff.2 (fun h => False.elim (h h2))]; norm_num
        · rw [ite_eq_right_iff.2 (fun h => False.elim (h2 h))]
    exact hmono_lt.trans hd_lt

lemma open_preconnected_Ioo_eq {A : Set ℝ} (hAo : IsOpen A) (hAp : IsPreconnected A)
    (hAne : A.Nonempty) (hAsub : A ⊆ Ioo 0 (2 * Real.pi)) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 2 * Real.pi ∧ A = Ioo α β := by
  let α : ℝ := sInf A
  let β : ℝ := sSup A
  have hAb_lo : BddBelow A := ⟨0, fun x hx => (hAsub hx).1.le⟩
  have hAb_hi : BddAbove A := ⟨2 * Real.pi, fun x hx => (hAsub hx).2.le⟩
  have h0α : 0 ≤ α := le_csInf hAne fun x hx => (hAsub hx).1.le
  have hβ2π : β ≤ 2 * Real.pi := csSup_le hAne fun x hx => (hAsub hx).2.le
  have hsub_Ioo : A ⊆ Ioo α β := fun a ha => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hAo a ha
    have hm : a - δ / 2 ∈ A := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hp : a + δ / 2 ∈ A := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hAb_lo hm) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hAb_hi hp)⟩
  have ⟨a₀, ha₀⟩ := hAne
  have hαβ : α < β := (hsub_Ioo ha₀).1.trans (hsub_Ioo ha₀).2
  have hord : A.OrdConnected := IsPreconnected.ordConnected hAp
  have hIoo_sub : Ioo α β ⊆ A := fun t ⟨hαt, htβ⟩ => by
    obtain ⟨a₁, ha₁, ha₁t⟩ := (csInf_lt_iff hAb_lo hAne).1 hαt
    obtain ⟨a₂, ha₂, hta₂⟩ := (lt_csSup_iff hAb_hi hAne).1 htβ
    exact hord.out ha₁ ha₂ ⟨ha₁t.le, hta₂.le⟩
  exact ⟨α, β, h0α, hαβ, hβ2π, subset_antisymm hsub_Ioo hIoo_sub⟩

lemma intervalIntegral_indicator_Ioo_length {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (h2π : β ≤ 2 * Real.pi)
    (heq1 : ∀ θ ∈ Ioo α β, g θ = 1)
    (heq0 : ∀ θ ∈ Icc 0 (2 * Real.pi), θ ∉ Ioo α β → g θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = β - α := by
  have hg0α : IntervalIntegrable g volume 0 α :=
    hg.mono_set (by
      rw [uIcc_of_le h0, uIcc_of_le Real.two_pi_pos.le]
      exact Icc_subset_Icc_right (hαβ.le.trans h2π))
  have hgαβ : IntervalIntegrable g volume α β :=
    hg.mono_set (by
      rw [uIcc_of_le hαβ.le, uIcc_of_le Real.two_pi_pos.le]
      exact Icc_subset_Icc h0 h2π)
  have hgβ2π : IntervalIntegrable g volume β (2 * Real.pi) :=
    hg.mono_set (by
      rw [uIcc_of_le h2π, uIcc_of_le Real.two_pi_pos.le]
      exact Icc_subset_Icc_left (h0.trans hαβ.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals hg0α (hgαβ.trans hgβ2π),
    ← intervalIntegral.integral_add_adjacent_intervals hgαβ hgβ2π]
  have i1 : ∫ θ in (0 : ℝ)..α, g θ = 0 := calc
    ∫ θ in (0 : ℝ)..α, g θ = ∫ _ : ℝ in (0 : ℝ)..α, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ => heq0 θ ?_ ?_
      · rw [uIcc_of_le h0] at hθ; exact ⟨hθ.1, hθ.2.trans (hαβ.le.trans h2π)⟩
      · rw [uIcc_of_le h0] at hθ; exact fun ⟨h1, _⟩ => not_lt.2 hθ.2 h1
    _ = 0 := by simp
  have i2 : ∫ θ in α..β, g θ = β - α := by
    rw [intervalIntegral.integral_of_le hαβ.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo heq1]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hαβ.le]
    simp
  have i3 : ∫ θ in β..(2 * Real.pi), g θ = 0 := calc
    ∫ θ in β..(2 * Real.pi), g θ = ∫ _ : ℝ in β..(2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ => heq0 θ ?_ ?_
      · rw [uIcc_of_le h2π] at hθ; exact ⟨(h0.trans hαβ.le).trans hθ.1, hθ.2⟩
      · rw [uIcc_of_le h2π] at hθ; exact fun ⟨_, h2⟩ => not_lt.2 hθ.1 h2
    _ = 0 := by simp
  rw [i1, i2, i3, zero_add, add_zero]

lemma Ioo_eq_endpoints {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (heq : Ioo a b = Ioo c d) : a = c ∧ b = d := by
  have hle_left {x y z w : ℝ} (hxy : x < y) (hsub : Ioo x y ⊆ Ioo z w) : z ≤ x := by
    by_contra hlt
    have hxz : x < z := lt_of_not_ge hlt
    have hltm : x < min y z := lt_min hxy hxz
    have hm1 : x < (x + min y z) / 2 := (lt_div_iff₀ two_pos).2 (by linarith [hltm])
    have hm2 : (x + min y z) / 2 < min y z := (div_lt_iff₀ two_pos).2 (by linarith [hltm])
    have hm_mem : (x + min y z) / 2 ∈ Ioo x y :=
      ⟨hm1, lt_of_lt_of_le hm2 (min_le_left y z)⟩
    have hm_cd := hsub hm_mem
    have hle := min_le_right y z
    linarith [hm_cd.1, hm2, hle]
  have hle_right {x y z w : ℝ} (hxy : x < y) (hsub : Ioo x y ⊆ Ioo z w) : y ≤ w := by
    by_contra hlt
    have hwy : w < y := lt_of_not_ge hlt
    have hltm : max x w < y := max_lt hxy hwy
    have hm1 : max x w < (max x w + y) / 2 := (lt_div_iff₀ two_pos).2 (by linarith [hltm])
    have hm2 : (max x w + y) / 2 < y := (div_lt_iff₀ two_pos).2 (by linarith [hltm])
    have hm_mem : (max x w + y) / 2 ∈ Ioo x y :=
      ⟨lt_of_le_of_lt (le_max_left x w) hm1, hm2⟩
    have hm_cd := hsub hm_mem
    have hle := le_max_right x w
    linarith [hm_cd.2, hm1, hle]
  exact ⟨le_antisymm (hle_left hcd heq.symm.subset) (hle_left hab heq.subset),
    le_antisymm (hle_right hab heq.subset) (hle_right hcd heq.symm.subset)⟩

lemma open_preimage_Ioo_of_sphere {u : ℂ → ℝ} (hu_sph : ContinuousOn u (sphere (0 : ℂ) 1))
    (hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1)) {c₀ : ℝ} (hu1 : u 1 = c₀)
    (hSpos : ({z ∈ sphere (0 : ℂ) 1 | c₀ < u z}).Nonempty) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 2 * Real.pi ∧
      {θ ∈ Ioo 0 (2 * Real.pi) | c₀ < u (Complex.exp (θ * Complex.I))} = Ioo α β := by
  have hH_cont : Continuous fun θ : ℝ => u (Complex.exp (θ * Complex.I)) :=
    hu_sph.comp_continuous (by fun_prop) fun θ => by simp [Complex.norm_exp_ofReal_mul_I]
  let A_pos : Set ℝ := {θ ∈ Ioo 0 (2 * Real.pi) | c₀ < u (Complex.exp (θ * Complex.I))}
  have hApos_o : IsOpen A_pos := isOpen_Ioo.inter (isOpen_lt continuous_const hH_cont)
  have hApos_p : IsPreconnected A_pos := by
    have himg : (fun z : {w : ℂ // w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1} =>
        (slitCircleHomeomorph.symm z : ℝ)) ''
        {z | (z : ℂ) ∈ {w ∈ sphere (0 : ℂ) 1 | c₀ < u w}} = A_pos := by
      ext θ
      constructor
      · rintro ⟨⟨w, hw, hw1⟩, hcw, rfl⟩
        have hθ_mem := (slitCircleHomeomorph.symm ⟨w, hw, hw1⟩).2
        have hweq : Complex.exp
            (((slitCircleHomeomorph.symm ⟨w, hw, hw1⟩ : Ioo (0 : ℝ) (2 * Real.pi)) : ℝ) *
              Complex.I) = w := by
          have h := congrArg Subtype.val (slitCircleHomeomorph.apply_symm_apply ⟨w, hw, hw1⟩)
          dsimp only [slitCircleHomeomorph] at h; exact h
        refine ⟨hθ_mem, ?_⟩
        rw [hweq]; exact hcw.2
      · rintro ⟨hθ, hcu⟩
        refine ⟨slitCircleHomeomorph ⟨θ, hθ⟩, ⟨(slitCircleHomeomorph ⟨θ, hθ⟩).2.1, ?_⟩, ?_⟩
        · simpa [slitCircleHomeomorph] using hcu
        · exact congrArg Subtype.val (slitCircleHomeomorph.symm_apply_apply ⟨θ, hθ⟩)
    have hpre_sub : IsPreconnected {z : {w : ℂ // w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1} |
        (z : ℂ) ∈ {w ∈ sphere (0 : ℂ) 1 | c₀ < u w}} := by
      have hinj : Subtype.val '' {z : {w : ℂ // w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1} |
          (z : ℂ) ∈ {w ∈ sphere (0 : ℂ) 1 | c₀ < u w}} =
          {w ∈ sphere (0 : ℂ) 1 | c₀ < u w} := by
        ext w
        constructor
        · rintro ⟨⟨w, _, _⟩, hcw, rfl⟩; exact hcw
        · intro hcw
          have hw1 : w ≠ 1 := by rintro rfl; exact lt_irrefl c₀ (hu1 ▸ hcw.2)
          exact ⟨⟨w, hcw.1, hw1⟩, hcw, rfl⟩
      rw [← Topology.IsEmbedding.subtypeVal.isPreconnected_image, hinj]
      exact hu_uni.isPreconnected_superlevel c₀
    rw [← himg]
    exact hpre_sub.image _
      (continuous_subtype_val.comp slitCircleHomeomorph.symm.continuous).continuousOn
  have hApos_ne : A_pos.Nonempty := by
    obtain ⟨w, hwS, hcw⟩ := hSpos
    have hw1 : w ≠ 1 := by rintro rfl; exact lt_irrefl c₀ (hu1 ▸ hcw)
    let θ := slitCircleHomeomorph.symm ⟨w, hwS, hw1⟩
    have hweq : Complex.exp ((θ : ℝ) * Complex.I) = w := by
      have h := congrArg Subtype.val (slitCircleHomeomorph.apply_symm_apply ⟨w, hwS, hw1⟩)
      dsimp only [slitCircleHomeomorph] at h; exact h
    exact ⟨(θ : ℝ), θ.2, by rw [hweq]; exact hcw⟩
  exact open_preconnected_Ioo_eq hApos_o hApos_p hApos_ne (fun _ h => h.1)

lemma deriv_zero_ne_zero_of_normalized {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))
    (hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)
    (hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1))
    {c₀ : ℝ} (hu1 : u 1 = c₀)
    (hLgt : circleLengthGt u c₀ ≤ Real.pi)
    (hLlt : circleLengthLt u c₀ ≤ Real.pi)
    (hSpos_ne : ({z ∈ sphere (0 : ℂ) 1 | c₀ < u z}).Nonempty)
    (horder : ({z ∈ sphere (0 : ℂ) 1 | u z < c₀} = ∅) ∨
      ∃ α₁ β₁ α₂ β₂ : ℝ,
        0 ≤ α₁ ∧ α₁ < β₁ ∧ β₁ ≤ α₂ ∧ α₂ < β₂ ∧ β₂ ≤ 2 * Real.pi ∧
        {θ ∈ Ioo 0 (2 * Real.pi) | c₀ < u (Complex.exp (θ * Complex.I))} = Ioo α₁ β₁ ∧
        {θ ∈ Ioo 0 (2 * Real.pi) | u (Complex.exp (θ * Complex.I)) < c₀} = Ioo α₂ β₂) :
    deriv f 0 ≠ 0 := by
  have hu_sph : ContinuousOn u (sphere (0 : ℂ) 1) := hu_cont.mono sphere_subset_closedBall
  have hH_cont : Continuous fun θ : ℝ => u (Complex.exp (θ * Complex.I)) :=
    hu_sph.comp_continuous (by fun_prop) fun θ => by simp [Complex.norm_exp_ofReal_mul_I]
  let A_pos : Set ℝ := {θ ∈ Ioo 0 (2 * Real.pi) | c₀ < u (Complex.exp (θ * Complex.I))}
  obtain ⟨α₁, β₁, h0α₁, hα₁β₁, hβ₁2π, hApos_eq⟩ :=
    open_preimage_Ioo_of_sphere hu_sph hu_uni hu1 hSpos_ne
  have hlen1 : β₁ - α₁ = circleLengthGt u c₀ := by
    rw [circleLengthGt]
    symm
    refine intervalIntegral_indicator_Ioo_length (circleLength_integrable_gt u hu_sph c₀)
      h0α₁ hα₁β₁ hβ₁2π (fun θ hθ => ?_) (fun θ hθ hnot => ?_)
    · have hmem : θ ∈ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact hθ
      exact ite_eq_left_iff.2 fun h => False.elim (h hmem.2)
    · have hnot' : θ ∉ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact hnot
      have hneg : ¬ c₀ < u (Complex.exp (θ * Complex.I)) := by
        rcases eq_or_lt_of_le hθ.1 with rfl | h0θ
        · simp [hu1]
        rcases eq_or_lt_of_le hθ.2 with rfl | hθ2π
        · simp [Complex.ofReal_mul, hu1]
        · exact fun hc => hnot' ⟨⟨h0θ, hθ2π⟩, hc⟩
      exact ite_eq_right_iff.2 fun h => False.elim (hneg h)
  have hlen1_le : β₁ - α₁ ≤ Real.pi := hlen1 ▸ hLgt
  have hpos_of_phi (φ : ℝ)
      (hnonneg : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        0 ≤ (u (Complex.exp (θ * Complex.I)) - c₀) * Real.cos (θ - φ))
      (hex : ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 < (u (Complex.exp (θ * Complex.I)) - c₀) * Real.cos (θ - φ)) :
      deriv f 0 ≠ 0 := by
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (Complex.exp (θ * Complex.I)) - c₀) * Real.cos (θ - φ) := by
      have hcont : ContinuousOn
          (fun θ : ℝ => (u (Complex.exp (θ * Complex.I)) - c₀) * Real.cos (θ - φ))
          (Icc 0 (2 * Real.pi)) :=
        Continuous.continuousOn ((hH_cont.sub continuous_const).mul (by fun_prop))
      have h0eq : (∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ)) = 0 := by simp
      exact lt_of_eq_of_lt h0eq.symm
        (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          Real.two_pi_pos continuousOn_const hcont hnonneg hex)
    rw [← fourier_deriv_zero_formula hf hu_cont hu_re φ c₀] at hint_pos
    intro h0
    simp [h0] at hint_pos
  rcases horder with hSneg_empty | ⟨α₁', β₁', α₂, β₂, h0₁', h1', h12, h2', h2π', hA1, hA2⟩
  · let φ : ℝ := (α₁ + β₁) / 2
    refine hpos_of_phi φ (fun θ hθ => ?_)
      ⟨φ, ⟨by dsimp only [φ]; linarith [h0α₁, hα₁β₁, hβ₁2π],
        by dsimp only [φ]; linarith [h0α₁, hα₁β₁, hβ₁2π]⟩, ?_⟩
    · have hz : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      have hge : c₀ ≤ u (Complex.exp (θ * Complex.I)) := by
        by_contra hlt
        have hmem : Complex.exp (θ * Complex.I) ∈ {z ∈ sphere (0 : ℂ) 1 | u z < c₀} :=
          ⟨hz, lt_of_not_ge hlt⟩
        rw [hSneg_empty] at hmem
        exact hmem
      by_cases hmem : θ ∈ Ioo α₁ β₁
      · have hc : c₀ < u (Complex.exp (θ * Complex.I)) := by
          have : θ ∈ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact hmem
          exact this.2
        have hcos : 0 < Real.cos (θ - φ) := Real.cos_pos_of_mem_Ioo
          ⟨by dsimp [φ]; linarith [hmem.1, hlen1_le],
           by dsimp [φ]; linarith [hmem.2, hlen1_le]⟩
        exact mul_nonneg (sub_nonneg.2 hge) hcos.le
      · have heq : u (Complex.exp (θ * Complex.I)) = c₀ := by
          apply le_antisymm _ hge
          by_contra hgt
          have hgt' := lt_of_not_ge hgt
          rcases eq_or_lt_of_le hθ.2 with rfl | hθ2π
          · have hexp2π : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
              simp [Complex.ofReal_mul]
            rw [hexp2π, hu1] at hgt'
            exact lt_irrefl c₀ hgt'
          · have : θ ∈ A_pos := ⟨⟨hθ.1, hθ2π⟩, hgt'⟩
            dsimp only [A_pos] at this
            rw [hApos_eq] at this
            exact hmem this
        rw [heq, sub_self, zero_mul]
    · have hφ_mem : φ ∈ Ioo α₁ β₁ := ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
      have hφ_pos : c₀ < u (Complex.exp (φ * Complex.I)) := by
        have : φ ∈ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact hφ_mem
        exact this.2
      have hcos : 0 < Real.cos (φ - φ) := by rw [sub_self, Real.cos_zero]; exact zero_lt_one
      exact mul_pos (sub_pos.2 hφ_pos) hcos
  · obtain ⟨hα₁_eq, hβ₁_eq⟩ := Ioo_eq_endpoints h1' hα₁β₁ (by rw [← hA1, ← hApos_eq])
    subst hα₁_eq hβ₁_eq
    have hlen2 : β₂ - α₂ = circleLengthLt u c₀ := by
      rw [circleLengthLt]
      symm
      refine intervalIntegral_indicator_Ioo_length (circleLength_integrable_lt u hu_sph c₀)
        (h0₁'.trans (h1'.le.trans h12)) h2' h2π' (fun θ hθ => ?_) (fun θ hθ hnot => ?_)
      · have hmem : θ ∈ {t ∈ Ioo 0 (2 * Real.pi) | u (Complex.exp (t * Complex.I)) < c₀} := by
          rw [hA2]; exact hθ
        exact ite_eq_left_iff.2 fun h => False.elim (h hmem.2)
      · have hnot' : θ ∉ {t ∈ Ioo 0 (2 * Real.pi) | u (Complex.exp (t * Complex.I)) < c₀} := by
          rw [hA2]; exact hnot
        have hneg : ¬ u (Complex.exp (θ * Complex.I)) < c₀ := by
          rcases eq_or_lt_of_le hθ.1 with rfl | h0θ
          · simp [hu1]
          rcases eq_or_lt_of_le hθ.2 with rfl | hθ2π
          · simp [Complex.ofReal_mul, hu1]
          · exact fun hc => hnot' ⟨⟨h0θ, hθ2π⟩, hc⟩
        exact ite_eq_right_iff.2 fun h => False.elim (hneg h)
    have hlen2_le : β₂ - α₂ ≤ Real.pi := hlen2 ▸ hLlt
    let φ : ℝ := max (β₁' - Real.pi / 2) (β₂ - 3 * Real.pi / 2)
    have hφ_lo : φ - Real.pi / 2 ≤ α₁' := by
      dsimp only [φ]
      rw [sub_le_iff_le_add, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hφ_b1 : β₁' ≤ φ + Real.pi / 2 := by
      have : β₁' - Real.pi / 2 ≤ φ := le_max_left _ _
      linarith
    have hφ_a2 : φ + Real.pi / 2 ≤ α₂ := by
      dsimp only [φ]
      rw [← le_sub_iff_add_le, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hφ_b2 : β₂ ≤ φ + 3 * Real.pi / 2 := by
      have : β₂ - 3 * Real.pi / 2 ≤ φ := le_max_right _ _
      linarith
    refine hpos_of_phi φ (fun θ hθ => ?_)
      ⟨(α₁' + β₁') / 2, ⟨by linarith [h0₁', h1', h12, h2', h2π'],
        by linarith [h0₁', h1', h12, h2', h2π']⟩, ?_⟩
    · rcases lt_or_ge θ (2 * Real.pi) with hθ2π | h2πθ
      · by_cases h1 : θ ∈ Ioo α₁' β₁'
        · have hmem : θ ∈ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact h1
          have hcos : 0 < Real.cos (θ - φ) := Real.cos_pos_of_mem_Ioo
            ⟨by linarith [h1.1, hφ_lo], by linarith [h1.2, hφ_b1]⟩
          exact mul_nonneg (sub_pos.2 hmem.2).le hcos.le
        · by_cases h2 : θ ∈ Ioo α₂ β₂
          · have hmem : θ ∈ {t ∈ Ioo 0 (2 * Real.pi) | u (Complex.exp (t * Complex.I)) < c₀} := by
              rw [hA2]; exact h2
            have hcos : Real.cos (θ - φ) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
              (by linarith [h2.1, hφ_a2]) (by linarith [h2.2, hφ_b2])
            exact mul_nonneg_of_nonpos_of_nonpos (sub_neg.2 hmem.2).le hcos.le
          · have hnot1 : θ ∉ A_pos := by dsimp only [A_pos]; rw [hApos_eq]; exact h1
            have hnot2 : θ ∉ {t ∈ Ioo 0 (2 * Real.pi) | u (Complex.exp (t * Complex.I)) < c₀} := by
              rw [hA2]; exact h2
            have heq : u (Complex.exp (θ * Complex.I)) = c₀ := by
              apply le_antisymm
              · exact not_lt.1 fun hc => hnot1 ⟨⟨hθ.1, hθ2π⟩, hc⟩
              · exact not_lt.1 fun hc => hnot2 ⟨⟨hθ.1, hθ2π⟩, hc⟩
            rw [heq, sub_self, zero_mul]
      · have hθ2π' : θ = 2 * Real.pi := le_antisymm hθ.2 h2πθ
        have hexp2π : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul]
        rw [hθ2π', hexp2π, hu1, sub_self, zero_mul]
    · have hmid_mem : (α₁' + β₁') / 2 ∈ A_pos := by
        dsimp only [A_pos]; rw [hApos_eq]; exact ⟨by linarith, by linarith⟩
      have hcos : 0 < Real.cos ((α₁' + β₁') / 2 - φ) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [h1', hφ_lo], by linarith [h1', hφ_b1]⟩
      exact mul_pos (sub_pos.2 hmid_mem.2) hcos

lemma exists_level_mem_sphere {u : ℂ → ℝ} (hu : ContinuousOn u (sphere (0 : ℂ) 1))
    {c₀ : ℝ} (hLgt : circleLengthGt u c₀ ≤ Real.pi) (hLlt : circleLengthLt u c₀ ≤ Real.pi) :
    ∃ w₀ ∈ sphere (0 : ℂ) 1, u w₀ = c₀ := by
  let S_pos : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | c₀ < u z}
  let S_neg : Set ℂ := {z ∈ sphere (0 : ℂ) 1 | u z < c₀}
  by_contra hno
  push Not at hno
  have hcov : sphere (0 : ℂ) 1 ⊆ S_pos ∪ S_neg := fun z hz => by
    rcases lt_trichotomy (u z) c₀ with hlt | heq | hgt
    · exact Or.inr ⟨hz, hlt⟩
    · exact False.elim (hno z hz heq)
    · exact Or.inl ⟨hz, hgt⟩
  by_cases hSne : S_neg.Nonempty
  · by_cases hSpe : S_pos.Nonempty
    · have hconn : IsConnected (sphere (0 : ℂ) 1) := by
        have himg : (fun t : ℝ => Complex.exp (t * Complex.I)) '' univ = sphere (0 : ℂ) 1 := by
          ext z; simp [Complex.range_exp_mul_I]
        rw [← himg]
        exact ⟨⟨1, 0, trivial, by simp⟩, isPreconnected_univ.image _ (by fun_prop)⟩
      have hconn_sub : IsPreconnected (univ : Set (sphere (0 : ℂ) 1)) := by
        rw [← Topology.IsEmbedding.subtypeVal.isPreconnected_image]
        simpa only [Subtype.coe_image_univ] using hconn.isPreconnected
      have hopen1 : IsOpen {z : sphere (0 : ℂ) 1 | c₀ < u z} :=
        isOpen_lt continuous_const (hu.comp_continuous continuous_subtype_val fun z => z.2)
      have hopen2 : IsOpen {z : sphere (0 : ℂ) 1 | u z < c₀} :=
        isOpen_lt (hu.comp_continuous continuous_subtype_val fun z => z.2) continuous_const
      have hsub : (univ : Set (sphere (0 : ℂ) 1)) ⊆
          {z : sphere (0 : ℂ) 1 | c₀ < u z} ∪ {z : sphere (0 : ℂ) 1 | u z < c₀} := by
        rintro ⟨z, hz⟩ -
        rcases hcov hz with h1 | h2
        · exact Or.inl h1.2
        · exact Or.inr h2.2
      obtain ⟨⟨z, _⟩, -, hz1, hz2⟩ := hconn_sub _ _ hopen1 hopen2 hsub
        (let ⟨w, hwS, hwc⟩ := hSpe; ⟨⟨w, hwS⟩, trivial, hwc⟩)
        (let ⟨w, hwS, hwc⟩ := hSne; ⟨⟨w, hwS⟩, trivial, hwc⟩)
      exact lt_irrefl c₀ (hz1.trans hz2)
    · have hSpos_empty : S_pos = ∅ := Set.not_nonempty_iff_eq_empty.1 hSpe
      have hSn : sphere (0 : ℂ) 1 ⊆ S_neg := fun z hz => by
        rcases hcov hz with h1 | h2
        · rw [hSpos_empty] at h1; exact False.elim h1
        · exact h2
      have h2π : circleLengthLt u c₀ = 2 * Real.pi := calc
        circleLengthLt u c₀ = ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
          rw [circleLengthLt]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hz : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by
            simp [Complex.norm_exp_ofReal_mul_I]
          simp [(hSn hz).2]
        _ = 2 * Real.pi := by simp
      linarith [Real.pi_pos]
  · have hSneg_empty : S_neg = ∅ := Set.not_nonempty_iff_eq_empty.1 hSne
    have hSp : sphere (0 : ℂ) 1 ⊆ S_pos := fun z hz => by
      rcases hcov hz with h1 | h2
      · exact h1
      · rw [hSneg_empty] at h2; exact False.elim h2
    have h2π : circleLengthGt u c₀ = 2 * Real.pi := calc
      circleLengthGt u c₀ = ∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
        rw [circleLengthGt]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hz : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by
          simp [Complex.norm_exp_ofReal_mul_I]
        simp [(hSp hz).2]
      _ = 2 * Real.pi := by simp
    linarith [Real.pi_pos]

lemma circleLength_periodic_shift {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (φ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + φ₀) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  rw [intervalIntegral.integral_comp_add_right g φ₀, zero_add, add_comm (2 * Real.pi) φ₀]
  simpa using hper.intervalIntegral_add_eq φ₀ 0

end PDEBase.Elliptic

end
