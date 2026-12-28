/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ReverseSource

/-!
# `reverse`: the Lagrangian cost of a finite-action pair is a real integrable function

Record: `docs/proposals/GR-REVERSE.md`. `finite_action_real` is the proof
of `finite_action_dual_data` (`PointwiseDual`, `prop_regM`, 913–967) with a stronger conclusion
(the proof is the same and was not changed): for a measurable `(m,w)` with `m ≥ 0` and finite
action, `m ∈ L^q`, `F(m)` is integrable, and `m L(x,w/m)` coincides a.e. with a real integrable
function. This lets the extended integral of the action be split as real integrals plus the
Lagrangian cost, which is needed to compare two finite-action pairs in `reverse`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- **Finite action: the real structure** (`D1`, `D4`, `prop_regM`). -/
theorem finite_action_real
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmm : Measurable m) (hwm : Measurable w)
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hfin : actionM a b T f H m0 j uT m w < ⊤) :
    MemLp m (ENNReal.ofReal q) (cylMeasure a b T) ∧
      Integrable (fun z => Fprim f z.1 z.2 (m z)) (cylMeasure a b T) ∧
      ∃ ℓ : SpaceTime N → ℝ, Integrable ℓ (cylMeasure a b T) ∧
        (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
          fun z => ((ℓ z : ℝ) : EReal) := by
  classical
  set μ := cylMeasure a b T with hμ
  have : IsFiniteMeasure μ :=
    ⟨by
      rw [hμ, Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (cylinder_subset_closedCylinder a b T))
        (isCompact_closedCylinder a b T).measure_lt_top⟩
  have hq := hp.q_gt
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set G : SpaceTime N → EReal := fun z => actionDens f H z (m z) (w z) with hG
  have hA : erealIntegral μ G < ⊤ := by
    by_contra hcon
    have h' : erealIntegral μ G = ⊤ := not_lt_top_iff.mp hcon
    unfold actionM at hfin
    rw [h'] at hfin
    simp at hfin
  -- `m ∈ L^q`
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  obtain ⟨K2, hK2, hK2b⟩ := Hstar_growth_bddAbove hp
  have hKc : 0 < max K1 K2 := lt_max_of_lt_left hK1
  have hF : ∀ᵐ z ∂μ, ∀ s : ℝ, 0 ≤ s →
      (max K1 K2)⁻¹ * s ^ q - max K1 K2 ≤ Fprim f z.1 z.2 s := by
    filter_upwards [hae_cyl] with z hz s hs
    have h := ((hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 s hs).2.1
    have h1 : (max K1 K2)⁻¹ ≤ K1⁻¹ := inv_anti₀ hK1 (le_max_left _ _)
    have h2 : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith [le_max_left K1 K2]
  have hL : ∀ᵐ z ∂μ, ∀ v : EuclideanSpace ℝ (Fin N),
      (max K1 K2)⁻¹ * ‖v‖ ^ conjExp r - max K1 K2 ≤ LagE H z.2 v := by
    filter_upwards [hae_cyl] with z hz v
    have h := (hK2b z.2 hz.2 (-(WithLp.ofLp v))).2.1
    have hn : vnorm (-(WithLp.ofLp v)) = ‖v‖ := by
      rw [vnorm_eq_norm]
      have : toE (-(WithLp.ofLp v)) = -v := by ext; simp [toE]
      rw [this, norm_neg]
    rw [hn] at h
    have h1 : (max K1 K2)⁻¹ ≤ K2⁻¹ := inv_anti₀ hK2 (le_max_right _ _)
    have h2 : 0 ≤ ‖v‖ ^ conjExp r := Real.rpow_nonneg (norm_nonneg _) _
    have := mul_le_mul_of_nonneg_right h1 h2
    unfold LagE
    linarith [le_max_right K1 K2]
  have hwE : Measurable (fun z => toE (w z)) := (PiLp.continuous_toLp 2 _).measurable.comp hwm
  obtain ⟨-, hmq, -, -⟩ := finite_action_memLp μ
    (fun z s => Fprim f z.1 z.2 s) (fun z v => LagE H z.2 v) q (conjExp r) (max K1 K2)
    hq (one_lt_conjExp hp.r_gt) hKc hF hL m (fun z => toE (w z)) hmm.aestronglyMeasurable
    hwE.aestronglyMeasurable hA
  -- the integrable part `Φ = F(m)`
  set Φ : SpaceTime N → ℝ := fun z => Fprim f z.1 z.2 (m z) with hΦ
  set Φc : SpaceTime N → ℝ := fun z => Fcut a b T f z (m z) with hΦc
  have hΦcm : Measurable Φc :=
    (Fcut_measurable hp).comp (measurable_id.prodMk hmm)
  have hΦΦc : Φ =ᵐ[μ] Φc := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    simp [hΦ, hΦc, Fcut, hz, max_eq_left hmz]
  have hmqi : Integrable (fun z => ‖m z‖ ^ q) μ := by
    have := hmq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hΦI : Integrable Φ μ := by
    have hG' : Integrable (fun z => K1 * (‖m z‖ ^ q + 1)) μ :=
      (hmqi.add (integrable_const 1)).const_mul K1
    refine hG'.mono' (hΦcm.aestronglyMeasurable.congr hΦΦc.symm) ?_
    filter_upwards [hae_cyl, hm0] with z hz hmz
    obtain ⟨-, h1, h2⟩ := (hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 (m z) hmz
    rw [Real.norm_eq_abs, abs_le, Real.norm_of_nonneg hmz]
    have h3 : 0 ≤ m z ^ q := Real.rpow_nonneg hmz q
    have h4 : 0 ≤ K1⁻¹ * m z ^ q := mul_nonneg (inv_nonneg.mpr hK1.le) h3
    constructor <;> nlinarith
  -- the lower bound `-m H(x,0)`
  have hbLI : Integrable (fun z => -(m z * H z.2 0)) μ := by
    have hmI : Integrable m μ := hmq.integrable (ENNReal.one_le_ofReal.mpr hq.le)
    have hcont : ContinuousOn (fun z : SpaceTime N => H z.2 0) (cylinder a b T) :=
      hp.H_continuous.comp (continuous_snd.prodMk continuous_const).continuousOn
        (fun z (hz : z ∈ cylinder a b T) => ⟨hz.2, mem_univ _⟩)
    have hmeasH : AEStronglyMeasurable (fun z : SpaceTime N => H z.2 0) μ :=
      hcont.aestronglyMeasurable (measurableSet_cylinder a b T)
    refine (hmI.mul_bdd hmeasH (c := C) ?_).neg
    filter_upwards [hae_cyl] with z hz
    have h := hp.H_growth z.2 hz.2 0
    have h0 : vnorm (0 : Point N) = 0 := by simp [vnorm]
    rw [h0, Real.zero_rpow (by linarith [hp.r_gt]), mul_zero, zero_sub, zero_add, mul_one] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hGLb : ∀ᵐ z ∂μ, ((-(m z * H z.2 0) : ℝ) : EReal) ≤
      perspective (LagE H z.2) (m z, toE (w z)) := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    have h1 := hamDefectE_nonneg hp hz.2 hmz (w z) 0
    have h2 := ereal_neg_le_of_nonneg_add (perspective_ne_bot _ _) h1
    simpa using h2
  -- `G` is a.e. a finite real function
  set Gc : SpaceTime N → EReal := fun z => (Fcut a b T f z (m z) : EReal) +
    perspective (Lcut a b H z) (m z, toE (w z)) with hGc
  have hGcm : Measurable Gc :=
    measurable_action (Fcut a b T f) (Lcut a b H) (Fcut_measurable hp) (Lcut_measurable hp) m
      (fun z => toE (w z)) hmm hwE
  have hGGc : G =ᵐ[μ] Gc := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    have h1 : Fcut a b T f z (m z) = Fprim f z.1 z.2 (m z) := by
      simp [Fcut, hz, max_eq_left hmz]
    have h2 : Lcut a b H z = LagE H z.2 := by
      funext v; simp [Lcut, hz.2]
    simp only [hG, hGc, actionDens, h1, h2]
  have hAc : erealIntegral μ Gc < ⊤ := by rwa [← erealIntegral_congr_ae hGGc]
  have hbd : ∀ᵐ z ∂μ, ((Φ z + -(m z * H z.2 0) : ℝ) : EReal) ≤ Gc z := by
    filter_upwards [hGGc, hGLb] with z h1 h2
    rw [← h1]
    simp only [hG, actionDens, hΦ, EReal.coe_add]
    exact add_le_add_right h2 _
  obtain ⟨hGcfin, hGcint⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top Gc hGcm
    (fun z => Φ z + -(m z * H z.2 0)) (hΦI.add hbLI) hbd hAc
  set gG : SpaceTime N → ℝ := fun z => (Gc z).toReal with hgG
  -- `Glag = coe (gG - Φ)` a.e.
  have hGLeq : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[μ]
      fun z => ((gG z - Φ z : ℝ) : EReal) := by
    filter_upwards [hGGc, hGcfin, hbd] with z h1 h2 h3
    have hne : Gc z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3
    have h4 : G z = (gG z : EReal) := by
      rw [h1]; exact (EReal.coe_toReal h2 hne).symm
    simp only [hG, actionDens] at h4
    induction hy : perspective (LagE H z.2) (m z, toE (w z)) using EReal.rec with
    | bot => exact absurd hy (perspective_ne_bot _ _)
    | top =>
      rw [hy] at h4
      rw [EReal.coe_add_top] at h4
      exact absurd h4.symm (EReal.coe_ne_top _)
    | coe t =>
      rw [hy, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h4
      rw [EReal.coe_eq_coe_iff]
      linarith
  exact ⟨hmq, hΦI, fun z => gG z - Φ z, hGcint.sub hΦI, hGLeq⟩
/-- **`F(m)` is integrable for `m ∈ L^q`, `m ≥ 0`** (growth of `F`). -/
theorem Fprim_integrable {m : SpaceTime N → ℝ}
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) :
    Integrable (fun z => Fprim f z.1 z.2 (m z)) (cylMeasure a b T) := by
  have hq := hp.q_gt
  set μ := cylMeasure a b T with hμ
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set m' : SpaceTime N → ℝ := hmq.aestronglyMeasurable.mk m with hm'
  have hm'm : Measurable m' := hmq.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmm' := hmq.aestronglyMeasurable.ae_eq_mk
  set Φc : SpaceTime N → ℝ := fun z => Fcut a b T f z (m' z) with hΦc
  have hΦcm : Measurable Φc := (Fcut_measurable hp).comp (measurable_id.prodMk hm'm)
  have hΦΦc : (fun z => Fprim f z.1 z.2 (m z)) =ᵐ[μ] Φc := by
    filter_upwards [hae_cyl, hm0, hmm'] with z hz hmz hz'
    have h' : m' z = m z := hz'.symm
    simp [hΦc, Fcut, hz, h', max_eq_left hmz]
  have hmqi : Integrable (fun z => ‖m z‖ ^ q) μ := by
    have := hmq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hG' : Integrable (fun z => K1 * (‖m z‖ ^ q + 1)) μ :=
    (hmqi.add (integrable_const 1)).const_mul K1
  refine hG'.mono' (hΦcm.aestronglyMeasurable.congr hΦΦc.symm) ?_
  filter_upwards [hae_cyl, hm0] with z hz hmz
  obtain ⟨-, h1, h2⟩ := (hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 (m z) hmz
  rw [Real.norm_eq_abs, abs_le, Real.norm_of_nonneg hmz]
  have h3 : 0 ≤ m z ^ q := Real.rpow_nonneg hmz q
  have h4 : 0 ≤ K1⁻¹ * m z ^ q := mul_nonneg (inv_nonneg.mpr hK1.le) h3
  constructor <;> nlinarith

end GomesRicciardiChallenge
end
