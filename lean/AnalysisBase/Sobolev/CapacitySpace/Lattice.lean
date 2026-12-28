/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevLines
import AnalysisBase.Sobolev.SobolevInequalitiesC1
import AnalysisBase.Lp.Mollification
import AnalysisBase.Lp.MollifierSequence
import AnalysisBase.Lp.DualitySigmaFinite
import AnalysisBase.Sobolev.CapacitySpace.Basic

/-!
# Lattice operations

Second part of `AnalysisBase.Sobolev.CapacitySpace`: closure of $K^p$ under `max`, `min` and
truncation (Theorem 4.13(i)–(ii)).
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 3: Lattice operations in $K^p$ (Theorem 4.13(i)–(ii)) -/

private lemma ac_max {u₁ u₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : AbsolutelyContinuousOnInterval u₁ a b) (h₂ : AbsolutelyContinuousOnInterval u₂ a b) :
    AbsolutelyContinuousOnInterval (fun t => max (u₁ t) (u₂ t)) a b := by
  have heq : (fun t => max (u₁ t) (u₂ t)) =
      fun t => (2 : ℝ)⁻¹ * ((u₁ t + u₂ t) + |u₁ t - u₂ t|) := by
    ext t
    rcases le_total (u₁ t) (u₂ t) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  rw [heq]
  have habs : AbsolutelyContinuousOnInterval (fun t => |u₁ t - u₂ t|) a b := by
    have hlip : LipschitzWith 1 (norm : ℝ → ℝ) := lipschitzWith_one_norm
    simpa [Function.comp_def, Real.norm_eq_abs] using
      hlip.comp_absolutelyContinuousOnInterval (h₁.sub h₂)
  exact ((h₁.add h₂).add habs).const_mul (2 : ℝ)⁻¹

private lemma ac_min {u₁ u₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : AbsolutelyContinuousOnInterval u₁ a b) (h₂ : AbsolutelyContinuousOnInterval u₂ a b) :
    AbsolutelyContinuousOnInterval (fun t => min (u₁ t) (u₂ t)) a b := by
  have heq : (fun t => min (u₁ t) (u₂ t)) = fun t => -(max (-u₁ t) (-u₂ t)) := by
    ext t; simp [max_neg_neg]
  rw [heq]
  exact (ac_max h₁.neg h₂.neg).neg

private lemma hasDerivAt_max_of_eq {u₁ u₂ : ℝ → ℝ} {t d : ℝ}
    (heq : u₁ t = u₂ t) (h₁ : HasDerivAt u₁ d t) (h₂ : HasDerivAt u₂ d t) :
    HasDerivAt (fun s => max (u₁ s) (u₂ s)) d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h₁ h₂ ⊢
  rw [Metric.tendsto_nhds] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with s hs₁ hs₂
  rw [dist_eq_norm, Real.norm_eq_abs] at hs₁ hs₂ ⊢
  simp only [smul_eq_mul] at hs₁ hs₂ ⊢
  rcases le_total (u₁ (t + s)) (u₂ (t + s)) with hle | hle
  · rw [max_eq_right hle, heq, max_self]; exact hs₂
  · rw [max_eq_left hle, ← heq, max_self]; exact hs₁

private lemma hasDerivAt_min_of_eq {u₁ u₂ : ℝ → ℝ} {t d : ℝ}
    (heq : u₁ t = u₂ t) (h₁ : HasDerivAt u₁ d t) (h₂ : HasDerivAt u₂ d t) :
    HasDerivAt (fun s => min (u₁ s) (u₂ s)) d t := by
  have h : HasDerivAt (fun s => -max (-u₁ s) (-u₂ s)) (-(-d)) t :=
    (hasDerivAt_max_of_eq (u₁ := fun s => -u₁ s) (u₂ := fun s => -u₂ s)
      (congrArg Neg.neg heq) h₁.neg h₂.neg).neg
  simpa [max_neg_neg] using h

private lemma deriv_eq_ae_of_eq {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : ∀ᵐ t ∂volume, HasDerivAt u₁ (g₁ t) t)
    (h₂ : ∀ᵐ t ∂volume, HasDerivAt u₂ (g₂ t) t) :
    ∀ᵐ t ∂volume, u₁ t = u₂ t → g₁ t = g₂ t := by
  set S : Set ℝ := {t : ℝ | u₁ t = u₂ t}
  set Iso : Set ℝ := {t ∈ S | ∃ δ > 0, S ∩ Metric.ball t δ ⊆ {t}}
  have hIso_rat : ∀ t : Iso, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < q.2 ∧
      S ∩ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ {t.1} := by
    intro t
    rcases t.2.2 with ⟨δ, hδ, hsub⟩
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self t.1 hδ)
    obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right t.1 hδ)
    refine ⟨(q₁, q₂), hq₁_gt, hq₂_lt, fun s ⟨hsS, hs1, hs2⟩ => hsub ⟨hsS, ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose qf hqf using hIso_rat
  have hqf_inj : Function.Injective qf := by
    intro a b hab
    have ha := hqf a
    have hb := hqf b
    rw [hab] at ha
    apply Subtype.ext
    exact (ha.2.2 ⟨b.2.1, hb.1, hb.2.1⟩).symm
  have hIso_count : Iso.Countable := Set.countable_coe_iff.mp hqf_inj.countable
  have hIso_null : volume Iso = 0 := hIso_count.measure_zero volume
  have hnot_Iso : ∀ᵐ t ∂volume, t ∉ Iso := by
    rw [ae_iff]; exact measure_mono_null (fun t ht => by simpa using ht) hIso_null
  filter_upwards [h₁, h₂, hnot_Iso] with t ht₁ ht₂ ht_not heq
  have hacc : ∀ m : ℕ, ∃ s ∈ S, s ≠ t ∧ |s - t| < ((m : ℝ) + 1)⁻¹ := by
    intro m
    by_contra hno
    push Not at hno
    apply ht_not
    refine ⟨heq, ((m : ℝ) + 1)⁻¹, by positivity, fun s ⟨hsS, hs_ball⟩ => ?_⟩
    by_contra hne
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    exact not_lt_of_ge (hno s hsS hne) hs_ball
  choose s hsS hs_ne hs_dist using hacc
  have hs_tend : Tendsto s atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε => ?_, Eventually.of_forall hs_ne⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    calc |s m - t| < ((m : ℝ) + 1)⁻¹ := hs_dist m
      _ < ε := by
          have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h1 : ε⁻¹ < (m : ℝ) + 1 := by linarith
          exact (inv_lt_iff_one_lt_mul₀' (by positivity)).mpr
            (by rw [← div_lt_iff₀ hε, one_div]; exact h1)
  have h1 := (hasDerivAt_iff_tendsto_slope.mp ht₁).comp hs_tend
  have h2 := (hasDerivAt_iff_tendsto_slope.mp ht₂).comp hs_tend
  have hEq : (slope u₁ t ∘ s) = (slope u₂ t ∘ s) := by
    ext m
    have hsm : u₁ (s m) = u₂ (s m) := hsS m
    simp only [Function.comp_apply, slope_def_field, hsm, heq]
  rw [hEq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma hasDerivAt_max_ae {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    (hc₁ : Continuous u₁) (hc₂ : Continuous u₂)
    (h₁ : ∀ᵐ t ∂volume, HasDerivAt u₁ (g₁ t) t)
    (h₂ : ∀ᵐ t ∂volume, HasDerivAt u₂ (g₂ t) t) :
    ∀ᵐ t ∂volume, HasDerivAt (fun s => max (u₁ s) (u₂ s))
      (if u₂ t ≤ u₁ t then g₁ t else g₂ t) t := by
  filter_upwards [h₁, h₂, deriv_eq_ae_of_eq h₁ h₂] with t ht₁ ht₂ heq_d
  rcases lt_trichotomy (u₂ t) (u₁ t) with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h => (h hlt.le).elim]
    refine ht₁.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc₂ hc₁).mem_nhds hlt] with s hs
    exact max_eq_left hs.le
  · rw [ite_eq_left_iff.mpr fun h => (h heq.le).elim]
    exact hasDerivAt_max_of_eq heq.symm ht₁ (heq_d heq.symm ▸ ht₂)
  · rw [ite_eq_right_iff.mpr fun h => (not_le.mpr hgt h).elim]
    refine ht₂.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc₁ hc₂).mem_nhds hgt] with s hs
    exact max_eq_right hs.le

private lemma hasDerivAt_min_ae {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    (hc₁ : Continuous u₁) (hc₂ : Continuous u₂)
    (h₁ : ∀ᵐ t ∂volume, HasDerivAt u₁ (g₁ t) t)
    (h₂ : ∀ᵐ t ∂volume, HasDerivAt u₂ (g₂ t) t) :
    ∀ᵐ t ∂volume, HasDerivAt (fun s => min (u₁ s) (u₂ s))
      (if u₁ t ≤ u₂ t then g₁ t else g₂ t) t := by
  filter_upwards [h₁, h₂, deriv_eq_ae_of_eq h₁ h₂] with t ht₁ ht₂ heq_d
  rcases lt_trichotomy (u₁ t) (u₂ t) with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h => (h hlt.le).elim]
    refine ht₁.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc₁ hc₂).mem_nhds hlt] with s hs
    exact min_eq_left hs.le
  · rw [ite_eq_left_iff.mpr fun h => (h heq.le).elim]
    exact hasDerivAt_min_of_eq heq ht₁ (heq_d heq ▸ ht₂)
  · rw [ite_eq_right_iff.mpr fun h => (not_le.mpr hgt h).elim]
    refine ht₂.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc₂ hc₁).mem_nhds hgt] with s hs
    exact min_eq_right hs.le

private lemma continuous_of_ac_all {u : ℝ → ℝ}
    (hu : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval u a b) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  have hco : ContinuousOn u (Icc (t - 1) (t + 1)) := by
    have h1 := (hu (t - 1) (t + 1) (by linarith)).continuousOn
    rwa [Set.uIcc_of_le (by linarith)] at h1
  exact hco.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma ae_line_congr {n : ℕ} (i : Fin n) {P : Euc n → Prop}
    (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x : Euc n ∂volume, ∀ᵐ t : ℝ ∂volume,
      P (x + t • EuclideanSpace.single i (1 : ℝ)) := by
  obtain ⟨N, hPN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hmeas : MeasurableSet {p : Euc n × ℝ |
      p.1 + p.2 • EuclideanSpace.single i (1 : ℝ) ∉ N} :=
    ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable hN_meas).compl
  have hswap : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Euc n ∂volume,
      x + t • EuclideanSpace.single i (1 : ℝ) ∉ N := by
    refine Eventually.of_forall fun t => ?_
    have hnot : ∀ᵐ x : Euc n ∂volume, x ∉ N := by rw [ae_iff]; simpa using hN_zero
    exact (measurePreserving_add_right volume (t • EuclideanSpace.single i (1 :
        ℝ))).quasiMeasurePreserving.ae
      hnot
  have hcomm : ∀ᵐ x : Euc n ∂volume, ∀ᵐ t : ℝ ∂volume,
      x + t • EuclideanSpace.single i (1 : ℝ) ∉ N :=
    (Measure.ae_ae_comm hmeas).mpr hswap
  filter_upwards [hcomm] with x hx
  filter_upwards [hx] with t ht
  by_contra hnotP
  exact ht (hPN hnotP)

private lemma ae_of_ae_line {n : ℕ} (i : Fin n) {P : Euc n → Prop}
    (hP_meas : MeasurableSet {x : Euc n | P x})
    (h : ∀ᵐ x : Euc n ∂volume, ∀ᵐ t : ℝ ∂volume,
      P (x + t • EuclideanSpace.single i (1 : ℝ))) :
    ∀ᵐ x : Euc n ∂volume, P x := by
  have hmeas : MeasurableSet {p : Euc n × ℝ |
      P (p.1 + p.2 • EuclideanSpace.single i (1 : ℝ))} :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).measurable hP_meas
  have hswap : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Euc n ∂volume,
      P (x + t • EuclideanSpace.single i (1 : ℝ)) :=
    (Measure.ae_ae_comm hmeas).mp h
  obtain ⟨t, ht⟩ := hswap.exists
  have hmp := measurePreserving_add_right (volume : Measure (Euc n))
    ((-t) • EuclideanSpace.single i (1 : ℝ))
  have hshift := hmp.quasiMeasurePreserving.ae ht
  filter_upwards [hshift] with x hx
  simpa [add_assoc, ← add_smul] using hx

/-- **Theorem 4.13(i) (Binary maximum in $K^p$)** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 172). If $(f_1, g_1), (f_2, g_2) \in K^p(\mathbb{R}^n)$ for $1 \le p < n$, then
$h := \max(f_1, f_2)$ belongs to $K^p(\mathbb{R}^n)$ with weak gradient equal to $g_1$ a.e. on
$\{f_1 \ge f_2\}$ and to $g_2$ a.e. on $\{f_1 \le f_2\}$. -/
theorem inCapacitySpace_max {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : InCapacitySpace p f₁ g₁) (h₂ : InCapacitySpace p f₂ g₂) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      InCapacitySpace p (fun x => max (f₁ x) (f₂ x)) g ∧
      (∀ᵐ x ∂volume, f₂ x ≤ f₁ x → g x = g₁ x) ∧
      (∀ᵐ x ∂volume, f₁ x ≤ f₂ x → g x = g₂ x) := by
  classical
  rcases h₁ with ⟨hf₁_nn, hf₁_mem, hg₁_mem, hweak₁⟩
  rcases h₂ with ⟨hf₂_nn, hf₂_mem, hg₂_mem, hweak₂⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let f₁' := hf₁_mem.aestronglyMeasurable.mk f₁
  let f₂' := hf₂_mem.aestronglyMeasurable.mk f₂
  let g₁' := hg₁_mem.aestronglyMeasurable.mk g₁
  let g₂' := hg₂_mem.aestronglyMeasurable.mk g₂
  have hf₁'_ae : f₁ =ᵐ[volume] f₁' := hf₁_mem.aestronglyMeasurable.ae_eq_mk
  have hf₂'_ae : f₂ =ᵐ[volume] f₂' := hf₂_mem.aestronglyMeasurable.ae_eq_mk
  have hg₁'_ae : g₁ =ᵐ[volume] g₁' := hg₁_mem.aestronglyMeasurable.ae_eq_mk
  have hg₂'_ae : g₂ =ᵐ[volume] g₂' := hg₂_mem.aestronglyMeasurable.ae_eq_mk
  have hf₁'_m : Measurable f₁' := hf₁_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₂'_m : Measurable f₂' := hf₂_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₁'_m : Measurable g₁' := hg₁_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₂'_m : Measurable g₂' := hg₂_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g : Euc n → Euc n := fun x => if f₂' x ≤ f₁' x then g₁' x else g₂' x
  have hg_m : Measurable g :=
    Measurable.ite (measurableSet_le hf₂'_m hf₁'_m) hg₁'_m hg₂'_m
  have hmax_mem : MemLp (fun x => max (f₁ x) (f₂ x))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    refine (hf₁_mem.add hf₂_mem).mono'
      (hf₁_mem.aestronglyMeasurable.sup hf₂_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (le_max_of_le_left (hf₁_nn x))]
    exact max_le (le_add_of_nonneg_right (hf₂_nn x)) (le_add_of_nonneg_left (hf₁_nn x))
  have hg_mem : MemLp g (ENNReal.ofReal p) volume := by
    refine (hg₁_mem.norm.add hg₂_mem.norm).mono' hg_m.aestronglyMeasurable ?_
    filter_upwards [hg₁'_ae, hg₂'_ae] with x hx₁ hx₂
    simp only [Pi.add_apply]
    dsimp only [g]
    split_ifs
    · rw [← hx₁]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [← hx₂]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hcoord : ∀ i : Fin n,
      (∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, max (f₁ x) (f₂ x) * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x) ∧
      (∀ᵐ x ∂volume, f₁' x = f₂' x → g₁' x i = g₂' x i) := by
    intro i
    obtain ⟨v₁, hv₁_ae, hv₁_lines⟩ :=
      (sobolev_restricted_to_lines hp1 i
        (fun K hK => memLp_restrict_of_memLp_pStar hp hpn hf₁_mem hK)
        (fun K _ => (memLp_coord hg₁_mem i).restrict K)).mp (hweak₁ i)
    obtain ⟨v₂, hv₂_ae, hv₂_lines⟩ :=
      (sobolev_restricted_to_lines hp1 i
        (fun K hK => memLp_restrict_of_memLp_pStar hp hpn hf₂_mem hK)
        (fun K _ => (memLp_coord hg₂_mem i).restrict K)).mp (hweak₂ i)
    have hline_f₁ := ae_line_congr i (hv₁_ae.symm.trans hf₁'_ae)
    have hline_f₂ := ae_line_congr i (hv₂_ae.symm.trans hf₂'_ae)
    have hline_g₁ := ae_line_congr i (hg₁'_ae.mono fun x hx => congrArg (fun v : Euc n => v i) hx)
    have hline_g₂ := ae_line_congr i (hg₂'_ae.mono fun x hx => congrArg (fun v : Euc n => v i) hx)
    have hweak_i : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, max (f₁ x) (f₂ x) * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x i * φ x := by
      refine (sobolev_restricted_to_lines hp1 i
        (fun K hK => memLp_restrict_of_memLp_pStar hp hpn hmax_mem hK)
        (fun K _ => (memLp_coord hg_mem i).restrict K)).mpr ?_
      refine ⟨fun x => max (v₁ x) (v₂ x), ?_, ?_⟩
      · filter_upwards [hv₁_ae, hv₂_ae] with x hx₁ hx₂; rw [hx₁, hx₂]
      · filter_upwards [hv₁_lines, hv₂_lines, hline_f₁, hline_f₂, hline_g₁, hline_g₂]
          with x hx₁ hx₂ hlf₁ hlf₂ hlg₁ hlg₂
        refine ⟨fun a b hab => ac_max (hx₁.1 a b hab) (hx₂.1 a b hab), ?_⟩
        have hdm := hasDerivAt_max_ae (continuous_of_ac_all hx₁.1) (continuous_of_ac_all hx₂.1)
          hx₁.2 hx₂.2
        filter_upwards [hdm, hlf₁, hlf₂, hlg₁, hlg₂] with t hdt hf1t hf2t hg1t hg2t
        have hval : (if v₂ (x + t • EuclideanSpace.single i 1) ≤
              v₁ (x + t • EuclideanSpace.single i 1)
            then g₁ (x + t • EuclideanSpace.single i 1) i
            else g₂ (x + t • EuclideanSpace.single i 1) i) =
            g (x + t • EuclideanSpace.single i 1) i := by
          dsimp only [g]
          rw [hf1t, hf2t, hg1t, hg2t]
          split_ifs <;> rfl
        rwa [hval] at hdt
    have heq_i : ∀ᵐ x ∂volume, f₁' x = f₂' x → g₁' x i = g₂' x i := by
      have hmeas_eq : MeasurableSet {x : Euc n | f₁' x = f₂' x → g₁' x i = g₂' x i} := by
        have h1 : MeasurableSet {x : Euc n | f₁' x = f₂' x} := measurableSet_eq_fun hf₁'_m hf₂'_m
        have h2 : MeasurableSet {x : Euc n | g₁' x i = g₂' x i} :=
          measurableSet_eq_fun ((EuclideanSpace.proj i).continuous.measurable.comp hg₁'_m)
            ((EuclideanSpace.proj i).continuous.measurable.comp hg₂'_m)
        have hset : {x : Euc n | f₁' x = f₂' x → g₁' x i = g₂' x i} =
            {x : Euc n | f₁' x = f₂' x}ᶜ ∪ {x : Euc n | g₁' x i = g₂' x i} := by
          ext x; simp [imp_iff_not_or]
        rw [hset]
        exact h1.compl.union h2
      refine ae_of_ae_line i hmeas_eq ?_
      filter_upwards [hv₁_lines, hv₂_lines, hline_f₁, hline_f₂, hline_g₁, hline_g₂]
        with x hx₁ hx₂ hlf₁ hlf₂ hlg₁ hlg₂
      filter_upwards [deriv_eq_ae_of_eq hx₁.2 hx₂.2, hlf₁, hlf₂, hlg₁, hlg₂]
        with t hdt hf1t hf2t hg1t hg2t heqf
      rw [← hg1t, ← hg2t]
      exact hdt (hf1t.trans (heqf.trans hf2t.symm))
    exact ⟨hweak_i, heq_i⟩
  refine ⟨g, ⟨fun x => le_max_of_le_left (hf₁_nn x), hmax_mem, hg_mem, fun i => (hcoord i).1⟩,
    ?_, ?_⟩
  · filter_upwards [hf₁'_ae, hf₂'_ae, hg₁'_ae] with x hx₁ hx₂ hgx₁ hle
    dsimp only [g]
    split_ifs with h
    · exact hgx₁.symm
    · exact (h (by rwa [← hx₁, ← hx₂])).elim
  · have hall : ∀ᵐ x ∂volume, ∀ i : Fin n, f₁' x = f₂' x → g₁' x i = g₂' x i :=
      ae_all_iff.mpr fun i => (hcoord i).2
    filter_upwards [hf₁'_ae, hf₂'_ae, hg₂'_ae, hall] with x hx₁ hx₂ hgx₂ hEq hle
    dsimp only [g]
    split_ifs with hge
    · ext i
      have hfeq : f₁' x = f₂' x := le_antisymm (by rwa [← hx₁, ← hx₂]) hge
      rw [hEq i hfeq, ← hgx₂]
    · exact hgx₂.symm

/-- **Theorem 4.13(i) (Binary minimum in $K^p$)** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 172). If $(f_1, g_1), (f_2, g_2) \in K^p(\mathbb{R}^n)$ for $1 \le p < n$, then
$h := \min(f_1, f_2)$ belongs to $K^p(\mathbb{R}^n)$ with weak gradient equal to $g_1$ a.e. on
$\{f_1 \le f_2\}$ and to $g_2$ a.e. on $\{f_2 \le f_1\}$. -/
theorem inCapacitySpace_min {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : InCapacitySpace p f₁ g₁) (h₂ : InCapacitySpace p f₂ g₂) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      InCapacitySpace p (fun x => min (f₁ x) (f₂ x)) g ∧
      (∀ᵐ x ∂volume, f₁ x ≤ f₂ x → g x = g₁ x) ∧
      (∀ᵐ x ∂volume, f₂ x ≤ f₁ x → g x = g₂ x) := by
  obtain ⟨gmax, ⟨_, hmax_mem, hgmax_mem, hweak_max⟩, hmax1, hmax2⟩ :=
    inCapacitySpace_max hp hpn h₁ h₂
  rcases h₁ with ⟨hf₁_nn, hf₁_mem, hg₁_mem, hweak₁⟩
  rcases h₂ with ⟨hf₂_nn, hf₂_mem, hg₂_mem, hweak₂⟩
  let gmin : Euc n → Euc n := fun x => g₁ x + g₂ x - gmax x
  have hmin_eq : (fun x => min (f₁ x) (f₂ x)) = fun x => f₁ x + f₂ x - max (f₁ x) (f₂ x) := by
    ext x; linarith [min_add_max (f₁ x) (f₂ x)]
  have hmin_mem : MemLp (fun x => min (f₁ x) (f₂ x))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    rw [hmin_eq]; exact (hf₁_mem.add hf₂_mem).sub hmax_mem
  have hgmin_mem : MemLp gmin (ENNReal.ofReal p) volume :=
    (hg₁_mem.add hg₂_mem).sub hgmax_mem
  have hweak_min : HasWeakGradient (fun x => min (f₁ x) (f₂ x)) gmin := by
    intro i φ hφ hφ_supp
    let ei : Euc n := EuclideanSpace.single i 1
    have hint1 := integrable_mul_fderiv_apply (locallyIntegrable_of_memLp_pStar hp hpn hf₁_mem)
      hφ hφ_supp ei
    have hint2 := integrable_mul_fderiv_apply (locallyIntegrable_of_memLp_pStar hp hpn hf₂_mem)
      hφ hφ_supp ei
    have hintm := integrable_mul_fderiv_apply (locallyIntegrable_of_memLp_pStar hp hpn hmax_mem)
      hφ hφ_supp ei
    have hgint1 : Integrable (fun x => g₁ x i * φ x) volume :=
      (locallyIntegrable_of_memLp_p hp (memLp_coord hg₁_mem
          i)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφ_supp
    have hgint2 : Integrable (fun x => g₂ x i * φ x) volume :=
      (locallyIntegrable_of_memLp_p hp (memLp_coord hg₂_mem
          i)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφ_supp
    have hgintm : Integrable (fun x => gmax x i * φ x) volume :=
      (locallyIntegrable_of_memLp_p hp (memLp_coord hgmax_mem
          i)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφ_supp
    have hlhs : (∫ x, min (f₁ x) (f₂ x) * fderiv ℝ φ x ei) =
        (∫ x, f₁ x * fderiv ℝ φ x ei) + (∫ x, f₂ x * fderiv ℝ φ x ei) -
        (∫ x, max (f₁ x) (f₂ x) * fderiv ℝ φ x ei) := by
      have he : (fun x => min (f₁ x) (f₂ x) * fderiv ℝ φ x ei) =
          fun x => (f₁ x * fderiv ℝ φ x ei + f₂ x * fderiv ℝ φ x ei) -
            max (f₁ x) (f₂ x) * fderiv ℝ φ x ei := by
        ext x
        have hm : min (f₁ x) (f₂ x) = f₁ x + f₂ x - max (f₁ x) (f₂ x) := by
          linarith [min_add_max (f₁ x) (f₂ x)]
        rw [hm]; ring
      have hint12 : Integrable (fun x => f₁ x * fderiv ℝ φ x ei + f₂ x * fderiv ℝ φ x ei) volume :=
        hint1.add hint2
      rw [he, integral_sub hint12 hintm]
      congr 1
      exact integral_add hint1 hint2
    have hrhs : (∫ x, gmin x i * φ x) =
        (∫ x, g₁ x i * φ x) + (∫ x, g₂ x i * φ x) - (∫ x, gmax x i * φ x) := by
      have he : (fun x => gmin x i * φ x) =
          fun x => (g₁ x i * φ x + g₂ x i * φ x) - gmax x i * φ x := by
        ext x; simp [gmin, add_mul, sub_mul]
      have hgint12 : Integrable (fun x => g₁ x i * φ x + g₂ x i * φ x) volume :=
        hgint1.add hgint2
      rw [he, integral_sub hgint12 hgintm]
      congr 1
      exact integral_add hgint1 hgint2
    rw [hlhs, hrhs, hweak₁ i φ hφ hφ_supp, hweak₂ i φ hφ hφ_supp, hweak_max i φ hφ hφ_supp]
    ring
  refine ⟨gmin, ⟨fun x => le_min (hf₁_nn x) (hf₂_nn x), hmin_mem, hgmin_mem, hweak_min⟩, ?_, ?_⟩
  · filter_upwards [hmax2] with x hx hle; simp [gmin, hx hle]
  · filter_upwards [hmax1] with x hx hle; simp [gmin, hx hle]

/-- **Theorem 4.13(ii) (Truncation in $K^p$)** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 173). If $(f, g) \in K^p(\mathbb{R}^n)$ for $1 \le p < n$ and $t \ge 0$, then
$h := \min(f, t)$ belongs to $K^p(\mathbb{R}^n)$ with weak gradient equal to $g$ a.e. on
$\{f \le t\}$ and to $0$ a.e. on $\{f \ge t\}$. -/
theorem inCapacitySpace_min_const {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : InCapacitySpace p f g) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      InCapacitySpace p (fun x => min (f x) t) g' ∧
      (∀ᵐ x ∂volume, f x ≤ t → g' x = g x) ∧
      (∀ᵐ x ∂volume, t ≤ f x → g' x = 0) := by
  classical
  rcases hf with ⟨hf_nn, hf_mem, hg_mem, hweak⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let f' := hf_mem.aestronglyMeasurable.mk f
  let g'₀ := hg_mem.aestronglyMeasurable.mk g
  have hf'_ae : f =ᵐ[volume] f' := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hg'_ae : g =ᵐ[volume] g'₀ := hg_mem.aestronglyMeasurable.ae_eq_mk
  have hf'_m : Measurable f' := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_m : Measurable g'₀ := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g' : Euc n → Euc n := fun x => if f' x ≤ t then g'₀ x else 0
  have hg'm : Measurable g' :=
    Measurable.ite (measurableSet_le hf'_m measurable_const) hg'_m measurable_const
  have hmin_mem : MemLp (fun x => min (f x) t)
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    refine hf_mem.mono' (hf_mem.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (hf_nn x) ht)]
    exact min_le_left _ _
  have hg'_mem : MemLp g' (ENNReal.ofReal p) volume := by
    refine hg_mem.norm.mono' hg'm.aestronglyMeasurable ?_
    filter_upwards [hg'_ae] with x hx
    dsimp only [g']
    split_ifs
    · rw [← hx]
    · simp
  have hcoord : ∀ i : Fin n,
      (∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, min (f x) t * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g' x i * φ x) ∧
      (∀ᵐ x ∂volume, f' x = t → g'₀ x i = 0) := by
    intro i
    obtain ⟨v, hv_ae, hv_lines⟩ :=
      (sobolev_restricted_to_lines hp1 i
        (fun K hK => memLp_restrict_of_memLp_pStar hp hpn hf_mem hK)
        (fun K _ => (memLp_coord hg_mem i).restrict K)).mp (hweak i)
    have hline_f := ae_line_congr i (hv_ae.symm.trans hf'_ae)
    have hline_g := ae_line_congr i (hg'_ae.mono fun x hx => congrArg (fun w : Euc n => w i) hx)
    have hconst_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (fun _ : ℝ => t) a b :=
      fun a b _ => (contDiffOn_const (c := t)).absolutelyContinuousOnInterval
    have hconst_deriv : ∀ᵐ s : ℝ ∂volume, HasDerivAt (fun _ : ℝ => t) 0 s :=
      Eventually.of_forall fun s => hasDerivAt_const s t
    have hweak_i : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, min (f x) t * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g' x i * φ x := by
      refine (sobolev_restricted_to_lines hp1 i
        (fun K hK => memLp_restrict_of_memLp_pStar hp hpn hmin_mem hK)
        (fun K _ => (memLp_coord hg'_mem i).restrict K)).mpr ?_
      refine ⟨fun x => min (v x) t, hv_ae.mono fun x hx => congrArg (fun y => min y t) hx, ?_⟩
      filter_upwards [hv_lines, hline_f, hline_g] with x hx hlf hlg
      refine ⟨fun a b hab => ac_min (hx.1 a b hab) (hconst_ac a b hab), ?_⟩
      have hdm := hasDerivAt_min_ae (continuous_of_ac_all hx.1) continuous_const hx.2 hconst_deriv
      filter_upwards [hdm, hlf, hlg] with s hds hfs hgs
      have hval : (if v (x + s • EuclideanSpace.single i 1) ≤ t
          then g (x + s • EuclideanSpace.single i 1) i else 0) =
          g' (x + s • EuclideanSpace.single i 1) i := by
        dsimp only [g']
        rw [hfs, hgs]
        split_ifs <;> simp
      rwa [hval] at hds
    have heq_i : ∀ᵐ x ∂volume, f' x = t → g'₀ x i = 0 := by
      have hmeas_eq : MeasurableSet {x : Euc n | f' x = t → g'₀ x i = 0} := by
        have h1 : MeasurableSet {x : Euc n | f' x = t} :=
          measurableSet_eq_fun hf'_m measurable_const
        have h2 : MeasurableSet {x : Euc n | g'₀ x i = 0} :=
          measurableSet_eq_fun ((EuclideanSpace.proj i).continuous.measurable.comp hg'_m)
            measurable_const
        have hset : {x : Euc n | f' x = t → g'₀ x i = 0} =
            {x : Euc n | f' x = t}ᶜ ∪ {x : Euc n | g'₀ x i = 0} := by
          ext x; simp [imp_iff_not_or]
        rw [hset]
        exact h1.compl.union h2
      refine ae_of_ae_line i hmeas_eq ?_
      filter_upwards [hv_lines, hline_f, hline_g] with x hx hlf hlg
      filter_upwards [deriv_eq_ae_of_eq hx.2 hconst_deriv, hlf, hlg] with s hds hfs hgs hfeq
      rw [← hgs]
      exact hds (hfs.trans hfeq)
    exact ⟨hweak_i, heq_i⟩
  refine ⟨g', ⟨fun x => le_min (hf_nn x) ht, hmin_mem, hg'_mem, fun i => (hcoord i).1⟩, ?_, ?_⟩
  · filter_upwards [hf'_ae, hg'_ae] with x hxf hxg hle
    dsimp only [g']
    split_ifs with h
    · exact hxg.symm
    · exact (h (by rwa [← hxf])).elim
  · have hall : ∀ᵐ x ∂volume, ∀ i : Fin n, f' x = t → g'₀ x i = 0 :=
      ae_all_iff.mpr fun i => (hcoord i).2
    filter_upwards [hf'_ae, hall] with x hxf hEq hge
    dsimp only [g']
    split_ifs with hle
    · ext i; exact hEq i (le_antisymm hle (by rwa [← hxf]))
    · rfl

end
end AnalysisBase.Sobolev
