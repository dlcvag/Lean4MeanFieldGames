/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A function with a weak time derivative and an initial value is its primitive

If `F, B ∈ L¹(0,T)`, `F₀ ∈ ℝ` and `∫₀ᵀ (ζ' F + ζ B) ds + ζ(0) F₀ = 0` for every `C¹` function
`ζ` with `ζ(T) = 0` and `ζ'` compactly supported in `(0,T)`, then `F(s) = F₀ + ∫₀ˢ B` for almost
every `s ∈ (0,T)` (`ae_eq_primitive_of_weak`). The test functions need not vanish at `0`, and the
term `ζ(0) F₀` fixes the initial value. The proof integrates `ζ'` against the primitive of `B` by
Fubini and concludes with the fundamental lemma of the calculus of variations
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

Also: a function continuous on `[0,T]` and a.e. nonnegative on `(0,T)` is nonnegative on `[0,T]`
(`nonneg_of_ae_nonneg_of_continuousOn`).

* `timePrimitive`: `ζ(s) = ∫_T^s c`, the `C¹` function with derivative `c` vanishing at `T`.

The Lean proofs were adapted from an earlier formalization in this project.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace AnalysisBase.Sobolev

/-- The `C¹` function `ζ(s) = ∫_T^s c` for a continuous `c`: derivative `c`, value `0` at `T`. -/
def timePrimitive (T : ℝ) (c : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in T..s, c r

theorem hasDerivAt_timePrimitive {T : ℝ} {c : ℝ → ℝ} (hc : Continuous c) (s : ℝ) :
    HasDerivAt (timePrimitive T c) (c s) s :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_timePrimitive {T : ℝ} {c : ℝ → ℝ} (hc : Continuous c) :
    deriv (timePrimitive T c) = c := funext fun s => (hasDerivAt_timePrimitive hc s).deriv

theorem contDiff_timePrimitive {T : ℝ} {c : ℝ → ℝ} (hc : Continuous c) :
    ContDiff ℝ 1 (timePrimitive T c) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s => (hasDerivAt_timePrimitive hc s).differentiableAt,
    by rw [deriv_timePrimitive hc]; exact hc⟩

theorem timePrimitive_self (T : ℝ) (c : ℝ → ℝ) : timePrimitive T c T = 0 := by
  simp [timePrimitive]

/-- `∫_{(r,∞)} c = -ζ(r)` when `c` vanishes outside `(0,T)` and `r ≤ T`. -/
theorem integral_Ioi_eq_neg_timePrimitive {T : ℝ} {c : ℝ → ℝ}
    (hz : ∀ s, s ∉ Ioo 0 T → c s = 0) {r : ℝ} (hr : r ≤ T) :
    ∫ s in Ioi r, c s = -timePrimitive T c r := by
  have h1 : (∫ s in Ioi r, c s) = ∫ s in Ioc r T, c s := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi ?_ ?_).symm.symm
    · exact fun s hs => hs.1
    · intro s hs
      exact hz s fun hs' => hs.2 ⟨hs.1, hs'.2.le⟩
  rw [h1, ← intervalIntegral.integral_of_le hr]
  simp only [timePrimitive]
  rw [intervalIntegral.integral_symm]

/-- Fubini for the primitive of `B`: `∫ c(s) ∫₀ˢ B = -∫ ζ B` with `ζ = timePrimitive T c`. -/
theorem integral_mul_primitive_eq {T : ℝ} {c Bt : ℝ → ℝ} (hc : Continuous c)
    (hz : ∀ s, s ∉ Ioo 0 T → c s = 0) (hcc : HasCompactSupport c) (hB : Integrable Bt)
    (hBz : ∀ r, r ∉ Ioo 0 T → Bt r = 0) :
    ∫ s, c s * ∫ r in (0:ℝ)..s, Bt r = -∫ r, timePrimitive T c r * Bt r := by
  classical
  set Φ : ℝ × ℝ → ℝ := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
    (fun p => c p.1 * Bt p.2) with hΦ
  have hcint : Integrable c := hc.integrable_of_hasCompactSupport hcc
  have hprod : Integrable (fun p : ℝ × ℝ => c p.1 * Bt p.2) (volume.prod volume) :=
    hcint.mul_prod hB
  have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hΦint : Integrable Φ (volume.prod volume) := hprod.indicator hmeas
  have hswap := integral_integral_swap (f := fun s r => Φ (s, r)) hΦint
  have hL : (fun s => ∫ r, Φ (s, r)) = fun s => c s * ∫ r in (0:ℝ)..s, Bt r := by
    funext s
    by_cases hs : s ∈ Ioo 0 T
    · have : (fun r => Φ (s, r)) = (Ioc 0 s).indicator (fun r => c s * Bt r) := by
        funext r
        simp only [hΦ, Set.indicator, mem_ofPred_eq, mem_Ioc]
      rw [this, integral_indicator measurableSet_Ioc, integral_const_mul,
        intervalIntegral.integral_of_le hs.1.le]
    · simp [hΦ, Set.indicator, hz s hs]
  have hR : (fun r => ∫ s, Φ (s, r)) = fun r => -(timePrimitive T c r * Bt r) := by
    funext r
    by_cases hr : r ∈ Ioo 0 T
    · have : (fun s => Φ (s, r)) = (Ici r).indicator (fun s => Bt r * c s) := by
        funext s
        simp only [hΦ, Set.indicator, mem_ofPred_eq, mem_Ici, hr.1, true_and, mul_comm]
      rw [this, integral_indicator measurableSet_Ici, integral_const_mul,
        integral_Ici_eq_integral_Ioi, integral_Ioi_eq_neg_timePrimitive hz hr.2.le]
      ring
    · simp [hΦ, Set.indicator, hBz r hr]
  have e1 : (∫ s, c s * ∫ r in (0:ℝ)..s, Bt r) = ∫ s, ∫ r, Φ (s, r) := by
    have := congrArg (fun g : ℝ → ℝ => ∫ s, g s) hL
    simpa using this.symm
  rw [e1, hswap, hR, integral_neg]

/-- **A weak time derivative with an initial value integrates.** If `F, B ∈ L¹(0,T)`, `F₀ ∈ ℝ`
and `∫₀ᵀ (ζ' F + ζ B) + ζ(0) F₀ = 0` for every `C¹` function `ζ` with `ζ(T) = 0` and `ζ'`
compactly supported in `(0,T)`, then `F(s) = F₀ + ∫₀ˢ B` for a.e. `s ∈ (0,T)`. -/
theorem ae_eq_primitive_of_weak {T : ℝ} (hT : 0 < T) {F B : ℝ → ℝ} {F0 : ℝ}
    (hF : IntegrableOn F (Ioo 0 T)) (hB : IntegrableOn B (Ioo 0 T))
    (h : ∀ ζ : ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport (deriv ζ) →
      tsupport (deriv ζ) ⊆ Ioo 0 T → ζ T = 0 →
      (∫ s in Ioo 0 T, (deriv ζ s * F s + ζ s * B s)) + ζ 0 * F0 = 0) :
    ∀ᵐ s, s ∈ Ioo 0 T → F s = F0 + ∫ r in Ioo 0 s, B r := by
  classical
  set U : Set ℝ := Ioo 0 T with hU
  set Ft : ℝ → ℝ := U.indicator F with hFt
  set Bt : ℝ → ℝ := U.indicator B with hBt
  have hFt_int : Integrable Ft := (integrable_indicator_iff measurableSet_Ioo).2 hF
  have hBt_int : Integrable Bt := (integrable_indicator_iff measurableSet_Ioo).2 hB
  have hBz : ∀ r, r ∉ U → Bt r = 0 := fun r hr => by simp [hBt, Set.indicator_of_notMem hr]
  have hGc : Continuous (fun s => ∫ r in (0:ℝ)..s, Bt r) :=
    intervalIntegral.continuous_primitive (fun _ _ => hBt_int.intervalIntegrable) 0
  set R : ℝ → ℝ := fun s => F0 + ∫ r in (0:ℝ)..s, Bt r with hR
  have hRc : Continuous R := continuous_const.add hGc
  have hloc : LocallyIntegrableOn (fun s => Ft s - R s) U volume :=
    (hFt_int.locallyIntegrable.sub hRc.locallyIntegrable).locallyIntegrableOn U
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun s => Ft s - R s) hloc ?_
  · filter_upwards [key] with s hs hsU
    have h1 : Ft s - R s = 0 := hs hsU
    have h2 : Ft s = F s := by simp [hFt, Set.indicator_of_mem hsU]
    have h3 : (∫ r in (0:ℝ)..s, Bt r) = ∫ r in Ioo 0 s, B r := by
      rw [intervalIntegral.integral_of_le hsU.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp [hBt, Set.indicator_of_mem (show r ∈ U from ⟨hr.1, lt_trans hr.2 hsU.2⟩)]
    simp only [hR] at h1
    rw [h2, h3] at h1
    linarith
  · intro c hc hcs hsupp
    have hcont : Continuous c := hc.continuous
    have hz : ∀ s, s ∉ U → c s = 0 := fun s hs =>
      image_eq_zero_of_notMem_tsupport (fun h => hs (hsupp h))
    set ζ : ℝ → ℝ := timePrimitive T c with hζ
    have hζc : Continuous ζ := (contDiff_timePrimitive hcont).continuous
    have hd : deriv ζ = c := deriv_timePrimitive hcont
    have hh := h ζ (contDiff_timePrimitive hcont) (by rw [hd]; exact hcs)
      (by rw [hd]; exact hsupp) (timePrimitive_self T c)
    rw [hd] at hh
    have hK : IsCompact (Icc (0:ℝ) T) := isCompact_Icc
    have hcF : IntegrableOn (fun s => c s * F s) U := by
      have := hF.mul_continuousOn_of_subset hcont.continuousOn measurableSet_Ioo hK
        Ioo_subset_Icc_self
      simpa [mul_comm] using this
    have hζB : IntegrableOn (fun s => ζ s * B s) U := by
      have := hB.mul_continuousOn_of_subset hζc.continuousOn measurableSet_Ioo hK
        Ioo_subset_Icc_self
      simpa [mul_comm] using this
    rw [integral_add hcF hζB] at hh
    have i1 : (∫ s, c s • Ft s) = ∫ s in U, c s * F s := by
      rw [← integral_indicator (show MeasurableSet U from measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ U
      · simp [hFt, Set.indicator_of_mem hs]
      · simp [hFt, Set.indicator_of_notMem hs, hz s hs]
    have i2 : (∫ s, c s) = -ζ 0 := by
      have : (∫ s, c s) = ∫ s in Ioi 0, c s := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
          hz s fun h => hs h.1).symm
      rw [this]; exact integral_Ioi_eq_neg_timePrimitive hz hT.le
    have hBc : (∫ s, c s * ∫ r in (0:ℝ)..s, Bt r) = -∫ r, ζ r * Bt r :=
      integral_mul_primitive_eq hcont hz hcs hBt_int hBz
    have i3 : (∫ r, ζ r * Bt r) = ∫ r in U, ζ r * B r := by
      rw [← integral_indicator (show MeasurableSet U from measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ U
      · simp [hBt, Set.indicator_of_mem hs]
      · simp [hBt, Set.indicator_of_notMem hs]
    have hcint : Integrable c := hcont.integrable_of_hasCompactSupport hcs
    have hcG : Integrable (fun s => c s * ∫ r in (0:ℝ)..s, Bt r) :=
      (hcont.mul hGc).integrable_of_hasCompactSupport hcs.mul_right
    have hcFt : Integrable (fun s => c s * Ft s) := by
      have : (fun s => c s * Ft s) = U.indicator (fun s => c s * F s) := by
        funext s
        by_cases hs : s ∈ U
        · simp [hFt, Set.indicator_of_mem hs]
        · simp [hFt, Set.indicator_of_notMem hs, hz s hs]
      rw [this]; exact (integrable_indicator_iff measurableSet_Ioo).2 hcF
    have hcR : (∫ s, c s * R s) = F0 * (∫ s, c s) + ∫ s, c s * ∫ r in (0:ℝ)..s, Bt r := by
      have e : (fun s => c s * R s) = fun s => F0 * c s + c s * ∫ r in (0:ℝ)..s, Bt r := by
        funext s; simp only [hR]; ring
      rw [e, integral_add (hcint.const_mul F0) hcG, integral_const_mul]
    have hsplit : (∫ s, c s • (Ft s - R s)) = (∫ s, c s * Ft s) - ∫ s, c s * R s := by
      simp only [smul_eq_mul, mul_sub]
      exact integral_sub hcFt ((hcont.mul hRc).integrable_of_hasCompactSupport hcs.mul_right)
    have i1' : (∫ s, c s * Ft s) = ∫ s in U, c s * F s := by simpa using i1
    rw [hsplit, hcR, hBc, i1', i2, i3]
    linarith

/-- A function continuous on `[0,T]` that is nonnegative almost everywhere on `(0,T)` is
nonnegative on `[0,T]`. -/
theorem nonneg_of_ae_nonneg_of_continuousOn {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ F t) : ∀ t ∈ Icc 0 T, 0 ≤ F t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀) (-(F t₀)) (by linarith)
  have hlt : max 0 (t₀ - δ) < min T (t₀ + δ) := by
    refine max_lt (lt_min hT (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hpos : 0 < (volume : Measure ℝ) (Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ))) := by
    rw [Real.volume_Ioo]; simpa using hlt
  have hnull : (volume.restrict (Ioo 0 T)) {t | ¬ 0 ≤ F t} = 0 := ae_iff.1 hae
  have hsub : Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ)) ⊆ Ioo 0 T ∩ {t | ¬ 0 ≤ F t} := by
    intro t ht
    have h1 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have h2 : t < T := lt_of_lt_of_le ht.2 (min_le_left _ _)
    refine ⟨⟨h1, h2⟩, ?_⟩
    have h3 : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := lt_of_le_of_lt (le_max_right _ _) ht.1; linarith
      · have := lt_of_lt_of_le ht.2 (min_le_right _ _); linarith
    have := hball ⟨h1.le, h2.le⟩ h3
    rw [Real.dist_eq, abs_lt] at this
    change ¬ 0 ≤ F t
    push Not
    linarith [this.2]
  have : (volume : Measure ℝ) (Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ))) = 0 := by
    refine measure_mono_null hsub ?_
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hnull
  exact hpos.ne' this

end AnalysisBase.Sobolev
