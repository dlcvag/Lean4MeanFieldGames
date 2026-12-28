/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceCutoff

/-!
# Functions of zero trace supported in one chart

Let `c` be a Lipschitz chart fitting `Ω` at `x`, with radius `r`, and `u ∈ W^{1,p}(Ω)`,
`1 ≤ p < ∞`, vanish outside a compact `K ⊆ B(x, r / 4)`, with trace `Tu = 0`. Then
`u ∈ W^{1,p}_0(Ω)` (Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 2, proof,
Step 3): the functions `Z_m u`, with the boundary-layer cut-offs `Z_m` of `exists_layerCutoff`,
vanish near `∂Ω`, hence lie in `W^{1,p}_0(Ω)`, and
`‖u - Z_m u‖_{W^{1,p}} ≤ (1 + h + C m h) ‖∇u‖_{Lᵖ(S_h)}`, `h = 10 / (4m)`, by the strip estimate
`eLpNorm_strip_le_of_trace_eq_zero`; the right side tends to `0`.

## Main results

* `LipschitzChart.mem_strip_of`: points of `Ω` near `x` at height `s ≤ h` lie in the strip `S_h`.
* `mem_w1p0Submodule_of_trace_eq_zero_of_chart`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology Gradient

namespace AnalysisBase.Domains.LipschitzChart

variable {n : ℕ} {c : LipschitzChart n} {x : Ambient (n + 1)}

/-- A point of `Ω ∩ B(x, r / 4)` at height `s ≤ h ≤ r / 4` above the graph lies in `S_h`. -/
theorem mem_strip_of {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x) {z : Ambient (n + 1)}
    (hzΩ : z ∈ Ω) (hzB : z ∈ ball x (c.radius / 4)) {h : ℝ} (hh : h ≤ c.radius / 4)
    (hs : (c.chartCoordInv z).2 ≤ h) : z ∈ c.strip x h := by
  set y := (c.chartCoordInv z).1
  set s := (c.chartCoordInv z).2
  have hz : c.chartCoord (y, s) = z := c.chartCoord_chartCoordInv z
  have hr : 0 < c.radius := c.radius_pos
  have hzB' : c.chartCoord (y, s) ∈ ball x c.radius := by
    rw [hz]
    exact ball_subset_ball (by linarith) hzB
  have hs0 : 0 < s := (c.chartCoord_mem_iff hc hzB').1 (by rw [hz]; exact hzΩ)
  refine ⟨(y, s), ⟨?_, hs0, hs⟩, hz⟩
  change c.chartCoord (y, 0) ∈ ball x (c.radius / 2)
  rw [mem_ball]
  calc dist (c.chartCoord (y, 0)) x ≤ dist (c.chartCoord (y, 0)) (c.chartCoord (y, s)) +
        dist (c.chartCoord (y, s)) x := dist_triangle _ _ _
    _ < s + c.radius / 4 := by
        have hzB' : dist z x < c.radius / 4 := hzB
        rw [c.dist_chartCoord, zero_sub, abs_neg, abs_of_pos hs0, hz]
        linarith
    _ ≤ c.radius / 2 := by linarith

/-- Points of `B(x, r)` at positive height lie in `Ω`. -/
theorem mem_of_chartCoordInv_pos {Ω : Set (Ambient (n + 1))} (hc : c.Fits Ω x)
    {z : Ambient (n + 1)} (hzB : z ∈ ball x c.radius) (hs : 0 < (c.chartCoordInv z).2) :
    z ∈ Ω := by
  have hz : c.chartCoord (c.chartCoordInv z) = z := c.chartCoord_chartCoordInv z
  rw [← hz] at hzB ⊢
  exact (c.chartCoord_mem_iff hc hzB).2 hs

end AnalysisBase.Domains.LipschitzChart

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains AnalysisBase.Domains.LipschitzChart

variable {n : ℕ} {c : LipschitzChart n} {x : Ambient (n + 1)}
variable {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `‖∇u‖_{Lᵖ(S_h)} → 0` as `h → 0⁺`. -/
theorem tendsto_eLpNorm_strip_gradient (hp : p ≠ ⊤) (hc : c.Fits (Ω : Set (Ambient (n + 1))) x)
    (u : W1p volume Ω p) :
    Tendsto (fun h => eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (c.strip x h)))
      (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hS := (strip_subset hc (le_refl (c.radius / 2))).trans inter_subset_left
  have hm : Measurable fun z => ‖TauCeti.W1p.gradient u z‖ₑ ^ p.toReal :=
    (Lp.stronglyMeasurable _).measurable.enorm.pow_const _
  have hfin : ∫⁻ w in c.strip x (c.radius / 2), ‖TauCeti.W1p.gradient u w‖ₑ ^ p.toReal ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp
      (Lp.eLpNorm_lt_top (TauCeti.W1p.gradient u))).ne ?_
    exact lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl
  have h1 := tendsto_lintegral_strip hc hm hfin
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun h => ?_
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
    (Lp.stronglyMeasurable _).aestronglyMeasurable]

set_option maxHeartbeats 4000000 in
-- a long proof: the cut-off, two pointwise estimates and the limit `m → ∞`
/-- **Functions of zero trace supported in one chart lie in `W^{1,p}_0(Ω)`** (Evans, §5.5,
Theorem 2, proof, Step 3). -/
theorem mem_w1p0Submodule_of_trace_eq_zero_of_chart
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x) {K : Set (Ambient (n + 1))} (hK : IsCompact K)
    (hKB : K ⊆ ball x (c.radius / 4)) (u : W1p volume Ω p)
    (hu0 : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), z ∉ K → TauCeti.W1p.value u z = 0)
    (hTu : lipschitzTrace hb hΩ p u = 0) :
    u ∈ w1p0Submodule volume Ω p := by
  have hp1 : 1 ≤ p := Fact.out
  have hr : 0 < c.radius := c.radius_pos
  have hΩm : MeasurableSet (Ω : Set (Ambient (n + 1))) := Ω.isOpen.measurableSet
  obtain ⟨C, hC0, hZ⟩ := exists_layerCutoff c
  -- the gradient vanishes off `K`
  have hgrad0 : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))),
      z ∉ K → TauCeti.W1p.gradient u z = 0 := by
    have hV : IsOpen ((Ω : Set (Ambient (n + 1))) \ K) := Ω.isOpen.sdiff hK.isClosed
    have hval : ∀ᵐ z ∂volume.restrict ((Ω : Set (Ambient (n + 1))) \ K),
        TauCeti.W1p.value u z = 0 := by
      rw [ae_restrict_iff' hV.measurableSet]
      filter_upwards [(ae_restrict_iff' hΩm).1 hu0] with z hz hzV
      exact hz hzV.1 hzV.2
    have := gradient_ae_eq_zero_of_value_ae_eq_zero u hV diff_subset hval
    rw [ae_restrict_iff' hV.measurableSet] at this
    rw [ae_restrict_iff' hΩm]
    filter_upwards [this] with z hz hzΩ hzK
    exact hz ⟨hzΩ, hzK⟩
  -- for each large `m`, the cut-off function and its distance to `u`
  have key : ∀ m : ℝ, 40 / c.radius ≤ m → 3 ≤ m → ∃ v ∈ w1p0Submodule volume Ω p,
      ‖u - v‖ₑ ≤ ENNReal.ofReal (2 + 10 * C / 4) *
        eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (c.strip x (10 / (4 * m)))) := by
    intro m hm hm3
    have hm0 : 0 < m := by linarith
    obtain ⟨Z, hZs, hZ01, hZd, hZ0, hZ1⟩ := hZ m hm0
    obtain ⟨h, hdef⟩ : ∃ h : ℝ, h = 10 / (4 * m) := ⟨_, rfl⟩
    rw [← hdef]
    have hh0 : 0 < h := by rw [hdef]; positivity
    have hhr : h ≤ c.radius / 4 := by
      rw [hdef, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hr] at hm
      nlinarith
    have hh1 : h ≤ c.radius / 2 := hhr.trans (by linarith)
    have hSΩ : c.strip x h ⊆ (Ω : Set (Ambient (n + 1))) :=
      (strip_subset hc hh1).trans inter_subset_left
    have hSm : MeasurableSet (c.strip x h) := measurableSet_strip h
    set M := max 1 (C * m)
    have hM : 0 ≤ M := le_max_of_le_left zero_le_one
    have hZM : ∀ z ∈ Ω, |Z z| ≤ M := fun z _ => by
      rw [abs_of_nonneg (hZ01 z).1]
      exact (hZ01 z).2.trans (le_max_left _ _)
    have hZdM : ∀ z ∈ Ω, ‖∇ Z z‖ ≤ M := fun z _ => by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact (hZd z).trans (le_max_right _ _)
    set v := w1p_contDiffSMul Z hZs hM hZM hZdM u
    refine ⟨v, ?_, ?_⟩
    · -- `Z u` vanishes near the boundary
      set K' := K ∩ {z | 3 / (4 * m) ≤ (c.chartCoordInv z).2}
      have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const
        (continuous_snd.comp c.continuous_chartCoordInv))
      refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp hK' ?_ ?_
      · rintro z ⟨hzK, hzs⟩
        exact mem_of_chartCoordInv_pos hc (ball_subset_ball (by linarith) (hKB hzK))
          (lt_of_lt_of_le (by positivity) hzs)
      · filter_upwards [w1p_value_contDiffSMul_ae hZs hM hZM hZdM u, hu0] with z h1 h2 hz
        rw [h1, smul_eq_mul]
        by_cases hzK : z ∈ K
        · have hs : (c.chartCoordInv z).2 < 3 / (4 * m) := by
            by_contra hcon
            exact hz ⟨hzK, not_lt.1 hcon⟩
          rw [hZ0 z hs.le, zero_mul]
        · rw [h2 hzK, mul_zero]
    · -- the estimate
      have hval : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))),
          ‖TauCeti.W1p.value (u - v) z‖ ≤
            (c.strip x h).indicator (fun z => ‖TauCeti.W1p.value u z‖) z := by
        filter_upwards [TauCeti.W1p.value_sub_ae u v,
          w1p_value_contDiffSMul_ae hZs hM hZM hZdM u, hu0, ae_restrict_mem hΩm]
          with z h1 h2 h3 hzΩ
        rw [h1, Pi.sub_apply, h2, smul_eq_mul]
        by_cases hzK : z ∈ K
        · by_cases hs : (c.chartCoordInv z).2 ≤ h
          · rw [indicator_of_mem (mem_strip_of hc hzΩ (hKB hzK) hhr hs)]
            have : TauCeti.W1p.value u z - Z z * TauCeti.W1p.value u z =
                (1 - Z z) * TauCeti.W1p.value u z := by ring
            rw [this, norm_mul]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hZ01 z]
          · rw [(hZ1 z (by linarith)).1, one_mul, sub_self, norm_zero]
            exact indicator_nonneg (fun _ _ => norm_nonneg _) _
        · rw [h3 hzK, mul_zero, sub_zero, norm_zero]
          exact indicator_nonneg (fun _ _ => norm_nonneg _) _
      have hgr : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))),
          ‖TauCeti.W1p.gradient (u - v) z‖ ≤ (c.strip x h).indicator
            (fun z => ‖TauCeti.W1p.gradient u z‖ + C * m * ‖TauCeti.W1p.value u z‖) z := by
        filter_upwards [w1p_gradient_sub_ae u v,
          w1p_gradient_contDiffSMul_ae hZs hM hZM hZdM u, hu0, hgrad0, ae_restrict_mem hΩm]
          with z h1 h2 h3 h4 hzΩ
        rw [h1, Pi.sub_apply, h2]
        by_cases hzK : z ∈ K
        · by_cases hs : (c.chartCoordInv z).2 ≤ h
          · rw [indicator_of_mem (mem_strip_of hc hzΩ (hKB hzK) hhr hs)]
            have : TauCeti.W1p.gradient u z - (Z z • TauCeti.W1p.gradient u z +
                TauCeti.W1p.value u z • ∇ Z z) =
                (1 - Z z) • TauCeti.W1p.gradient u z - TauCeti.W1p.value u z • ∇ Z z := by
              rw [sub_smul, one_smul]
              abel
            rw [this]
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              refine mul_le_of_le_one_left (norm_nonneg _) ?_
              rw [Real.norm_eq_abs, abs_le]
              constructor <;> linarith [hZ01 z]
            · rw [norm_smul, gradient, LinearIsometryEquiv.norm_map, mul_comm]
              exact mul_le_mul_of_nonneg_right (hZd z) (norm_nonneg _)
          · have hz1 := hZ1 z (by linarith)
            have hgZ : ∇ Z z = 0 := by rw [gradient, hz1.2, map_zero]
            rw [hz1.1, hgZ]
            simp only [one_smul, smul_zero, add_zero, sub_self, norm_zero]
            exact indicator_nonneg (fun _ _ => add_nonneg (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC0 hm0.le) (norm_nonneg _))) _
        · rw [h3 hzK, h4 hzK]
          simp only [smul_zero, zero_smul, add_zero, sub_self, norm_zero]
          exact indicator_nonneg (fun _ _ => add_nonneg (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC0 hm0.le) (norm_nonneg _))) _
      -- assemble
      have hrestr : (volume.restrict (Ω : Set (Ambient (n + 1)))).restrict (c.strip x h) =
          volume.restrict (c.strip x h) := by
        rw [Measure.restrict_restrict hSm, inter_eq_left.2 hSΩ]
      have hstrip := eLpNorm_strip_le_of_trace_eq_zero hb hΩ hp hc hh0.le hh1 u hTu
      set G := eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (c.strip x h))
      have hv1 : ‖TauCeti.W1p.value (u - v)‖ₑ ≤ ENNReal.ofReal h * G := by
        rw [Lp.enorm_def]
        refine (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hval).trans ?_
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet, hrestr, eLpNorm_norm]
        exact hstrip
        all_goals exact (Lp.stronglyMeasurable _).aestronglyMeasurable
      have hv2 : ‖TauCeti.W1p.gradient (u - v)‖ₑ ≤ (1 + ENNReal.ofReal (C * m * h)) * G := by
        rw [Lp.enorm_def]
        refine (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hgr).trans ?_
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet, hrestr]
        refine (eLpNorm_add_le (f := fun z => ‖TauCeti.W1p.gradient u z‖)
          (g := fun z => C * m * ‖TauCeti.W1p.value u z‖) hp1).trans ?_
        have hcm : (fun z => C * m * ‖TauCeti.W1p.value u z‖) =
            (C * m) • fun z => ‖TauCeti.W1p.value u z‖ := rfl
        rw [hcm, eLpNorm_const_smul, eLpNorm_norm, eLpNorm_norm, add_mul, one_mul]
        refine add_le_add_right ?_ _
        refine (mul_le_mul_right hstrip _).trans_eq ?_
        rw [← mul_assoc, Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
        all_goals exact (Lp.stronglyMeasurable _).aestronglyMeasurable
      have hChm : C * m * h = 10 * C / 4 := by
        rw [hdef]
        field_simp
      calc ‖u - v‖ₑ ≤ ‖TauCeti.W1p.value (u - v)‖ₑ + ‖TauCeti.W1p.gradient (u - v)‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add
              (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _)
        _ ≤ ENNReal.ofReal h * G + (1 + ENNReal.ofReal (C * m * h)) * G := add_le_add hv1 hv2
        _ ≤ ENNReal.ofReal (2 + 10 * C / 4) * G := by
            rw [← add_mul, hChm]
            refine mul_le_mul_left ?_ _
            have hh1' : h ≤ 1 := by
              rw [hdef, div_le_iff₀ (by positivity)]
              linarith
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
              ← ENNReal.ofReal_add hh0.le (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
  -- let `m → ∞`
  set m0 := max (40 / c.radius) 3
  have hseq : ∀ k : ℕ, ∃ v ∈ w1p0Submodule volume Ω p,
      ‖u - v‖ₑ ≤ ENNReal.ofReal (2 + 10 * C / 4) * eLpNorm (TauCeti.W1p.gradient u) p
        (volume.restrict (c.strip x (10 / (4 * (m0 + k))))) := fun k =>
    key (m0 + k) ((le_max_left _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      ((le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
  choose v hv0 hvu using hseq
  have hm0 : 0 < m0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hh : Tendsto (fun k : ℕ => 10 / (4 * (m0 + k))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have : Tendsto (fun k : ℕ => 4 * (m0 + k)) atTop atTop :=
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
      exact this.const_div_atTop 10
    · change (0 : ℝ) < 10 / (4 * (m0 + k))
      positivity
  have hG := (tendsto_eLpNorm_strip_gradient hp hc u).comp hh
  have hlim : Tendsto (fun k => ‖u - v k‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => zero_le)
      hvu
    simpa using ENNReal.Tendsto.const_mul hG (Or.inr ENNReal.ofReal_ne_top)
  have hvlim : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simp only [Function.comp_apply, ENNReal.toReal_zero] at this
    refine this.congr fun k => ?_
    rw [Function.comp_apply, toReal_enorm, norm_sub_rev]
  exact (w1p0Submodule volume Ω p).isClosed.mem_of_tendsto hvlim (Eventually.of_forall hv0)

end AnalysisBase.Sobolev