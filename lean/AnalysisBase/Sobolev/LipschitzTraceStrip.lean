/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceAverage

/-!
# Functions of zero trace are small near the boundary

Let `c` be a Lipschitz chart fitting `Ω` at `x`, and `S_h` the strip of height `h` above the base
set (`LipschitzChart.strip`). For `u ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, with trace zero,

`‖u‖_{Lᵖ(S_h)} ≤ h ‖∇u‖_{Lᵖ(S_h)}`        (`eLpNorm_strip_le_of_trace_eq_zero`).

This is estimate (9) in the proof of Evans, *Partial Differential Equations*, 2nd ed., §5.5,
Theorem 2, Step 2, read in the chart: for a function of class `C¹`,
`|F(y, s)| ≤ |F(y, 0)| + ∫_0^h |DF(y, τ)| dτ` for `0 < s ≤ h`, and Minkowski's and Hölder's
inequalities give `‖F‖_{Lᵖ(S_h)} ≤ h^{1/p} ‖F(·, 0)‖_{Lᵖ(Y)} + h ‖DF‖_{Lᵖ(S_h)}`; for `u` it
follows by density, the boundary term being controlled by the trace.

## Main results

* `lintegral_rpow_Ioc_le`: Hölder's inequality `(∫_0^h g)^p ≤ h^(p-1) ∫_0^h g^p`.
* `eLpNorm_strip_le_of_contDiff`, `eLpNorm_strip_le_of_trace_eq_zero`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions Topology Gradient

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains AnalysisBase.Domains.LipschitzChart

variable {n : ℕ}

/-- Hölder's inequality on an interval: `(∫_0^h g)^p ≤ h^(p-1) ∫_0^h g^p` for `1 ≤ p`. -/
theorem lintegral_rpow_Ioc_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p)
    {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ t in Ioc 0 h, g t) ^ p ≤ ENNReal.ofReal h ^ (p - 1) * ∫⁻ t in Ioc 0 h, g t ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  have hq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 h)) hq
    (f := g) (g := fun _ => 1) hg.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul,
    Real.volume_Ioc, sub_zero] at h1
  have hp0 : 0 < p := by linarith
  calc (∫⁻ t in Ioc 0 h, g t) ^ p
      ≤ ((∫⁻ t in Ioc 0 h, g t ^ p) ^ (1 / p) * ENNReal.ofReal h ^ (1 / (p / (p - 1)))) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0.le
    _ = ENNReal.ofReal h ^ (p - 1) * ∫⁻ t in Ioc 0 h, g t ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp

section Strip

variable {c : LipschitzChart n} {x : Ambient (n + 1)}

/-- Integrals over the strip as integrals for the product measure on `Y × (0, h]`. -/
theorem lintegral_strip_eq_prod {f : Ambient (n + 1) → ℝ≥0∞} (hf : Measurable f) (h : ℝ) :
    ∫⁻ w in c.strip x h, f w =
      ∫⁻ q, f (c.chartCoord q) ∂((volume : Measure (Ambient n × ℝ)).restrict
        (c.baseSet x ×ˢ Ioc 0 h)) := by
  rw [strip, ← c.measurePreserving_chartCoord.setLIntegral_comp_emb
    c.measurableEmbedding_chartCoord]

/-- **The strip estimate for `C¹` functions**: `‖F‖_{Lᵖ(S_h)} ≤ (h ∫_Y |F(y,0)|^p)^{1/p} +
h ‖DF‖_{Lᵖ(S_h)}`. -/
theorem lintegral_strip_rpow_le_of_contDiff {F : Ambient (n + 1) → ℝ} (hF : ContDiff ℝ 1 F)
    {r : ℝ} (hr : 1 ≤ r) {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ w in c.strip x h, ‖F w‖ₑ ^ r) ^ (1 / r) ≤
      (ENNReal.ofReal h * ∫⁻ y in c.baseSet x, ‖F (c.chartCoord (y, 0))‖ₑ ^ r) ^ (1 / r) +
        ENNReal.ofReal h * (∫⁻ w in c.strip x h, ‖fderiv ℝ F w‖ₑ ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  set Y := c.baseSet x
  set I := Ioc (0 : ℝ) h
  have hY : MeasurableSet Y := isOpen_baseSet.measurableSet
  set μ := (volume : Measure (Ambient n × ℝ)).restrict (Y ×ˢ I)
  have hμ : μ = (volume.restrict Y).prod (volume.restrict I) := by
    simp only [μ]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hQ : Continuous c.chartCoord := c.continuous_chartCoord
  have hQ0 : Continuous fun y : Ambient n => c.chartCoord (y, 0) :=
    hQ.comp (continuous_id.prodMk continuous_const)
  have hDF : Continuous fun w => fderiv ℝ F w := hF.continuous_fderiv one_ne_zero
  set A : Ambient n × ℝ → ℝ≥0∞ := fun q => ‖F (c.chartCoord (q.1, 0))‖ₑ
  set D : Ambient n × ℝ → ℝ≥0∞ := fun q => ‖fderiv ℝ F (c.chartCoord q)‖ₑ
  have hDm : Measurable D := (hDF.comp hQ).measurable.enorm
  set B : Ambient n × ℝ → ℝ≥0∞ := fun q => ∫⁻ τ in I, D (q.1, τ)
  have hAm : Measurable A := (hF.continuous.comp (hQ0.comp continuous_fst)).measurable.enorm
  have hBm : Measurable B := by
    have : Measurable fun y : Ambient n => ∫⁻ τ, D (y, τ) ∂(volume.restrict I) :=
      hDm.lintegral_prod_right'
    exact this.comp measurable_fst
  -- pointwise: `|F(y, s)| ≤ |F(y, 0)| + ∫_0^h |DF(y, τ)| dτ`
  have hpt : ∀ᵐ q ∂μ, ‖F (c.chartCoord q)‖ₑ ≤ (A + B) q := by
    filter_upwards [ae_restrict_mem (hY.prod measurableSet_Ioc)] with q hq
    obtain ⟨y, s⟩ := q
    have hs : s ∈ I := hq.2
    have h1 := enorm_sub_le_lintegral_line hF (c.chartCoord (y, 0)) (chartUp c.motion)
      (norm_chartUp c.motion) hs.1.le
    rw [zero_smul, add_zero, ← c.chartCoord_eq_add] at h1
    simp_rw [← c.chartCoord_eq_add] at h1
    calc ‖F (c.chartCoord (y, s))‖ₑ
        ≤ ‖F (c.chartCoord (y, 0))‖ₑ + ‖F (c.chartCoord (y, s)) - F (c.chartCoord (y, 0))‖ₑ := by
          calc ‖F (c.chartCoord (y, s))‖ₑ
              = ‖F (c.chartCoord (y, 0)) + (F (c.chartCoord (y, s)) - F (c.chartCoord (y, 0)))‖ₑ
                := by rw [add_sub_cancel]
            _ ≤ _ := enorm_add_le _ _
      _ ≤ A (y, s) + B (y, s) :=
          add_le_add_right (h1.trans (lintegral_mono_set (Ioc_subset_Ioc_right hs.2))) _
  have hS : ∀ f : Ambient (n + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ w in c.strip x h, f w = ∫⁻ q, f (c.chartCoord q) ∂μ :=
    fun f hf => lintegral_strip_eq_prod hf h
  rw [hS _ (hF.continuous.measurable.enorm.pow_const r)]
  -- the two pieces
  have hA : ∫⁻ q, A q ^ r ∂μ = ENNReal.ofReal h * ∫⁻ y in Y, ‖F (c.chartCoord (y, 0))‖ₑ ^ r := by
    rw [hμ, lintegral_prod _ ((hAm.pow_const r).aemeasurable)]
    simp only [A, setLIntegral_const, Real.volume_Ioc, sub_zero, I]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [mul_comm]
  have hB : ∫⁻ q, B q ^ r ∂μ ≤
      ENNReal.ofReal h ^ r * ∫⁻ w in c.strip x h, ‖fderiv ℝ F w‖ₑ ^ r := by
    rw [hμ, lintegral_prod _ ((hBm.pow_const r).aemeasurable),
      hS _ ((hDF.measurable.enorm).pow_const r), hμ, lintegral_prod _ ((hDm.pow_const r).aemeasurable),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun y => ?_
    simp only [B, setLIntegral_const, Real.volume_Ioc, sub_zero, I]
    calc (∫⁻ τ in Ioc 0 h, D (y, τ)) ^ r * ENNReal.ofReal h
        ≤ ENNReal.ofReal h ^ (r - 1) * (∫⁻ τ in Ioc 0 h, D (y, τ) ^ r) * ENNReal.ofReal h :=
          mul_le_mul_left (lintegral_rpow_Ioc_le (hDm.comp measurable_prodMk_left) hr hh) _
      _ = ENNReal.ofReal h ^ r * ∫⁻ τ in Ioc 0 h, D (y, τ) ^ r := by
          rcases eq_or_lt_of_le hh with rfl | hpos
          · simp [ENNReal.zero_rpow_of_pos hr0]
          · rw [mul_comm, ← mul_assoc]
            congr 1
            conv_rhs => rw [show r = 1 + (r - 1) by ring]
            rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top,
              ENNReal.rpow_one]
  calc (∫⁻ q, ‖F (c.chartCoord q)‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ q, (A + B) q ^ r ∂μ) ^ (1 / r) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hpt] with q hq
        exact ENNReal.rpow_le_rpow hq hr0.le
    _ ≤ (∫⁻ q, A q ^ r ∂μ) ^ (1 / r) + (∫⁻ q, B q ^ r ∂μ) ^ (1 / r) :=
        ENNReal.lintegral_Lp_add_le hAm.aemeasurable hBm.aemeasurable hr
    _ ≤ _ := by
        rw [hA]
        refine add_le_add_right ((ENNReal.rpow_le_rpow hB (by positivity)).trans_eq ?_) _
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

end Strip

section ZeroTrace

variable {c : LipschitzChart n} {x : Ambient (n + 1)}
variable {Ω : Opens (Ambient (n + 1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `∫_Y |g(y, 0)|^p dy ≤ C ‖g‖^p_{Lᵖ(σ)}`, in the form used below. -/
theorem lintegral_baseSet_rpow_le {C : ℝ≥0∞}
    (hbase : ∀ g : Ambient (n + 1) → ℝ≥0∞, Measurable g →
      ∫⁻ y in c.baseSet x, g (c.chartCoord (y, 0)) ≤
        C * ∫⁻ z, g z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))))
    (hp : p ≠ ⊤) (f : Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))) :
    (∫⁻ y in c.baseSet x, ‖f (c.chartCoord (y, 0))‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
      C ^ (1 / p.toReal) * ‖f‖ₑ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (Lp.aestronglyMeasurable f), ← ENNReal.mul_rpow_of_nonneg _ _
    (by positivity)]
  exact ENNReal.rpow_le_rpow (hbase _ ((Lp.stronglyMeasurable f).measurable.enorm.pow_const _))
    (by positivity)

set_option maxHeartbeats 4000000 in
-- a long proof with several `Lᵖ` coercions; it elaborates in one block
/-- **Functions of zero trace are small near the boundary** (Evans, §5.5, Theorem 2, proof,
estimate (9)): if `Tu = 0`, then `‖u‖_{Lᵖ(S_h)} ≤ h ‖∇u‖_{Lᵖ(S_h)}` for `0 ≤ h ≤ r / 2`. -/
theorem eLpNorm_strip_le_of_trace_eq_zero (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) (hp : p ≠ ⊤)
    (hc : c.Fits (Ω : Set (Ambient (n + 1))) x) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ c.radius / 2)
    (u : W1p volume Ω p) (hu : lipschitzTrace hb hΩ p u = 0) :
    eLpNorm (TauCeti.W1p.value u) p (volume.restrict (c.strip x h)) ≤
      ENNReal.ofReal h * eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict (c.strip x h)) := by
  haveI := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r := p.toReal
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp hp1
  set S := c.strip x h
  have hSΩ : S ⊆ (Ω : Set (Ambient (n + 1))) := (strip_subset hc hh).trans inter_subset_left
  have hSm : MeasurableSet S := measurableSet_strip h
  obtain ⟨Cb, hCb, hbase⟩ := exists_lintegral_baseSet_le_boundaryMeasure hc
  -- `Lᵖ(S)` norms are bounded by `Lᵖ(Ω)` norms
  have hres : ∀ {E : Type} [NormedAddCommGroup E] (f : Ambient (n + 1) → E),
      eLpNorm f p (volume.restrict S) ≤ eLpNorm f p (volume.restrict (Ω : Set (Ambient (n + 1))))
      := fun f => eLpNorm_mono_measure _ (Measure.restrict_mono hSΩ le_rfl)
  obtain ⟨φ, hφ⟩ := exists_seq_testToW1p_tendsto hb hΩ hp u
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = ENNReal.ofReal h * eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict S) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞, M = 1 + (ENNReal.ofReal h * Cb) ^ (1 / r) * ‖(lipschitzTrace hb hΩ p)‖ₑ + ENNReal.ofReal h := ⟨_, rfl⟩
  have hM : M ≠ ⊤ := by
    rw [hMdef]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCb))
      enorm_ne_top⟩, ENNReal.ofReal_ne_top⟩
  have hbound : ∀ k, eLpNorm (TauCeti.W1p.value u) p (volume.restrict S) ≤
      a + M * ‖testToW1p Ω p (φ k) - u‖ₑ := by
    intro k
    generalize φ k = ψ
    have hψ1 : ContDiff ℝ 1 (ψ : Ambient (n + 1) → ℝ) := ψ.contDiff.of_le (by simp)
    -- the smooth estimate, in `eLpNorm` form
    have hsm := lintegral_strip_rpow_le_of_contDiff (c := c) (x := x) hψ1 hr1 h0
    rw [← eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp ψ.continuous.aestronglyMeasurable,
      ← eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
        (ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable] at hsm
    -- the boundary term: `ψ = (lipschitzTrace hb hΩ p) ((testToW1p Ω p ψ) - u)` on the boundary
    have hbd : (ENNReal.ofReal h * ∫⁻ y in c.baseSet x,
        ‖(ψ : Ambient (n + 1) → ℝ) (c.chartCoord (y, 0))‖ₑ ^ r) ^ (1 / r) ≤
        (ENNReal.ofReal h * Cb) ^ (1 / r) * (‖(lipschitzTrace hb hΩ p)‖ₑ * ‖(testToW1p Ω p ψ) - u‖ₑ) := by
      have hae : ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))),
          ‖(ψ : Ambient (n + 1) → ℝ) z‖ₑ ^ r = ‖(lipschitzTrace hb hΩ p) ((testToW1p Ω p ψ) - u) z‖ₑ ^ r := by
        have hu0 : ((lipschitzTrace hb hΩ p) u : Ambient (n + 1) → ℝ)
            =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] 0 := by
          rw [hu]
          exact Lp.coeFn_zero _ _ _
        filter_upwards [lipschitzTrace_testToW1p hb hΩ hp ψ,
          Lp.coeFn_sub ((lipschitzTrace hb hΩ p) (testToW1p Ω p ψ)) ((lipschitzTrace hb hΩ p) u),
          hu0] with z h1 h2 h3
        rw [map_sub, h2, Pi.sub_apply, ← h1, h3, Pi.zero_apply, sub_zero]
      calc (ENNReal.ofReal h * ∫⁻ y in c.baseSet x,
            ‖(ψ : Ambient (n + 1) → ℝ) (c.chartCoord (y, 0))‖ₑ ^ r) ^ (1 / r)
          ≤ (ENNReal.ofReal h * (Cb * ∫⁻ z, ‖(lipschitzTrace hb hΩ p) ((testToW1p Ω p ψ) - u) z‖ₑ ^ r
              ∂boundaryMeasure (Ω : Set (Ambient (n + 1))))) ^ (1 / r) := by
            refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by positivity)
            rw [← lintegral_congr_ae hae]
            exact hbase _ (ψ.continuous.measurable.enorm.pow_const r)
        _ = (ENNReal.ofReal h * Cb) ^ (1 / r) * ‖(lipschitzTrace hb hΩ p) ((testToW1p Ω p ψ) - u)‖ₑ := by
            rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Lp.enorm_def,
              eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (Lp.aestronglyMeasurable _)]
        _ ≤ _ := mul_le_mul_right (enorm_apply_le_enorm_mul (lipschitzTrace hb hΩ p) _) _
    -- the gradient term
    have hgr : eLpNorm (fderiv ℝ (ψ : Ambient (n + 1) → ℝ)) p (volume.restrict S) ≤
        eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict S) + ‖(testToW1p Ω p ψ) - u‖ₑ := by
      have hae : (fun w => ‖fderiv ℝ (ψ : Ambient (n + 1) → ℝ) w‖)
          =ᵐ[volume.restrict S] fun w => ‖TauCeti.W1p.gradient u w +
            TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u) w‖ := by
        refine ae_restrict_of_ae_restrict_of_subset hSΩ ?_
        filter_upwards [w1p_gradient_sub_ae (testToW1p Ω p ψ) u, gradient_testToW1p_ae (p := p) ψ]
          with w h1 h2
        rw [h1, Pi.sub_apply, h2, add_sub_cancel, gradient, LinearIsometryEquiv.norm_map]
      calc eLpNorm (fderiv ℝ (ψ : Ambient (n + 1) → ℝ)) p (volume.restrict S)
          = eLpNorm (fun w => TauCeti.W1p.gradient u w + TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u) w) p
              (volume.restrict S) :=
            eLpNorm_congr_norm_ae ((ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
              (((Lp.stronglyMeasurable _).add (Lp.stronglyMeasurable _)).aestronglyMeasurable) hae
        _ ≤ eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict S) +
              eLpNorm (TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u)) p (volume.restrict S) :=
            eLpNorm_add_le (f := ⇑(TauCeti.W1p.gradient u))
              (g := ⇑(TauCeti.W1p.gradient ((testToW1p Ω p ψ) - u))) hp1
        _ ≤ _ := by
            refine add_le_add_right ((hres _).trans ?_) _
            rw [← Lp.enorm_def]
            exact enorm_le_enorm_of_norm_le (TauCeti.W1p.norm_gradient_le _)
    -- the value term
    have hval : eLpNorm (TauCeti.W1p.value u) p (volume.restrict S) ≤
        ‖(testToW1p Ω p ψ) - u‖ₑ + eLpNorm (ψ : Ambient (n + 1) → ℝ) p (volume.restrict S) := by
      have hae : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict S]
          fun w => -TauCeti.W1p.value ((testToW1p Ω p ψ) - u) w + ψ w := by
        refine ae_restrict_of_ae_restrict_of_subset hSΩ ?_
        filter_upwards [TauCeti.W1p.value_sub_ae (testToW1p Ω p ψ) u, value_testToW1p_ae (p := p) ψ]
          with w h1 h2
        rw [h1, Pi.sub_apply, h2]
        ring
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_add_le (f := -⇑(TauCeti.W1p.value ((testToW1p Ω p ψ) - u)))
        (g := ⇑ψ) hp1).trans (add_le_add_left ?_ _)
      rw [eLpNorm_neg]
      refine (hres _).trans ?_
      rw [← Lp.enorm_def]
      exact enorm_le_enorm_of_norm_le (TauCeti.W1p.norm_value_le _)
    calc eLpNorm (TauCeti.W1p.value u) p (volume.restrict S)
        ≤ ‖(testToW1p Ω p ψ) - u‖ₑ + eLpNorm (ψ : Ambient (n + 1) → ℝ) p (volume.restrict S) := hval
      _ ≤ ‖(testToW1p Ω p ψ) - u‖ₑ + ((ENNReal.ofReal h * Cb) ^ (1 / r) * (‖(lipschitzTrace hb hΩ p)‖ₑ * ‖(testToW1p Ω p ψ) - u‖ₑ) +
            ENNReal.ofReal h * (eLpNorm (TauCeti.W1p.gradient u) p (volume.restrict S) +
              ‖(testToW1p Ω p ψ) - u‖ₑ)) :=
          add_le_add_right (hsm.trans (add_le_add hbd (mul_le_mul_right hgr _))) _
      _ = a + M * ‖(testToW1p Ω p ψ) - u‖ₑ := by
          rw [ha, hMdef]
          ring
  have hlim : Tendsto (fun k => a + M * ‖testToW1p Ω p (φ k) - u‖ₑ) atTop (𝓝 (a + M * 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hM))
    have := hφ.sub_const u
    rw [sub_self] at this
    have h2 := (continuous_enorm.tendsto 0).comp this
    rw [enorm_zero] at h2
    exact h2
  rw [mul_zero, add_zero] at hlim
  have hfin := ge_of_tendsto' hlim hbound
  rwa [ha] at hfin

end ZeroTrace

end AnalysisBase.Sobolev
