/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowthIntegrability

/-!
# The boundary extension at zero density

The positive-density values of the Hamiltonian have a finite supremum, `Hfin`. By antitonicity in
the density this supremum is the right limit at zero density, and the flux `m • DpH` tends to
zero there. Lasry–Lions monotonicity then extends to the closed density half-space, with the
extensions `Hfin` and `simpleFlux`, which are jointly continuous on nonnegative densities.
-/

open MeasureTheory Filter Set Topology

namespace MFG.Systems.PowerGrowth

/-- At positive density the finite extension retains the original Hamiltonian. -/
theorem Hfin_of_pos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : 0 < m) : Hfin H x p m = H x p m := by
  simp [Hfin, hm]

/-- The finite extension is constant on nonpositive densities. -/
theorem Hfin_of_nonpos {d : ℕ} (H : Point d → Point d → ℝ → ℝ)
    (x p : Point d) {m : ℝ} (hm : m ≤ 0) : Hfin H x p m = Hfin H x p 0 := by
  simp [Hfin, not_lt.mpr hm]

/-- Positive-density values have a finite upper bound, uniformly in density. -/
theorem hamiltonian_bddAbove {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, BddAbove (H x p '' Ioi 0) := by
  filter_upwards [hamiltonian_antitone hmon,
    hamiltonian_upper hmon.toRegularityH hpow] with x ha hu
  intro p
  refine ⟨((3 * (d : ℝ) + 1) * hpow.C) * (‖p‖ ^ hpow.α + 2), ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  have hC : 0 ≤ (3 * (d : ℝ) + 1) * hpow.C :=
    mul_nonneg (by positivity) hpow.hC.le
  by_cases hm1 : m ≤ 1
  · have hpow1 : m ^ hpow.β ≤ 1 := by
      simpa using Real.rpow_le_rpow hm.le hm1 hpow.hβ.le
    exact (hu p m hm).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · exact (ha p (by norm_num) hm (le_of_not_ge hm1)).trans (by
      have h := hu p 1 zero_lt_one
      rw [Real.one_rpow] at h
      nlinarith)

/-- The positive-density Hamiltonian has the finite right limit specified by `Hfin`. -/
theorem tendsto_hamiltonian_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p,
      Tendsto (H x p) (𝓝[>] (0 : ℝ)) (𝓝 (Hfin H x p 0)) := by
  filter_upwards [hamiltonian_antitone hmon, hamiltonian_bddAbove hmon hpow] with x ha hb
  intro p
  simpa [Hfin] using (ha p).tendsto_nhdsGT (hb p)

/-- Antitonicity in density extends to the closed half-line. -/
theorem hamiltonian_fin_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (Hfin H x p) (Ici 0) := by
  filter_upwards [hamiltonian_antitone hmon, hamiltonian_bddAbove hmon hpow] with x ha hb
  intro p m hm n hn hmn
  change 0 ≤ m at hm
  change 0 ≤ n at hn
  rcases hm.eq_or_lt with rfl | hm
  · rcases hn.eq_or_lt with rfl | hn
    · exact le_rfl
    · simpa [Hfin, hn] using le_csSup (hb p) (mem_image_of_mem (H x p) hn)
  · have hn' : 0 < n := hm.trans_le hmn
    simpa [Hfin, hm, hn'] using ha p hm hn' hmn

/-- Absolute polynomial growth remains valid at zero density. -/
theorem hamiltonian_fin_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      |Hfin H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
  filter_upwards [tendsto_hamiltonian_zero hmon hpow,
    hamiltonian_abs hmon.toRegularityH hpow] with x ht hb
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · have hlim := (Real.continuous_rpow_const hpow.hβ.le).tendsto (0 : ℝ)
    exact le_of_tendsto_of_tendsto (ht p).abs
      ((tendsto_const_nhds.add (hlim.mono_left nhdsWithin_le_nhds)).add_const 1 |>.const_mul _)
      (by filter_upwards [self_mem_nhdsWithin] with m hm using hb p m hm)
  · simpa [Hfin, hm] using hb p m hm

/-- The coercive lower Hamiltonian bound remains valid at zero density. -/
theorem hamiltonian_fin_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖p‖ ^ hpow.α / hpow.C - hpow.C * (m ^ hpow.β + 1) ≤ Hfin H x p m := by
  filter_upwards [tendsto_hamiltonian_zero hmon hpow, hpow.H_lower] with x ht hb
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · have hlim := (Real.continuous_rpow_const hpow.hβ.le).tendsto (0 : ℝ)
    exact le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub ((hlim.mono_left nhdsWithin_le_nhds).add_const 1 |>.const_mul _))
      (ht p) (by filter_upwards [self_mem_nhdsWithin] with m hm using hb p m hm)
  · simpa [Hfin, hm] using hb p m hm

private instance cubeMeasure_finite_boundary (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- The finite Hamiltonian along measurable fields is measurable, including at zero density. -/
theorem aestronglyMeasurable_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x => Hfin H x (Du x) (m x)) (cubeMeasure d) := by
  classical
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let positive : ℕ → Field d := fun n x => if 0 < m x then m x else step n
  have hs : NullMeasurableSet {x | 0 < m x} (cubeMeasure d) :=
    nullMeasurableSet_lt aemeasurable_const hm.aemeasurable
  have hseq : ∀ n, AEStronglyMeasurable
      (fun x => H x (Du x) (positive n x)) (cubeMeasure d) := by
    intro n
    have hpositive : AEStronglyMeasurable (positive n) (cubeMeasure d) :=
      hm.restrict.piecewise hs aestronglyMeasurable_const
    apply aestronglyMeasurable_hamiltonian hmon.toRegularityH hpositive hDu
    filter_upwards with x
    change 0 < if 0 < m x then m x else 1 / ((n : ℝ) + 1)
    split_ifs with hx
    · exact hx
    · positivity
  apply aestronglyMeasurable_of_tendsto_ae atTop hseq
  filter_upwards [tendsto_hamiltonian_zero hmon hpow] with x hx
  by_cases hmx : 0 < m x
  · simp [positive, Hfin, hmx]
  · have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
    simpa [Function.comp_def, positive, Hfin, hmx] using (hx (Du x)).comp hstep

/-- The finite Hamiltonian of nonnegative densities belongs to the dual density space. -/
theorem memLp_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => Hfin H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) := by
  have hp := MemLp.of_eval hDu
  have hp' : MemLp Du
      (ENNReal.ofReal (hpow.α * ((hpow.β + 1) / (hpow.β + 1 - 1))))
      (cubeMeasure d) := by
    simpa [gammaBar, mul_div_assoc] using hp
  have hOne : MemLp (fun _ : Point d => (1 : ℝ))
      (ENNReal.ofReal ((hpow.β + 1) / (hpow.β + 1 - 1))) (cubeMeasure d) :=
    memLp_const 1
  have hH := aestronglyMeasurable_Hfin hmon hpow hm.aestronglyMeasurable
    hp.aestronglyMeasurable
  have hC : 0 ≤ (3 * (d : ℝ) + 1) * hpow.C :=
    mul_nonneg (by positivity) hpow.hC.le
  have h := AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth hpow.hα
    (betaBar_gt_one hpow.hβ) hC hp' hm hOne hH (by
      filter_upwards [hamiltonian_fin_abs hmon hpow, hmnonneg] with x hx hmx
      simpa [betaBar, abs_of_nonneg hmx] using hx (Du x) (m x) hmx)
  simpa [betaBar, betaBar'] using h

/-- The finite Hamiltonian paired with an admissible density is integrable. -/
theorem integrable_Hfin_mul {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    {ν : Field d}
    (hν : MemLp ν (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => Hfin H x (Du x) (m x) * ν x) (cubeMeasure d) := by
  let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
  exact (memLp_Hfin hmon hpow hm hDu hmnonneg).integrable_mul hν

/-- The canonical extended flux belongs to the dual gradient space. -/
theorem memLp_simpleFlux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    MemLp (fun x => simpleFlux DpH x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) := by
  classical
  let positive : Field d := fun x => if 0 < m x then m x else 1
  have hs : NullMeasurableSet {x | 0 < m x} (cubeMeasure d) :=
    nullMeasurableSet_lt aemeasurable_const hm.aestronglyMeasurable.aemeasurable
  have hpositive : MemLp positive (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d) :=
    (hm.restrict _).piecewise hs (memLp_const 1)
  have hpos : ∀ᵐ x ∂cubeMeasure d, 0 < positive x := by
    filter_upwards with x
    dsimp [positive]
    split_ifs with hx
    · exact hx
    · norm_num
  have hf := (memLp_flux hreg hpow hpositive hDu hpos).indicator hs
  convert hf using 1
  funext x
  by_cases hx : 0 < m x <;> simp [simpleFlux, positive, Set.indicator, hx]

/-- Each coordinate of the canonical extended flux has the dual gradient exponent. -/
theorem memLp_simpleFlux_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) (i : Fin d) :
    MemLp (fun x => simpleFlux DpH x (Du x) (m x) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hpow.α hpow.β))) (cubeMeasure d) := by
  exact (memLp_simpleFlux hreg hpow hm hDu).eval i

/-- The canonical extended flux paired with an admissible gradient is integrable. -/
theorem integrable_simpleFlux_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (simpleFlux DpH x (Du x) (m x)) (Dw x))
      (cubeMeasure d) := by
  let := (ofReal_gammaBar_holderConjugate hpow.hα hpow.hβ).symm
  exact integrable_finsetSum _ fun i _ =>
    (memLp_simpleFlux_component hreg hpow hm hDu i).integrable_mul (hDw i)

/-- The simple-power flux tends to zero at zero density, for every fixed
momentum on one full-measure set. -/
theorem tendsto_flux_zero {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => m • DpH x p m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  filter_upwards [flux_growth hpow] with x hg
  intro p
  have he : 0 < hpow.β - hpow.β / hpow.α + 1 := by
    have := div_lt_self hpow.hβ hpow.hα
    linarith
  have hm : Tendsto (fun m : ℝ => m) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hb := (((hm.mul_const (‖p‖ ^ (hpow.α - 1))).add
    (hm.rpow_const_nhds_zero he)).add hm).const_mul hpow.C
  simp only [zero_mul, zero_add, mul_zero] at hb
  exact squeeze_zero_norm' (by
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact hg p m hm) hb

/-- Lasry–Lions monotonicity extends to the closed density half-space. -/
theorem monotone_boundary {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-Hfin H x p₁ m₁ + Hfin H x p₂ m₂) * (m₁ - m₂) +
        dotProduct (simpleFlux DpH x p₁ m₁ - simpleFlux DpH x p₂ m₂) (p₁ - p₂) := by
  filter_upwards [tendsto_hamiltonian_zero hmon hpow, tendsto_flux_zero hpow,
    hmon.continuous_H_pm, hmon.continuous_DpH_pm, hmon.monotone]
    with x hHzero hJzero hHcont hDcont hmono
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hop : IsOpen {pm : Point d × ℝ | 0 < pm.2} :=
    isOpen_lt continuous_const continuous_snd
  have hHlim : ∀ p m, 0 ≤ m →
      Tendsto (fun ε : ℝ => H x p (m + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (Hfin H x p m)) := by
    intro p m hm
    rcases hm.eq_or_lt with rfl | hm
    · simpa using hHzero p
    · have harg : Tendsto (fun ε : ℝ => (p, m + ε))
          (𝓝[>] (0 : ℝ)) (𝓝 (p, m)) := by
        simpa using (tendsto_const_nhds (x := p)).prodMk_nhds (hid.const_add m)
      have hc := (hHcont (p, m) hm).continuousAt (hop.mem_nhds hm)
      simpa only [Function.comp_def, Hfin_of_pos H x p hm] using hc.tendsto.comp harg
  have hJlim : ∀ p m, 0 ≤ m →
      Tendsto (fun ε : ℝ => (m + ε) • DpH x p (m + ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (simpleFlux DpH x p m)) := by
    intro p m hm
    rcases hm.eq_or_lt with rfl | hm
    · simpa [simpleFlux] using hJzero p
    · have harg : Tendsto (fun ε : ℝ => (p, m + ε))
          (𝓝[>] (0 : ℝ)) (𝓝 (p, m)) := by
        simpa using (tendsto_const_nhds (x := p)).prodMk_nhds (hid.const_add m)
      have hc := (hDcont (p, m) hm).continuousAt (hop.mem_nhds hm)
      have hm' : Tendsto (fun ε : ℝ => m + ε) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
        simpa using hid.const_add m
      simpa only [Function.comp_def, simpleFlux, hm, ite_true] using
        hm'.smul (hc.tendsto.comp harg)
  intro p₁ m₁ p₂ m₂ hm₁ hm₂
  have hdot : Continuous (fun z : Point d => dotProduct z (p₁ - p₂)) :=
    continuous_id.dotProduct continuous_const
  have hl := (((hHlim p₁ m₁ hm₁).neg.add (hHlim p₂ m₂ hm₂)).mul_const (m₁ - m₂)).add
    ((hdot.tendsto _).comp ((hJlim p₁ m₁ hm₁).sub (hJlim p₂ m₂ hm₂)))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hm₁' : 0 < m₁ + ε := by linarith
  have hm₂' : 0 < m₂ + ε := by linarith
  simpa only [Function.comp_def, add_sub_add_right_eq_sub] using
    hmono p₁ (m₁ + ε) p₂ (m₂ + ε) hm₁' hm₂'

/-- The zero-extended flux is jointly continuous on nonnegative densities. -/
theorem continuousOn_simpleFlux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => simpleFlux DpH x pm.1 pm.2)
        {pm | 0 ≤ pm.2} := by
  filter_upwards [flux_growth hpow, hreg.continuous_DpH_pm] with x hg hc
  intro pm hpm
  have he : 0 < hpow.β - hpow.β / hpow.α + 1 := by
    have := div_lt_self hpow.hβ hpow.hα
    linarith
  by_cases hm : 0 < pm.2
  · have hop : IsOpen {pm : Point d × ℝ | 0 < pm.2} :=
      isOpen_lt continuous_const continuous_snd
    have hcont := continuous_snd.continuousAt.smul ((hc pm hm).continuousAt (hop.mem_nhds hm))
    apply ContinuousAt.continuousWithinAt
    apply hcont.congr_of_eventuallyEq
    filter_upwards [hop.mem_nhds hm] with qm hqm
    simp [simpleFlux, hqm]
  · have hm0 : pm.2 = 0 := le_antisymm (le_of_not_gt hm) hpm
    change Tendsto _ _ _
    simp only [simpleFlux, hm, ite_false]
    have hpcont : ContinuousAt (fun qm : Point d × ℝ => ‖qm.1‖ ^ (hpow.α - 1)) pm :=
      continuous_fst.norm.continuousAt.rpow_const (Or.inr (by linarith [hpow.hα]))
    have hb := ((continuous_snd.continuousAt.mul hpcont).add
      (continuous_snd.continuousAt.rpow_const (Or.inr he.le))).add
        continuous_snd.continuousAt
    have hb' := (hb.const_mul hpow.C).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {qm : Point d × ℝ | 0 ≤ qm.2}))
    simp only [Pi.add_apply, Pi.mul_apply, hm0, zero_mul, Real.zero_rpow he.ne',
      zero_add, mul_zero] at hb'
    apply squeeze_zero_norm' _ hb'
    filter_upwards [self_mem_nhdsWithin] with qm hqm
    by_cases hpos : 0 < qm.2
    · simpa [hpos] using hg qm.1 qm.2 hpos
    · have hz : qm.2 = 0 := le_antisymm (le_of_not_gt hpos) hqm
      simp [hz, Real.zero_rpow he.ne']

/-- Every density slice of the finite Hamiltonian is convex in momentum. -/
theorem hamiltonian_fin_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ,
      ConvexOn ℝ univ (fun p => Hfin H x p m) := by
  filter_upwards [hamiltonian_convex hmon, tendsto_hamiltonian_zero hmon hpow] with x hc ht
  have hzero : ConvexOn ℝ univ (fun p => Hfin H x p 0) := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    have hlim := le_of_tendsto_of_tendsto (ht (a • p + b • q))
      (((ht p).const_mul a).add ((ht q).const_mul b)) (by
        filter_upwards [self_mem_nhdsWithin] with m hm
        simpa only [smul_eq_mul] using (hc m hm).2 (mem_univ p) (mem_univ q) ha hb hab)
    simpa only [smul_eq_mul] using hlim
  intro m
  by_cases hm : 0 < m
  · simpa only [Hfin_of_pos H x _ hm] using hc m hm
  · simpa only [Hfin_of_nonpos H x _ (le_of_not_gt hm)] using hzero

/-- Finiteness and convexity give continuity in momentum, including at zero density. -/
theorem continuous_Hfin_momentum {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m : ℝ, Continuous (fun p => Hfin H x p m) := by
  filter_upwards [hamiltonian_fin_convex hmon hpow] with x hx
  intro m
  exact continuousOn_univ.mp ((hx m).continuousOn isOpen_univ)

/-- The finite Hamiltonian is jointly continuous on the closed density half-space. -/
theorem continuousOn_Hfin {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d,
      ContinuousOn (fun pm : Point d × ℝ => Hfin H x pm.1 pm.2)
        {pm | 0 ≤ pm.2} := by
  filter_upwards [continuous_Hfin_momentum hmon hpow, hamiltonian_fin_antitone hmon hpow,
    tendsto_hamiltonian_zero hmon hpow, hmon.continuous_H_pm] with x hp ha ht hc
  intro pm hpm
  by_cases hm : 0 < pm.2
  · have hop : IsOpen {pm : Point d × ℝ | 0 < pm.2} :=
      isOpen_lt continuous_const continuous_snd
    have hcont := (hc pm hm).continuousAt (hop.mem_nhds hm)
    apply ContinuousAt.continuousWithinAt
    apply hcont.congr_of_eventuallyEq
    filter_upwards [hop.mem_nhds hm] with qm hqm
    exact Hfin_of_pos H x qm.1 hqm
  · have hm0 : pm.2 = 0 := le_antisymm (le_of_not_gt hm) hpm
    change Tendsto (fun qm : Point d × ℝ => Hfin H x qm.1 qm.2) _
      (𝓝 (Hfin H x pm.1 pm.2))
    rw [hm0]
    apply tendsto_order.mpr
    constructor
    · intro a hlt
      obtain ⟨t, hat, htpos⟩ := ((ht pm.1).eventually (lt_mem_nhds hlt) |>.and
        self_mem_nhdsWithin).exists
      have hslice : a < Hfin H x pm.1 t := by
        simpa only [Hfin_of_pos H x pm.1 htpos] using hat
      have hlow := ((hp t).comp continuous_fst).tendsto pm |>.eventually
        (lt_mem_nhds hslice)
      have hsmall := continuous_snd.tendsto pm |>.eventually
        (gt_mem_nhds (show pm.2 < t by simpa only [hm0] using htpos))
      filter_upwards [self_mem_nhdsWithin, hlow.filter_mono nhdsWithin_le_nhds,
        hsmall.filter_mono nhdsWithin_le_nhds] with qm hqm hl hs
      exact hl.trans_le (ha qm.1 hqm htpos.le hs.le)
    · intro b hlt
      have hupp := ((hp 0).comp continuous_fst).tendsto pm |>.eventually
        (gt_mem_nhds hlt)
      filter_upwards [self_mem_nhdsWithin, hupp.filter_mono nhdsWithin_le_nhds]
        with qm hqm hu
      exact (ha qm.1 (by simp) hqm hqm).trans_lt hu

end MFG.Systems.PowerGrowth
