/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthOperator

/-!
# Hemicontinuity of the mean-field game operator under power growth

The operator integrand is continuous along segments of nonnegative densities, and dominated by a
fixed integrable function. Dominated convergence gives continuity of the pairing along every
segment, which is hemicontinuity of `A` on `K`.
-/

open MeasureTheory Filter Set
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

/-- Every operator integrand is continuous along segments with nonnegative densities. -/
theorem operator_integrand_segment_continuous {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₀ m₁ u₀ u₁ V η ν : ℝ) (p₀ p₁ q : Point d),
      0 ≤ m₀ → 0 ≤ m₁ →
      ContinuousOn (fun t : ℝ =>
        (-((1 - t) * u₀ + t * u₁) -
          Hfin H x ((1 - t) • p₀ + t • p₁) ((1 - t) * m₀ + t * m₁) + V) * η +
        dotProduct (simpleFlux DpH x ((1 - t) • p₀ + t • p₁)
          ((1 - t) * m₀ + t * m₁)) q +
        (((1 - t) * m₀ + t * m₁) - 1) * ν) (Icc 0 1) := by
  filter_upwards [continuousOn_Hfin hmon hpow,
    continuousOn_simpleFlux hmon.toRegularityH hpow] with x hH hJ
  intro m₀ m₁ u₀ u₁ V η ν p₀ p₁ q hm₀ hm₁
  have hm : Continuous (fun t : ℝ => (1 - t) * m₀ + t * m₁) := by fun_prop
  have hp : Continuous (fun t : ℝ => (1 - t) • p₀ + t • p₁) := by fun_prop
  have hu : Continuous (fun t : ℝ => (1 - t) * u₀ + t * u₁) := by fun_prop
  have hmap : MapsTo
      (fun t : ℝ => ((1 - t) • p₀ + t • p₁, (1 - t) * m₀ + t * m₁))
      (Icc 0 1) {pm : Point d × ℝ | 0 ≤ pm.2} := by
    intro t ht
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hm₀) (mul_nonneg ht.1 hm₁)
  have hH' := hH.comp (hp.prodMk hm).continuousOn hmap
  have hJ' := hJ.comp (hp.prodMk hm).continuousOn hmap
  have hdot : Continuous (fun p : Point d => dotProduct p q) :=
    continuous_id.dotProduct continuous_const
  exact (((hu.continuousOn.neg.sub hH').add continuousOn_const).mul
    continuousOn_const).add (hdot.comp_continuousOn hJ') |>.add
      ((hm.continuousOn.sub continuousOn_const).mul continuousOn_const)

private lemma norm_segment_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) • a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
  calc
    _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    _ ≤ ‖a‖ + ‖b‖ := add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (norm_nonneg _) ht.2)

private instance cubeMeasure_finite_hemi (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Dominated convergence gives continuity of the integrated operator pairing along segments. -/
theorem continuousOn_integral_operator_segment {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    {m₀ m₁ u₀ u₁ V η ν : Field d} {p₀ p₁ q : Gradient d}
    (hm₀ : MemLp m₀ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hm₁ : MemLp m₁ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hu₀ : MemLp u₀ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hu₁ : MemLp u₁ (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hη : MemLp η (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d))
    (hν : MemLp ν (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d))
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hpow.α hpow.β)) (cubeMeasure d))
    (hn₀ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₀ x)
    (hn₁ : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m₁ x) :
    ContinuousOn (fun t : ℝ => ∫ x,
      (-((1 - t) * u₀ x + t * u₁ x) -
        Hfin H x ((1 - t) • p₀ x + t • p₁ x) ((1 - t) * m₀ x + t * m₁ x) + V x) *
        η x +
      dotProduct (simpleFlux DpH x ((1 - t) • p₀ x + t • p₁ x)
        ((1 - t) * m₀ x + t * m₁ x)) (q x) +
      (((1 - t) * m₀ x + t * m₁ x) - 1) * ν x ∂cubeMeasure d) (Icc 0 1) := by
  have hα := hpow.hα
  have hβ := hpow.hβ
  have hCpos := hpow.hC
  let P : Field d := fun x => ‖p₀ x‖ + ‖p₁ x‖
  let M : Field d := fun x => |m₀ x| + |m₁ x|
  let B : Field d := fun x =>
    (P x ^ hpow.α + M x ^ hpow.β + 1) * |η x| +
      M x * (P x ^ (hpow.α - 1) + M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) *
        ‖q x‖
  let C : ℝ := (4 * (d : ℝ) + 1) * hpow.C
  let bound : Field d := fun x => C * B x +
    (|u₀ x| + |u₁ x| + |V x|) * |η x| + (M x + 1) * |ν x|
  have hB : Integrable B (cubeMeasure d) := by
    have h := AnalysisBase.Lp.integrable_mfg_segment_majorant hpow.hα
      (betaBar_gt_one hpow.hβ)
      (by simpa [gammaBar, betaBar, mul_div_assoc] using hp₀)
      (by simpa [gammaBar, betaBar, mul_div_assoc] using hp₁)
      hm₀ hm₁ (memLp_const (1 : ℝ)) hη
      (by simpa [gammaBar, betaBar, mul_div_assoc] using hq)
    simpa [B, P, M, betaBar] using h
  have hbound : Integrable bound (cubeMeasure d) := by
    let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
    have hleft := ((hu₀.norm.add hu₁.norm).add hV.norm).integrable_mul hη.norm
    let := ofReal_betaBar_holderConjugate hpow.hβ
    have hright := ((hm₀.norm.add hm₁.norm).add (memLp_const (1 : ℝ))).integrable_mul
      hν.norm
    simpa [bound, M, Real.norm_eq_abs, Pi.add_def, Pi.mul_def] using
      ((hB.const_mul C).add hleft).add hright
  apply continuousOn_of_dominated (bound := bound) _ _ hbound _
  · intro t ht
    have hm := (hm₀.const_mul (1 - t)).add (hm₁.const_mul t)
    have hp := (hp₀.const_smul (1 - t)).add (hp₁.const_smul t)
    have hu := (hu₀.const_mul (1 - t)).add (hu₁.const_mul t)
    have hH := aestronglyMeasurable_Hfin hmon hpow hm.aestronglyMeasurable
      hp.aestronglyMeasurable
    have hdot := (integrable_simpleFlux_dotProduct hmon.toRegularityH hpow hm
      (fun i => hp.eval i) (fun i => hq.eval i)).aestronglyMeasurable
    exact (((hu.aestronglyMeasurable.neg.sub hH).add hV.aestronglyMeasurable).mul
      hη.aestronglyMeasurable).add hdot |>.add
      ((hm.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
        hν.aestronglyMeasurable)
  · intro t ht
    filter_upwards [hn₀, hn₁, hamiltonian_fin_abs hmon hpow, hpow.DpH_upper]
      with x hn₀ hn₁ hH hD
    let m : ℝ := (1 - t) * m₀ x + t * m₁ x
    let p : Point d := (1 - t) • p₀ x + t • p₁ x
    have hm : 0 ≤ m :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hn₀) (mul_nonneg ht.1 hn₁)
    have hM : 0 ≤ M x := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hP : 0 ≤ P x := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hmM : m ≤ M x := by
      simpa [m, M, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hm] using
        norm_segment_le (m₀ x) (m₁ x) ht
    have hpP : ‖p‖ ≤ P x := norm_segment_le (p₀ x) (p₁ x) ht
    have huU : |(1 - t) * u₀ x + t * u₁ x| ≤ |u₀ x| + |u₁ x| := by
      simpa [Real.norm_eq_abs, smul_eq_mul] using norm_segment_le (u₀ x) (u₁ x) ht
    have hδ : 0 ≤ (hpow.α - 1) / hpow.α * hpow.β := by
      have hα : 0 < hpow.α := lt_trans zero_lt_one hpow.hα
      positivity
    have hH' : |Hfin H x p m| ≤
        ((3 * (d : ℝ) + 1) * hpow.C) * (P x ^ hpow.α + M x ^ hpow.β + 1) := by
      apply (hH p m hm).trans
      gcongr
    have hJ' : ‖simpleFlux DpH x p m‖ ≤
        hpow.C * M x *
          (P x ^ (hpow.α - 1) + M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) := by
      by_cases hmpos : 0 < m
      · have hb := mul_le_mul_of_nonneg_left (hD p m hmpos) hm
        rw [simpleFlux, ite_eq_left hmpos, norm_smul, Real.norm_of_nonneg hm]
        apply hb.trans
        rw [drift_density_exponent hpow.hα]
        calc
          _ = hpow.C * m *
              (‖p‖ ^ (hpow.α - 1) + m ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) := by
            ring
          _ ≤ _ := by gcongr
      · rw [simpleFlux, ite_eq_right hmpos, norm_zero]
        positivity
    have hJdot : |dotProduct (simpleFlux DpH x p m) (q x)| ≤
        ((d : ℝ) * hpow.C) * (M x *
          (P x ^ (hpow.α - 1) + M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) *
          ‖q x‖) := by
      apply (abs_dotProduct_le _ _).trans
      calc
        _ ≤ (d : ℝ) *
            (hpow.C * M x *
              (P x ^ (hpow.α - 1) + M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1)) *
            ‖q x‖ := by gcongr
        _ = _ := by ring
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hCH : ((3 * (d : ℝ) + 1) * hpow.C) ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpow.hC.le]
    have hCJ : (d : ℝ) * hpow.C ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpow.hC.le]
    have hscalar : |-( (1 - t) * u₀ x + t * u₁ x) - Hfin H x p m + V x| ≤
        |u₀ x| + |u₁ x| + |V x| +
          ((3 * (d : ℝ) + 1) * hpow.C) * (P x ^ hpow.α + M x ^ hpow.β + 1) := by
      have hb := abs_add_le (-((1 - t) * u₀ x + t * u₁ x) - Hfin H x p m) (V x)
      have hb' := norm_sub_le (-((1 - t) * u₀ x + t * u₁ x)) (Hfin H x p m)
      simp only [Real.norm_eq_abs, abs_neg] at hb'
      linarith
    have hmone : |m - 1| ≤ M x + 1 := by
      have hb := norm_sub_le m 1
      simp only [Real.norm_eq_abs, abs_of_nonneg hm, abs_one] at hb
      linarith
    change |(-((1 - t) * u₀ x + t * u₁ x) - Hfin H x p m + V x) * η x +
      dotProduct (simpleFlux DpH x p m) (q x) + (m - 1) * ν x| ≤ bound x
    calc
      _ ≤ |(-((1 - t) * u₀ x + t * u₁ x) - Hfin H x p m + V x) * η x| +
          |dotProduct (simpleFlux DpH x p m) (q x)| + |(m - 1) * ν x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (|u₀ x| + |u₁ x| + |V x| +
          ((3 * (d : ℝ) + 1) * hpow.C) * (P x ^ hpow.α + M x ^ hpow.β + 1)) *
          |η x| + ((d : ℝ) * hpow.C) * (M x *
          (P x ^ (hpow.α - 1) + M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) *
          ‖q x‖) + (M x + 1) * |ν x| := by
        rw [abs_mul, abs_mul]
        gcongr
      _ ≤ bound x := by
        dsimp [bound, B]
        have h₁ := mul_le_mul_of_nonneg_right hCH
          (show 0 ≤ (P x ^ hpow.α + M x ^ hpow.β + 1) * |η x| by positivity)
        have h₂ := mul_le_mul_of_nonneg_right hCJ
          (show 0 ≤ M x * (P x ^ (hpow.α - 1) +
            M x ^ ((hpow.α - 1) / hpow.α * hpow.β) + 1) * ‖q x‖ by positivity)
        nlinarith
  · filter_upwards [operator_integrand_segment_continuous hmon hpow, hn₀, hn₁]
      with x hx hx₀ hx₁
    exact hx (m₀ x) (m₁ x) (u₀ x) (u₁ x) (V x) (η x) (ν x)
      (p₀ x) (p₁ x) (q x) hx₀ hx₁

/-- The mean-field game operator is hemicontinuous on nonnegative densities. -/
theorem isHemicontinuousOperator_A {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    AnalysisBase.Monotone.IsHemicontinuousOperator (K hpow) (A hmon hpow hV) := by
  intro w₀ hw₀ w₁ hw₁ z
  have hc := continuousOn_integral_operator_segment hmon hpow
    (memLp_densityRep hpow w₀) (memLp_densityRep hpow w₁)
    (memLp_valueRep_densityDual hpow w₀) (memLp_valueRep_densityDual hpow w₁)
    hV (memLp_densityRep hpow z) (memLp_valueRep_densityDual hpow z)
    (MemLp.of_eval (memLp_gradientRep hpow w₀))
    (MemLp.of_eval (memLp_gradientRep hpow w₁))
    (MemLp.of_eval (memLp_gradientRep hpow z))
    (densityRep_nonneg hpow hw₀) (densityRep_nonneg hpow hw₁)
  apply hc.congr
  intro t ht
  dsimp only
  rw [A_apply hmon hpow hV ((convex_K hpow) hw₀ hw₁
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))]
  apply integral_congr_ae
  filter_upwards [densityRep_segment hpow w₀ w₁ t,
    valueRep_segment hpow w₀ w₁ t, gradientRep_segment hpow w₀ w₁ t]
    with x hm hu hp
  simp only [hm, hu, hp, smul_eq_mul]

end MFG.Weak.PowerGrowth
