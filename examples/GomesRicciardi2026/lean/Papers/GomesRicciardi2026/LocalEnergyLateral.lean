/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.StrongRecovery
import Papers.GomesRicciardi2026.MassSlicesPairing
import AnalysisBase.BoundedVariation.BoxBVLateralBound

/-!
# The localized lateral term along a recovery sequence (packet P15, paper 2207)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

In `lem81` the paper says: since `u^n → u` in `L¹(W^{1,1})` the lateral traces converge, so
`∫_0^t ∫_{∂Ω} j u^n → ∫_0^t ∫_{∂Ω} j u` for every `t`. This is the trace inequality
`W^{1,1}(Ω) → L¹(∂Ω)` integrated in time (`HasBoxBV.lateral_L1_sub_le`, in the library) applied to
a `C¹` function and the limit. No weak compactness and no Hölder estimate up to the boundary is
used.

* `lateral_tendsto`: for a bounded weight `j` and a sequence of `C¹` functions with
  `v_k → v` in `L¹(Q_T)` and `∇v_k → ∇v` in `L^r(Q_T)`, `r ≥ 1`, the localized lateral integrals
  converge for every `t ∈ [0,T]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Lateral

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {j : SpaceTime (n + 1) → ℝ} {r : ℝ}

/-- A bounded weight against an integrable function, on a smaller measure. -/
theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {ν ν' : Measure α} (hν : ν ≤ ν')
    {w F : α → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hw : ∀ᵐ z ∂ν', |w z| ≤ C)
    (hF : Integrable F ν') :
    |∫ z, w z * F z ∂ν| ≤ C * ∫ z, |F z| ∂ν' := by
  have hwν : ∀ᵐ z ∂ν, |w z| ≤ C := (Measure.absolutelyContinuous_of_le hν).ae_le hw
  have h1 : |∫ z, w z * F z ∂ν| ≤ ∫ z, |w z * F z| ∂ν := abs_integral_le_integral_abs
  have hFν : Integrable F ν := hF.mono_measure hν
  have h2 : ∫ z, |w z * F z| ∂ν ≤ ∫ z, C * |F z| ∂ν := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (hFν.abs.const_mul C) ?_
    filter_upwards [hwν] with z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have h3 : ∫ z, C * |F z| ∂ν ≤ ∫ z, C * |F z| ∂ν' := by
    exact integral_mono_measure hν (Eventually.of_forall fun z => mul_nonneg hC0 (abs_nonneg _))
      (hF.abs.const_mul C)
  exact h1.trans (h2.trans (h3.trans_eq (integral_const_mul C _)))

/-- `L^p` convergence to zero gives `L¹` convergence of the integrals of the absolute value
(`p ≥ 1`, finite measure). -/
theorem tendsto_integral_abs_of_eLpNorm {μ : Measure (SpaceTime (n + 1))} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) {F : ℕ → SpaceTime (n + 1) → ℝ} (hF : ∀ k, AEStronglyMeasurable (F k) μ)
    (h : Tendsto (fun k => eLpNorm (F k) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, |F k z| ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => eLpNorm (F k) 1 μ) atTop (𝓝 0) := by
    have hle : ∀ k, eLpNorm (F k) 1 μ ≤ eLpNorm (F k) (ENNReal.ofReal p) μ *
        μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal) := fun k =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr hp) (hF k)
    have hc : Tendsto (fun k => eLpNorm (F k) (ENNReal.ofReal p) μ *
        μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal)) atTop (𝓝 0) := by
      have hne : μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
        refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
        rw [ENNReal.toReal_ofReal (by linarith)]
        simp only [ENNReal.toReal_one, div_one]
        have : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
        linarith
      simpa using ENNReal.Tendsto.mul_const h (Or.inr hne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun k => bot_le) hle
  have := tendsto_integral_norm_rpow_of_eLpNorm (p := 1) le_rfl hF
    (by simpa using h1)
  simpa [Real.norm_eq_abs] using this

/-- **The localized lateral term** (`lem81`, 2207): see the file header. -/
theorem lateral_tendsto (hr : 1 ≤ r) (hab : ∀ i, a i < b i) (hT : 0 < T)
    (hjm : AEStronglyMeasurable j (lateralMeasure a b T)) {C : ℝ}
    (hjC : ∀ᵐ z ∂(lateralMeasure a b T), |j z| ≤ C)
    (hC0 : 0 ≤ C) {d : RelaxedData (n + 1)}
    (hbv : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat) {v : ℕ → C1Cyl a b T}
    (h1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
      (𝓝 0))
    (hg : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i)
      (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0))
    {t : ℝ} (ht : t ≤ T) :
    Tendsto (fun k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b t)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b t))) := by
  classical
  set μ := cylMeasure a b T with hμ
  have hbvd := hbv.toHasBoxBV
  have hk : ∀ k, AnalysisBase.BoundedVariation.HasBoxBV a b T (v k).val (v k).grad
      ((cylMeasure a b T).withDensityᵥ (v k).dt) (fun x => (v k).val (0, x))
      (fun x => (v k).val (T, x)) (v k).val := fun k =>
    ((v k).isAnisoBV hab hT).toHasBoxBV
  have hdi : ∀ k, Integrable (fun z => (v k).val z - d.v z) μ := fun k =>
    ((hk k).integrable_u).sub hbvd.integrable_u
  have hdgi : ∀ k i, Integrable (fun z => (v k).grad z i - d.g z i) μ := fun k i =>
    ((hk k).integrable_g i).sub (hbvd.integrable_g i)
  have hF1 := tendsto_integral_abs_of_eLpNorm (μ := μ) (p := 1) le_rfl
    (fun k => (hdi k).aestronglyMeasurable) (by simpa using h1)
  have hFg : ∀ i, Tendsto (fun k => ∫ z, |(v k).grad z i - d.g z i| ∂μ) atTop (𝓝 0) :=
    fun i => tendsto_integral_abs_of_eLpNorm (μ := μ) hr
      (fun k => (hdgi k i).aestronglyMeasurable) (hg i)
  set K : ℝ := (AnalysisBase.Sobolev.BoxSobolev.lateralConst a b 1).toReal with hK
  set B : ℕ → ℝ := fun k => K * ((∫ z, |(v k).val z - d.v z| ∂μ) +
      ∑ i, ∫ z, |(v k).grad z i - d.g z i| ∂μ) with hB
  have hBt : Tendsto B atTop (𝓝 0) := by
    have := (hF1.add (tendsto_finsetSum Finset.univ fun i _ => hFg i)).const_mul K
    simpa using this
  have hlat : ∀ k, ∫ z, |(v k).val z - d.uLat z| ∂(lateralMeasure a b T) ≤ B k := fun k =>
    (hk k).lateral_L1_sub_le hab hbvd
  have hli : ∀ k, Integrable (fun z => (v k).val z - d.uLat z) (lateralMeasure a b T) := fun k =>
    (hk k).integrable_uLat.sub hbvd.integrable_uLat
  have hmono : lateralMeasure a b t ≤ lateralMeasure a b T := lateralMeasure_mono a b ht
  have hjt : Integrable (fun z => j z * d.uLat z) (lateralMeasure a b t) :=
    (hbvd.integrable_uLat.mono_measure hmono).bdd_mul (hjm.mono_measure hmono)
      ((Measure.absolutelyContinuous_of_le hmono).ae_le (hjC.mono fun z hz => by
        simpa [Real.norm_eq_abs] using hz))
  have hjk : ∀ k, Integrable (fun z => j z * (v k).val z) (lateralMeasure a b t) := fun k =>
    ((hk k).integrable_uLat.mono_measure hmono).bdd_mul (hjm.mono_measure hmono)
      ((Measure.absolutelyContinuous_of_le hmono).ae_le (hjC.mono fun z hz => by
        simpa [Real.norm_eq_abs] using hz))
  have hdist : ∀ k, |(∫ z, j z * (v k).val z ∂(lateralMeasure a b t)) -
      ∫ z, j z * d.uLat z ∂(lateralMeasure a b t)| ≤ C * B k := by
    intro k
    have e : (∫ z, j z * (v k).val z ∂(lateralMeasure a b t)) -
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) =
        ∫ z, j z * ((v k).val z - d.uLat z) ∂(lateralMeasure a b t) := by
      rw [← integral_sub (hjk k) hjt]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [mul_sub]
    rw [e]
    refine (abs_integral_mul_le hmono hC0 hjC (hli k)).trans ?_
    exact mul_le_mul_of_nonneg_left (hlat k) hC0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (by simpa using hBt.const_mul C)
  rw [Real.norm_eq_abs]
  exact hdist k

end Lateral

end GomesRicciardiChallenge
end
