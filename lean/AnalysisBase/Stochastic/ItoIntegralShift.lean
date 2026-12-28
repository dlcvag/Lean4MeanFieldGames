/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralW

/-! # The Itô integral restarted at a time `t`

Groundwork for Øksendal, *Stochastic Differential Equations*, (7.1.6) and Theorem 7.1.2 (the Markov
property of Itô diffusions; Exercise 2.12 is the statement on `B`).

The increments `B_{t+v} - B_{t+u}` of the restarted process are increments of `B`, so they are
independent of `ℱ_{t+u}`. That it is a pre-Brownian motion is Mathlib's `IsPreBrownianReal.shift`,
applied to each coordinate in dimension `m`, where the coordinates stay independent because each
restarted path is a measurable function of the path of the same coordinate of `B`.

For the integral, elementary processes `φ_n` on `[0, v]` for the filtration `r ↦ ℱ_{t+r}`
approximate `r ↦ f_{t+r}` in probability (`exists_elementary_tendsto_lintegral_sq_sub`). Moving each
generator `e 1_{[a, b)}` of `φ_n` to `e 1_{[t+a, t+b)}` gives elementary processes `ψ_n` on
`[t, t + v]` for `ℱ`, with `ψ_n(t + r) = φ_n(r)`. Lebesgue measure on `[t, t + v]` is the image of
Lebesgue measure on `[0, v]` under `r ↦ t + r`, by translation invariance on `ℝ`, so
`∫_t^{t+v} (ψ_n - f)² ds = ∫_0^v (φ_n(r) - f_{t+r})² dr`, and `ψ_n` approximates `f`. The integrals
of `φ_n` against `B_{t+·} - B_t` and of `ψ_n` against `B` are almost surely the same sum of terms
`e (B_{t+b} - B_{t+a})`. They tend in probability to the two sides of the equation
(`tendstoInMeasure_itoIntegralW`), and limits in probability agree almost surely.

## Main results

* `AnalysisBase.Stochastic.shiftFiltration`: the filtration `v ↦ ℱ_{t+v}`.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.shift`,
  `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.shift`: `v ↦ B_{t+v} - B_t` is a Brownian
  motion for it.
* `AnalysisBase.Stochastic.timeVolume_add_eq_map`: Lebesgue measure on `[t, t + v]` is the image of
  Lebesgue measure on `[0, v]` under `r ↦ t + r`.
* `AnalysisBase.Stochastic.itoIntegralW_shift_ae`: `∫_t^{t+v} f dB = ∫_0^v f_{t+r} d(B_{t+r} - B_t)`
  almost surely. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The filtration seen from time `t`**: `v ↦ ℱ_{t+v}`. -/
def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    Filtration ℝ≥0 mΩ where
  seq v := ℱ (t + v)
  mono' _ _ h := ℱ.mono (by gcongr)
  le' v := ℱ.le (t + v)

/-- **A real Brownian motion restarted at time `t`** (Øksendal, Exercise 2.12): if `B` is a real
pre-Brownian motion for `ℱ`, then `v ↦ B_{t+v} - B_t` is one for `v ↦ ℱ_{t+v}`. -/
theorem IsFilteredPreBrownianReal.shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) :
    IsFilteredPreBrownianReal (fun v ω ↦ B (t + v) ω - B t ω) (shiftFiltration ℱ t) P := by
  refine ⟨hB.toIsPreBrownianReal.shift t, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · exact (hB.adapted (t + v)).sub ((hB.adapted t).mono (ℱ.mono le_self_add) le_rfl)
  · simp only [sub_sub_sub_cancel_right]
    exact hB.indep_sub (t + u) (t + v) (by gcongr)

/-- **An `m`-dimensional Brownian motion restarted at time `t`** (Øksendal, Exercise 2.12): if `B`
is an `m`-dimensional pre-Brownian motion for `ℱ`, then `v ↦ B_{t+v} - B_t` is one for
`v ↦ ℱ_{t+v}`. -/
theorem IsFilteredPreBrownianMotion.shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (t : ℝ≥0) :
    IsFilteredPreBrownianMotion (fun v ω ↦ B (t + v) ω - B t ω) (shiftFiltration ℱ t) P := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · simpa using (hB.isFilteredPreBrownianReal_coord i).toIsPreBrownianReal.shift t
  · -- the path of a coordinate of `B_{t+·} - B_t` is a function of the path of that coordinate
    exact hB.iIndepFun_coord.comp (fun _ (p : ℝ≥0 → ℝ) v ↦ p (t + v) - p t)
      fun _ ↦ measurable_pi_iff.mpr fun v ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  · exact (hB.adapted (t + v)).sub ((hB.adapted t).mono (ℱ.mono le_self_add) le_rfl)
  · simp only [sub_sub_sub_cancel_right]
    exact hB.indep_sub (t + u) (t + v) (by gcongr)

/-- Lebesgue measure on `[t, t + v]` is the image of Lebesgue measure on `[0, v]` under
`r ↦ t + r`. -/
theorem timeVolume_add_eq_map (t v : ℝ≥0) :
    timeVolume t (t + v) = (timeVolume 0 v).map fun r ↦ t + r := by
  ext s hs
  -- on `ℝ`, the measure of `s ∩ [t, t + v]` is that of its preimage under `x ↦ t + x`
  rw [Measure.map_apply (measurable_const_add t) hs, timeVolume, timeVolume,
    Measure.restrict_apply hs, Measure.restrict_apply (measurable_const_add t hs),
    measurableEmbedding_coe_nnreal'.comap_apply, measurableEmbedding_coe_nnreal'.comap_apply,
    ← measure_preimage_add volume (t : ℝ) (((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Icc t (t + v)))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, ⟨hrs, hr1, hr2⟩, hrx⟩
    obtain ⟨q, rfl⟩ := exists_add_of_le hr1
    rw [NNReal.coe_add] at hrx
    exact ⟨q, ⟨hrs, zero_le, le_of_add_le_add_left hr2⟩, add_left_cancel hrx⟩
  · rintro ⟨q, ⟨hqs, -, hq2⟩, rfl⟩
    exact ⟨t + q, ⟨hqs, le_self_add, by gcongr⟩, NNReal.coe_add t q⟩

/-- The translation `r ↦ t + r` of the time axis is a measurable embedding. -/
private lemma measurableEmbedding_const_add_nnreal (t : ℝ≥0) :
    MeasurableEmbedding fun r : ℝ≥0 ↦ t + r :=
  (measurable_const_add t).measurableEmbedding (add_right_injective t)

section Generator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {t v : ℝ≥0}

/-- The generator `e 1_{[t+a, t+b)}` for `ℱ`, from a generator `e 1_{[a, b)}` for `r ↦ ℱ_{t+r}`. -/
private def ElementaryGen.translate (g : ElementaryGen (shiftFiltration ℱ t) 0 v) :
    ElementaryGen ℱ t (t + v) where
  a := t + g.a
  b := t + g.b
  e := g.e
  le_a := le_self_add
  a_le_b := add_le_add_right g.a_le_b t
  b_le := add_le_add_right g.b_le t
  measurable_e := g.measurable_e
  bounded_e := g.bounded_e

/-- The process of `g.translate` at time `t + r` is the process of `g` at time `r`. -/
private lemma ElementaryGen.translate_process (g : ElementaryGen (shiftFiltration ℱ t) 0 v)
    (r : ℝ≥0) (ω : Ω) : g.translate.process (t + r) ω = g.process r ω := by
  simp only [ElementaryGen.process, ElementaryGen.translate, Set.indicator_apply, Set.mem_Ico,
    add_le_add_iff_left, add_lt_add_iff_left, Pi.one_apply]

/-- The integral of `g.translate` against `B` is the integral of `g` against `r ↦ B_{t+r} - B_t`. -/
private lemma ElementaryGen.translate_integrand (g : ElementaryGen (shiftFiltration ℱ t) 0 v)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    g.translate.e ω * (B g.translate.b ω - B g.translate.a ω) =
      g.e ω * ((B (t + g.b) ω - B t ω) - (B (t + g.a) ω - B t ω)) := by
  rw [sub_sub_sub_cancel_right]
  rfl

end Generator

/-- **The Itô integral restarted at time `t`** (Øksendal, (7.1.6)): for a real Brownian motion `B`
for `ℱ` and a process `f` such that `(r, ω) ↦ f_{t+r}(ω)` is of the class `W(0, v)` for the
filtration `r ↦ ℱ_{t+r}`, `∫_t^{t+v} f dB = ∫_0^v f_{t+r} dW_r` almost surely, with
`W_r = B_{t+r} - B_t`. -/
theorem itoIntegralW_shift_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) (t v : ℝ≥0)
    {f : ℝ≥0 → Ω → ℝ} (hf : (fun r ω ↦ f (t + r) ω) ∈ itoClassW (shiftFiltration ℱ t) P 0 v) :
    itoIntegralW B ℱ P t (t + v) f =ᵐ[P]
      itoIntegralW (fun r ω ↦ B (t + r) ω - B t ω) (shiftFiltration ℱ t) P 0 v
        (fun r ω ↦ f (t + r) ω) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hfm, hfa, hf2⟩ := hf
  have hft : ∀ ω, Measurable fun r ↦ f (t + r) ω := fun ω ↦ hfm.comp measurable_prodMk_right
  -- elementary processes `φ n` on `[0, v]` approximate `r ↦ f (t + r)`
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hfm hfa hf2
  -- the elementary processes `ψ n` on `[t, t + v]`, with `ψ n (t + r) = φ n r`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → (ElementaryGen ℱ t (t + v) →₀ ℝ), ∀ n, ψ n =
      (φ n).mapDomain ElementaryGen.translate := ⟨_, fun _ ↦ rfl⟩
  have hproc : ∀ n r ω, ((ψ n).sum fun g c ↦ c * g.process (t + r) ω) =
      (φ n).sum fun g c ↦ c * g.process r ω := by
    intro n r ω
    rw [hψ n, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finsupp.sum_congr fun g _ ↦ by rw [ElementaryGen.translate_process]
  -- the integrals of `φ n` against `B_{t+·} - B_t` and of `ψ n` against `B` agree almost surely
  have hint : ∀ n, ⇑(elementaryIntegral (fun r ω ↦ B (t + r) ω - B t ω) (shiftFiltration ℱ t)
      P 0 v (φ n)) =ᵐ[P] ⇑(elementaryIntegral B ℱ P t (t + v) (ψ n)) := by
    intro n
    filter_upwards [elementaryIntegral_ae_eq hB (ψ n), elementaryIntegral_ae_eq (hB.shift t) (φ n)]
      with ω h₁ h₂
    rw [h₁, h₂, hψ n, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
      (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finsupp.sum_congr fun g _ ↦ by rw [ElementaryGen.translate_integrand]
  -- `ψ n` is as far from `f` on `[t, t + v]` as `φ n` is from `r ↦ f (t + r)` on `[0, v]`
  have hdist : ∀ n ω, ∫⁻ s, ENNReal.ofReal ((((ψ n).sum fun g c ↦ c * g.process s ω) -
      f s ω) ^ 2) ∂(timeVolume t (t + v)) = ∫⁻ r, ENNReal.ofReal ((((φ n).sum fun g c ↦
        c * g.process r ω) - f (t + r) ω) ^ 2) ∂(timeVolume 0 v) := by
    intro n ω
    rw [timeVolume_add_eq_map, (measurableEmbedding_const_add_nnreal t).lintegral_map]
    simp only [hproc]
  have hψf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ s,
      ENNReal.ofReal ((((ψ n).sum fun g c ↦ c * g.process s ω) - f s ω) ^ 2)
        ∂(timeVolume t (t + v))}) atTop (𝓝 0) := by
    simpa only [hdist] using hφ
  have hfs : ∀ ω, AEMeasurable (fun s ↦ f s ω) (timeVolume t (t + v)) := fun ω ↦ by
    rw [timeVolume_add_eq_map, (measurableEmbedding_const_add_nnreal t).aemeasurable_map_iff]
    exact (hft ω).aemeasurable
  -- so the two Itô integrals are limits in probability of the same sequence
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_itoIntegralW hB le_self_add hfs hψf)
    ((tendstoInMeasure_itoIntegralW (hB.shift t) zero_le (fun ω ↦ (hft ω).aemeasurable)
      hφ).congr_left hint)

end AnalysisBase.Stochastic
