/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoElementaryEstimate
import AnalysisBase.Lp.MeasureComplements

/-!
# The integrals of approximating elementary processes converge in probability

Øksendal, *Stochastic Differential Equations*, Section 3.3, before (3.3.1): for a real Brownian
motion `B` for a filtration `ℱ`, a process `f` and elementary processes `φ_n` on `[S, T]` with
`∫_S^T (φ_n - f)² dt → 0` in probability, the integrals `∫_S^T φ_n dB` converge in probability.

The proof follows Øksendal. By `(x - y)² ≤ 2 (x - z)² + 2 (y - z)²`, the processes `φ_n` are
Cauchy in probability for `∫_S^T (·)² dt`. By the estimate (3.3.1) for elementary processes
(`measure_abs_elementaryIntegral_ge_le`), applied to `φ_n - φ_m`, their integrals are Cauchy in
probability, and a sequence that is Cauchy in probability converges in probability
(`AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure`).

Each path `t ↦ f(t, ω)` is assumed almost everywhere measurable on `[S, T]`, as it is for
Øksendal's class `W(S, T)`, whose processes are jointly measurable. The assumption can't be dropped,
because `∫⁻` is the lower integral: if `f` is the indicator of a Bernstein set in `[S, T)` with
`S < T`, then `∫⁻ (φ_n - f)² = 0` for every `n` when `φ_n` alternates between `0` and
`1_{[S, T)}`, whose integrals `0` and `B_T - B_S` don't converge.

## Main results

* `AnalysisBase.Stochastic.exists_tendstoInMeasure_elementaryIntegral`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The path of an elementary process is measurable in time. -/
private lemma measurable_sum_process_time (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) :
    Measurable fun t ↦ φ.sum fun g c ↦ c * g.process t ω := by
  simp only [Finsupp.sum]
  exact Finset.measurable_sum _ fun g _ ↦
    (g.measurable_process.comp measurable_prodMk_right).const_mul _

/-- The process of a difference of elementary processes is the difference of their processes. -/
private lemma sum_process_sub (φ ψ : ElementaryGen ℱ S T →₀ ℝ) (t : ℝ≥0) (ω : Ω) :
    ((φ - ψ).sum fun g c ↦ c * g.process t ω) =
      (φ.sum fun g c ↦ c * g.process t ω) - ψ.sum fun g c ↦ c * g.process t ω :=
  Finsupp.sum_sub_index fun _ c₁ c₂ ↦ sub_mul c₁ c₂ _

/-- `(x - y)² ≤ 2 (x - z)² + 2 (y - z)²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_sub_le (x y z : ℝ) :
    ENNReal.ofReal ((x - y) ^ 2) ≤
      2 * ENNReal.ofReal ((x - z) ^ 2) + 2 * ENNReal.ofReal ((y - z) ^ 2) := by
  have h : (x - y) ^ 2 ≤ 2 * (x - z) ^ 2 + 2 * (y - z) ^ 2 := by
    nlinarith [sq_nonneg (x + y - 2 * z)]
  calc ENNReal.ofReal ((x - y) ^ 2) ≤ ENNReal.ofReal (2 * (x - z) ^ 2 + 2 * (y - z) ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal ((x - z) ^ 2) + 2 * ENNReal.ofReal ((y - z) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]

/-- `∫ (p - q)² ≤ 2 ∫ (p - h)² + 2 ∫ (q - h)²`, for `p` measurable and `h` almost everywhere
measurable. -/
private lemma lintegral_sq_sub_le {μ : Measure ℝ≥0} {p q h : ℝ≥0 → ℝ} (hp : Measurable p)
    (hh : AEMeasurable h μ) :
    ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ ≤
      2 * ∫⁻ t, ENNReal.ofReal ((p t - h t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((q t - h t) ^ 2) ∂μ := by
  calc ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ
      ≤ ∫⁻ t, (2 * ENNReal.ofReal ((p t - h t) ^ 2) +
          2 * ENNReal.ofReal ((q t - h t) ^ 2)) ∂μ :=
        lintegral_mono fun t ↦ ofReal_sq_sub_le _ _ _
    _ = _ := by
        have hm : AEMeasurable (fun t ↦ 2 * ENNReal.ofReal ((p t - h t) ^ 2)) μ :=
          ((hp.aemeasurable.sub hh).pow_const 2).ennreal_ofReal.const_mul 2
        rw [lintegral_add_left' hm, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]

end Helpers

/-- **The integrals of approximating elementary processes converge in probability** (Øksendal,
Section 3.3, before (3.3.1)): for a real Brownian motion `B` for `ℱ` and elementary processes `φ_n`
on `[S, T]` with `∫_S^T (φ_n - f)² dt → 0` in probability, the integrals `∫_S^T φ_n dB` converge in
probability to a measurable random variable. Each path `t ↦ f(t, ω)` is assumed almost everywhere
measurable on `[S, T]`, which can't be dropped, since `∫⁻` is the lower integral (see the module
docstring). -/
theorem exists_tendstoInMeasure_elementaryIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    {φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0)) :
    ∃ X : Ω → ℝ, Measurable X ∧
      TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X := by
  -- the sets where `∫_S^T (φ_n - f)² dt` is at least `δ`
  obtain ⟨A, hA, hAlim⟩ : ∃ A : ℝ → ℕ → Set Ω, (∀ δ n ω, ω ∈ A δ n ↔ ENNReal.ofReal δ ≤
      ∫⁻ t, ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)) ∧ ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P (A δ n)) atTop (𝓝 0) :=
    ⟨_, fun _ _ _ ↦ Iff.rfl, hφ⟩
  refine AnalysisBase.Lp.exists_tendstoInMeasure_of_cauchyInMeasure
    (fun n ↦ (Lp.stronglyMeasurable _).measurable) fun ε hε ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηtop : η = ⊤
  · exact Eventually.of_forall fun _ ↦ hηtop ▸ le_top
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη2top : η / 2 ≠ ⊤ := (ENNReal.half_le_self.trans_lt (lt_top_iff_ne_top.2 hηtop)).ne
  set δ : ℝ := ε ^ 2 * (η / 2).toReal with hδ
  have hδpos : 0 < δ := mul_pos (pow_pos hε 2) (ENNReal.toReal_pos hη2.ne' hη2top)
  have hδε : ENNReal.ofReal (δ / ε ^ 2) = η / 2 := by
    rw [hδ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.ne'), ENNReal.ofReal_toReal hη2top]
  -- eventually `P(A_{n}) + P(A_{m}) ≤ η / 2`
  have hlim : Tendsto (fun p : ℕ × ℕ ↦ P (A (δ / 4) p.1) + P (A (δ / 4) p.2)) atTop (𝓝 0) := by
    have h := hAlim (δ / 4) (by positivity)
    rw [← Filter.prod_atTop_atTop_eq]
    simpa using (h.comp tendsto_fst).add (h.comp tendsto_snd)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim _ hη2] with p hp
  -- the integral of the difference is the difference of the integrals
  have h1 : P {ω | ε ≤ |elementaryIntegral B ℱ P S T (φ p.1) ω -
      elementaryIntegral B ℱ P S T (φ p.2) ω|} =
      P {ω | ε ≤ |elementaryIntegral B ℱ P S T (φ p.1 - φ p.2) ω|} := by
    refine measure_congr ?_
    filter_upwards [Lp.coeFn_sub (elementaryIntegral B ℱ P S T (φ p.1))
      (elementaryIntegral B ℱ P S T (φ p.2))] with ω hω
    rw [map_sub, hω, Pi.sub_apply]
  -- where `∫_S^T (φ_n - φ_m)² dt > δ`, one of `∫_S^T (φ_n - f)² dt`, `∫_S^T (φ_m - f)² dt` is at
  -- least `δ / 4`
  have h2 : {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal
      (((φ p.1 - φ p.2).sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T)} ⊆
      A (δ / 4) p.1 ∪ A (δ / 4) p.2 := by
    intro ω hω
    have hω' : ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal
        (((φ p.1 - φ p.2).sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T) := hω
    rw [Set.mem_union, hA, hA]
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    simp only [sum_process_sub] at hω'
    refine absurd hω' (not_lt.2 ?_)
    calc ∫⁻ t, ENNReal.ofReal ((((φ p.1).sum fun g c ↦ c * g.process t ω) -
          (φ p.2).sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T)
        ≤ 2 * ∫⁻ t, ENNReal.ofReal ((((φ p.1).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T) +
          2 * ∫⁻ t, ENNReal.ofReal ((((φ p.2).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
            ∂(timeVolume S T) :=
          lintegral_sq_sub_le (measurable_sum_process_time _ ω) (hf ω)
      _ ≤ 2 * ENNReal.ofReal (δ / 4) + 2 * ENNReal.ofReal (δ / 4) :=
          add_le_add (mul_le_mul' le_rfl hcon.1.le) (mul_le_mul' le_rfl hcon.2.le)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  calc P {ω | ε ≤ |elementaryIntegral B ℱ P S T (φ p.1) ω -
        elementaryIntegral B ℱ P S T (φ p.2) ω|}
      = P {ω | ε ≤ |elementaryIntegral B ℱ P S T (φ p.1 - φ p.2) ω|} := h1
    _ ≤ P {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal
          (((φ p.1 - φ p.2).sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T)} +
        ENNReal.ofReal (δ / ε ^ 2) :=
        measure_abs_elementaryIntegral_ge_le hB hST _ hε hδpos.le
    _ ≤ P (A (δ / 4) p.1 ∪ A (δ / 4) p.2) + η / 2 := by
        rw [hδε]
        exact add_le_add (measure_mono h2) le_rfl
    _ ≤ P (A (δ / 4) p.1) + P (A (δ / 4) p.2) + η / 2 :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ η / 2 + η / 2 := add_le_add hp le_rfl
    _ = η := ENNReal.add_halves η

end AnalysisBase.Stochastic
