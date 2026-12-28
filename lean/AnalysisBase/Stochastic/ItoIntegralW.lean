/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoIntegralWConvergence
import AnalysisBase.Stochastic.ItoIntegralWUnique

/-!
# The Itô integral on the class `W(S, T)`

Øksendal, *Stochastic Differential Equations*, Section 3.3, Definition 3.3.2 and (3.3.1): the
class `W(S, T)` (`itoClassW`) contains `V(S, T)`; the integral `itoIntegralW` of `f` is the limit in
probability of `∫_S^T φ_n dB` along every sequence of elementary processes `φ_n` with
`∫_S^T (φ_n - f)² dt → 0` in probability; and on `V(S, T)` it agrees almost surely with the
integral `itoIntegral` of Definition 3.1.6.

The second statement combines the convergence of the integrals of approximating sequences
(`exists_tendstoInMeasure_elementaryIntegral`) with the uniqueness of their limits
(`ae_eq_of_tendstoInMeasure_elementaryIntegral`). For the third, elementary processes close to `f`
in `L²(dt ⊗ P)` approximate `f` in probability (Markov's inequality), and their integrals converge
to `itoIntegral f` in `L²(P)`, hence in probability.

## Main results

* `AnalysisBase.Stochastic.mem_itoClassW_of_memLp`
* `AnalysisBase.Stochastic.tendstoInMeasure_itoIntegralW`
* `AnalysisBase.Stochastic.itoIntegralW_ae_eq_itoIntegral`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **`V(S, T) ⊆ W(S, T)`** (Øksendal, Section 3.3): a jointly measurable adapted process that is
square integrable on `[S, T] × Ω` has `∫_S^T f² dt < ∞` almost surely, so it lies in the class
`W(S, T)` of Definition 3.3.2. -/
theorem mem_itoClassW_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    f ∈ itoClassW ℱ P S T := by
  refine ⟨hfm, hfa, ?_⟩
  have hmeas : Measurable fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (Function.uncurry f z ^ 2) :=
    (hfm.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ z, ENNReal.ofReal (Function.uncurry f z ^ 2) ∂((timeVolume S T).prod P) < ∞ :=
    hf.integrable_sq.lintegral_lt_top
  rw [lintegral_prod_symm _ hmeas.aemeasurable] at h1
  exact ae_lt_top (Measurable.lintegral_prod_left' hmeas) h1.ne

/-- **The Itô integral on `W(S, T)` is the limit along every approximating sequence** (Øksendal
(3.3.1)): for a real Brownian motion `B` for `ℱ` and elementary processes `φ_n` on `[S, T]` with
`∫_S^T (φ_n - f)² dt → 0` in probability, `∫_S^T φ_n dB → ∫_S^T f dB` in probability. The process
`f` is measurable in time for each `ω`, as in Øksendal's class `W`. -/
theorem tendstoInMeasure_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    {φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop
      (itoIntegralW B ℱ P S T f) := by
  obtain ⟨Y, -, hY⟩ := exists_tendstoInMeasure_elementaryIntegral hB hST hf hφ
  have hex : ∃ X : Ω → ℝ, ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ),
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0)) ∧
      TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X :=
    ⟨Y, φ, hφ, hY⟩
  rw [itoIntegralW, dite_eq_left hex]
  obtain ⟨φ', hφ', hX'⟩ := hex.choose_spec
  exact hY.congr_right (ae_eq_of_tendstoInMeasure_elementaryIntegral hB hST hf hφ hφ' hY hX')

/-- **On `V(S, T)` the two Itô integrals agree** (Øksendal, Section 3.3): for a real Brownian motion
`B` for `ℱ` and a jointly measurable adapted process `f` that is square integrable on
`[S, T] × Ω`, the integral (3.3.1) is almost surely the integral of Definition 3.1.6. -/
theorem itoIntegralW_ae_eq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    itoIntegralW B ℱ P S T f =ᵐ[P] itoIntegral B ℱ P S T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- the class of `f` lies in the closure of the elementary processes
  have hmem : hf.toLp _ ∈ elementaryClosure ℱ P S T := by
    rw [elementaryClosure_eq_itoClass]
    exact ⟨f, hfm, hfa, hf.coeFn_toLp⟩
  have happrox : ∀ n : ℕ, ∃ ψ : ElementaryGen ℱ S T →₀ ℝ,
      dist (hf.toLp _) (elementaryEmbedding ℱ P S T ψ) < 1 / ((n : ℝ) + 1) := by
    intro n
    have h := hmem
    rw [elementaryClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff] at h
    obtain ⟨y, hy, hd⟩ := h _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hy
    exact ⟨ψ, hd⟩
  choose φ hφ using happrox
  set pφ : ℕ → ℝ≥0 × Ω → ℝ := fun n z ↦ (φ n).sum fun g c ↦ c * g.process z.1 z.2 with hpφ
  have hpφm : ∀ n, Measurable (pφ n) := fun n ↦ by
    simp only [hpφ, Finsupp.sum]
    exact Finset.measurable_sum _ fun g _ ↦ g.measurable_process.const_mul _
  -- `E ∫_S^T (φ_n - f)² dt ≤ (1 / (n + 1))²`
  have hEX : ∀ n, ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((pφ n (t, ω) - f t ω) ^ 2) ∂(timeVolume S T) ∂P ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hedist : eLpNorm (⇑(hf.toLp _) - ⇑(elementaryEmbedding ℱ P S T (φ n))) 2
        ((timeVolume S T).prod P) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [← Lp.edist_def]
      exact edist_lt_ofReal.2 (hφ n)
    have hae : ⇑(hf.toLp _) - ⇑(elementaryEmbedding ℱ P S T (φ n))
        =ᵐ[(timeVolume S T).prod P] fun z ↦ f z.1 z.2 - pφ n z :=
      hf.coeFn_toLp.sub (elementaryEmbedding_ae_eq (φ n))
    rw [eLpNorm_congr_ae hae] at hedist
    have hsq := eLpNorm_two_sq_eq_lintegral (μ := (timeVolume S T).prod P)
      (u := fun z ↦ f z.1 z.2 - pφ n z) (hfm.sub (hpφm n)).aestronglyMeasurable
    have hprod : ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((pφ n (t, ω) - f t ω) ^ 2) ∂(timeVolume S T) ∂P =
        ∫⁻ z, ENNReal.ofReal ((f z.1 z.2 - pφ n z) ^ 2) ∂((timeVolume S T).prod P) := by
      rw [lintegral_prod_symm (fun z ↦ ENNReal.ofReal ((f z.1 z.2 - pφ n z) ^ 2))
        (((hfm.sub (hpφm n)).pow_const 2).ennreal_ofReal |>.aemeasurable)]
      refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
      congr 1
      ring
    rw [hprod, ← hsq]
    exact pow_le_pow_left₀ zero_le hedist.le 2
  -- so the `φ_n` approximate `f` in probability, by Markov's inequality
  have hφapprox : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)}) atTop (𝓝 0) := by
    intro ε hε
    have hc0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    have hXm : ∀ n, Measurable fun ω ↦
        ∫⁻ t, ENNReal.ofReal ((pφ n (t, ω) - f t ω) ^ 2) ∂(timeVolume S T) := fun n ↦
      Measurable.lintegral_prod_left' (f := fun z ↦ ENNReal.ofReal ((pφ n z - f z.1 z.2) ^ 2))
        (((hpφm n).sub hfm).pow_const 2).ennreal_ofReal
    have hPX : ∀ n, P {ω | ENNReal.ofReal ε ≤
        ∫⁻ t, ENNReal.ofReal ((pφ n (t, ω) - f t ω) ^ 2) ∂(timeVolume S T)} ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 / ENNReal.ofReal ε := fun n ↦
      (meas_ge_le_lintegral_div (hXm n).aemeasurable hc0 ENNReal.ofReal_ne_top).trans
        (ENNReal.div_le_div_right (hEX n) _)
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 / ENNReal.ofReal ε)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at this
      have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
      rw [zero_pow two_ne_zero] at h2
      have h3 := ENNReal.Tendsto.div_const h2 (Or.inr hc0)
      rwa [ENNReal.zero_div] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hPX
  -- the integrals of the `φ_n` converge to `itoIntegral f` in `L²(P)`
  have hL2 : Tendsto (fun n ↦ elementaryIntegral B ℱ P S T (φ n)) atTop
      (𝓝 (itoIntegral B ℱ P S T f)) := by
    have hI : itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T ⟨hf.toLp _, hmem⟩ := by
      rw [itoIntegral, dite_eq_left hf, dite_eq_left hmem]
    have hconv : Tendsto (fun n ↦ (⟨elementaryEmbedding ℱ P S T (φ n),
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (φ n))⟩ :
          elementaryClosure ℱ P S T)) atTop (𝓝 ⟨hf.toLp _, hmem⟩) := by
      rw [tendsto_subtype_rng, tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ by rw [dist_comm]; exact (hφ n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimI := ((itoIntegralCLM B ℱ P S T).continuous.tendsto _).comp hconv
    rw [hI]
    exact hlimI.congr fun n ↦ itoIntegralCLM_elementaryEmbedding hB (φ n)
  have hft : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T) := fun ω ↦
    (hfm.comp measurable_prodMk_right).aemeasurable
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_itoIntegralW hB hST hft hφapprox)
    (tendstoInMeasure_of_tendsto_Lp hL2)

end AnalysisBase.Stochastic
