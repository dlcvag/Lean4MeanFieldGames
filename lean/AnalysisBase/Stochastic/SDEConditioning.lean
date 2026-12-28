/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.BrownianMotionCoordinates
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.FilteredBrownianMotionLaw
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.SDECoefficients

/-! # Solutions of stochastic differential equations under a conditional probability

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.1.2 (the Markov property of
Itô diffusions). Let `A` be an event of `ℱ_0` with `P(A) ≠ 0`.

**The Brownian motion.** `ℱ_0` is independent of the path of `B`
(`IsFilteredPreBrownianMotion.indep_zero_iSup`), so conditioning on `A` does not change the law of
the path, and being a pre-Brownian motion is a property of that law
(`IsPreBrownianMotion.of_map_eq`). For the increments, let `s ≤ t`, let the event `E` depend only on
`B_t - B_s`, and let `F ∈ ℱ_s`. Since `A ∈ ℱ_0 ⊆ ℱ_s`, `P(E ∩ F ∩ A) = P(E) P(F ∩ A)`. Dividing by
`P(A)` gives `P(E ∩ F | A) = P(E) P(F | A)`, and `P(E) = P(E | A)` since `E` is independent of `A`.

**The integral.** Let `Q ≤ c P`. Elementary processes `φ_n` approximate `f ∈ W(S, T)` in
`P`-probability, and so in `Q`-probability. The integrals `∫_S^T φ_n dB` are the same sums
`∑ c e (B_b - B_a)` under `P` and under `Q`. They tend to the integral of `f` under `P` in
`P`-probability, and so in `Q`-probability, and to the integral of `f` under `Q` in `Q`-probability
(`tendstoInMeasure_itoIntegralW`). Limits in probability agree almost surely.

**The solution.** Since `P(· | A) ≤ P(A)⁻¹ P`, almost sure statements and the bound
`E ∫_0^T |X_t|² dt < ∞` pass from `P` to `P(· | A)`. By linear growth the integrands `σ_ij(s, X_s)`
lie in `W(0, t)`, so their integrals against the coordinates of `B` are the same under both
measures, and the equation holds under `P(· | A)`.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.cond`: a Brownian motion for `ℱ` under `P` is
  one under `P(· | A)`.
* `AnalysisBase.Stochastic.itoIntegralW_ae_eq_of_le_smul`: the Itô integral on `W(S, T)` is the same
  under `P` and under a measure `Q ≤ c P`.
* `AnalysisBase.Stochastic.IsSDESolution.diffusion_mem_itoClassW`: the integrands `σ_ij(s, X_s)` of
  a solution lie in `W(0, t)`.
* `AnalysisBase.Stochastic.IsSDESolution.cond`: a solution under `P` is a solution under
  `P(· | A)`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- If `m₁` and `m₂` are independent, then `P(E | A) = P(E)` for `A ∈ m₁` and `E ∈ m₂`. -/
private lemma cond_apply_eq_of_indep {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (h : Indep m₁ m₂ P) (hm₁ : m₁ ≤ mΩ) {A E : Set Ω}
    (hA : MeasurableSet[m₁] A) (hPA : P A ≠ 0) (hE : MeasurableSet[m₂] E) : P[|A] E = P E := by
  rw [cond_apply (hm₁ A hA), (Indep_iff _ _ _).1 h A E hA hE, ← mul_assoc,
    ENNReal.inv_mul_cancel hPA (measure_ne_top P A), one_mul]

/-- If `m₁` and `m₂` are independent, they are independent under `P(· | A)` for `A ∈ m₂`. -/
private lemma indep_cond_of_measurableSet_right {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (h : Indep m₁ m₂ P) (hm₂ : m₂ ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[m₂] A) (hPA : P A ≠ 0) : Indep m₁ m₂ (P[|A]) := by
  refine (Indep_iff _ _ _).2 fun E F hE hF ↦ ?_
  rw [cond_apply_eq_of_indep h.symm hm₂ hA hPA hE, cond_apply (hm₂ A hA), cond_apply (hm₂ A hA),
    Set.inter_left_comm, (Indep_iff _ _ _).1 h E (A ∩ F) hE (hA.inter hF), mul_left_comm]

/-- **A Brownian motion under a conditional probability**: if `B` is an `m`-dimensional pre-Brownian
motion for `ℱ` under `P`, and `A` is an event of `ℱ_0` with `P(A) ≠ 0`, then `B` is an
`m`-dimensional pre-Brownian motion for `ℱ` under `P(· | A)`. -/
theorem IsFilteredPreBrownianMotion.cond {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hPA : P A ≠ 0) : IsFilteredPreBrownianMotion B ℱ (P[|A]) := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl
  have hpath : Measurable fun ω t ↦ B t ω := Measurable.of_eval hBm
  have hind : Indep (ℱ 0) (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) P := by
    rw [MeasurableSpace.comap_process_pi]
    exact hB.indep_zero_iSup
  refine ⟨hB.toIsPreBrownianMotion.of_map_eq hBm hBm ?_, hB.adapted, fun s t hst ↦
    indep_cond_of_measurableSet_right (hB.indep_sub s t hst) (ℱ.le s) (ℱ.mono zero_le A hA) hPA⟩
  -- the path of `B` has the same law under `P` and under `P(· | A)`
  ext E hE
  rw [Measure.map_apply hpath hE, Measure.map_apply hpath hE,
    cond_apply_eq_of_indep hind (ℱ.le 0) hA hPA ⟨E, hE, rfl⟩]

/-- If `Q ≤ c P` for a finite `c`, then `P(E_n) → 0` implies `Q(E_n) → 0`. -/
private lemma tendsto_measure_zero_of_le_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ ∞) (hQ : Q ≤ c • P) {s : ℕ → Set Ω}
    (hs : Tendsto (fun n ↦ P (s n)) atTop (𝓝 0)) : Tendsto (fun n ↦ Q (s n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ c * P (s n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hs (Or.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ (hQ (s n)).trans_eq (by rw [Measure.smul_apply, smul_eq_mul])

/-- **The Itô integral does not depend on the probability measure** (Øksendal, (3.3.1)): if `B` is
a real Brownian motion for `ℱ` under `P` and under `Q`, with `Q ≤ c P` for a finite `c`, then for a
process `f` of the class `W(S, T)` under `P`, the integrals `∫_S^T f dB` under `Q` and under `P`
agree `Q`-almost surely: both are limits in probability along the same elementary processes. -/
theorem itoIntegralW_ae_eq_of_le_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBQ : IsFilteredPreBrownianReal B ℱ Q) {c : ℝ≥0∞} (hc : c ≠ ∞) (hQ : Q ≤ c • P) {S T : ℝ≥0}
    (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P S T) :
    itoIntegralW B ℱ Q S T f =ᵐ[Q] itoIntegralW B ℱ P S T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hfm, hfa, hf2⟩ := hf
  have hft : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T) :=
    fun ω ↦ (hfm.comp measurable_prodMk_right).aemeasurable
  have hQP : Q ≪ P := hQ.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  -- elementary processes `φ n` approximate `f` in `P`-probability, and so in `Q`-probability
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hfm hfa hf2
  -- their integrals formed with `Q` tend in `Q`-probability to the integral under `Q`
  have hJQ : TendstoInMeasure Q (fun n ↦ ⇑(elementaryIntegral B ℱ Q S T (φ n))) atTop
      (itoIntegralW B ℱ Q S T f) :=
    tendstoInMeasure_itoIntegralW hBQ hST hft
      fun ε hε ↦ tendsto_measure_zero_of_le_smul hc hQ (hφ ε hε)
  -- and those formed with `P` tend in `P`-probability, so in `Q`-probability, to the one under `P`
  have hJP : TendstoInMeasure Q (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop
      (itoIntegralW B ℱ P S T f) := fun ε hε ↦
    tendsto_measure_zero_of_le_smul hc hQ (tendstoInMeasure_itoIntegralW hB hST hft hφ ε hε)
  -- both elementary integrals are the same pathwise sum, `Q`-almost surely
  have hPQ : ∀ n, ⇑(elementaryIntegral B ℱ P S T (φ n)) =ᵐ[Q]
      ⇑(elementaryIntegral B ℱ Q S T (φ n)) := fun n ↦
    (hQP.ae_eq (elementaryIntegral_ae_eq hB (φ n))).trans (elementaryIntegral_ae_eq hBQ (φ n)).symm
  exact tendstoInMeasure_ae_unique hJQ (hJP.congr_left hPQ)

/-- Under linear growth (5.2.1), the integrands `σ_ij(s, X_s)` of a solution lie in `W(0, t)`. -/
theorem IsSDESolution.diffusion_mem_itoClassW {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsSDESolution X b σ Z B ℱ P T) {t : ℝ≥0} (ht : t ≤ T) (i : Fin n) (j : Fin m) :
    (fun s ω ↦ σ s (X s ω) i j) ∈ itoClassW ℱ P 0 t := by
  have hσm : Measurable (Function.uncurry fun s x ↦ σ s x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hσC : ∀ s ≤ t, ∀ x, |σ s x i j| ≤ C * (1 + ‖x‖) := fun s hs x ↦ by
    refine (Real.abs_le_sqrt ?_).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC s (hs.trans ht) x))
    exact (Finset.single_le_sum (f := fun j ↦ σ s x i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ s x i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hle : timeVolume 0 t ≤ timeVolume 0 T :=
    Measure.restrict_mono (Set.Icc_subset_Icc_right ht) le_rfl
  have hXt : ∫⁻ ω, ∫⁻ s, ‖X s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P < ∞ :=
    (lintegral_mono fun ω ↦ lintegral_mono' hle le_rfl).trans_lt hX.lintegral_sq_lt_top
  exact mem_itoClassW_of_memLp (measurable_uncurry_comp_process hσm hX.measurable)
    (adapted_comp_process hσm hX.adapted) (memLp_comp_process_of_le hσm hX.measurable hσC hXt)

/-- **Solutions under a conditional probability**: let `σ` be measurable, and let `b` and `σ` have
linear growth (5.2.1) for `t ≤ T`. If `X` solves `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`,
`0 ≤ t ≤ T`, `X_0 = Z`, under `P`, and `A` is an event of `ℱ_0` with `P(A) ≠ 0`, then `X` solves it
under `P(· | A)`. -/
theorem IsSDESolution.cond {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsSDESolution X b σ Z B ℱ P T) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hPA : P A ≠ 0) : IsSDESolution X b σ Z B ℱ (P[|A]) T := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hc : (P A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hPA
  have hQ : P[|A] ≤ (P A)⁻¹ • P := by
    rw [ProbabilityTheory.cond]
    gcongr
    exact Measure.restrict_le_self
  refine ⟨hX.measurable, hX.adapted, cond_absolutelyContinuous.ae_le hX.ae_continuousOn, ?_,
    hX.measurable_drift, hX.adapted_drift,
    fun i ↦ cond_absolutelyContinuous.ae_le (hX.ae_lintegral_drift_lt_top i),
    fun i j ↦ ⟨(hX.mem_itoClassW i j).1, (hX.mem_itoClassW i j).2.1,
      cond_absolutelyContinuous.ae_le (hX.mem_itoClassW i j).2.2⟩, fun t ht i ↦ ?_⟩
  · calc ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P[|A]
        ≤ ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂((P A)⁻¹ • P) := lintegral_mono' hQ le_rfl
      _ = (P A)⁻¹ * ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P := lintegral_smul_measure _ _
      _ < ∞ := ENNReal.mul_lt_top hc.lt_top hX.lintegral_sq_lt_top
  · have hint : ∀ᵐ ω ∂P[|A], ∀ j,
        itoIntegralW (fun s ω ↦ B s ω j) ℱ (P[|A]) 0 t (fun s ω ↦ σ s (X s ω) i j) ω =
          itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) ω :=
      ae_all_iff.2 fun j ↦ itoIntegralW_ae_eq_of_le_smul (hB.isFilteredPreBrownianReal_coord j)
        ((hB.cond hA hPA).isFilteredPreBrownianReal_coord j) hc hQ zero_le
        (hX.diffusion_mem_itoClassW hσ hC ht i j)
    filter_upwards [cond_absolutelyContinuous.ae_eq (hX.ae_eq t ht i), hint] with ω h₁ h₂
    simp only [h₁, h₂]

end AnalysisBase.Stochastic
