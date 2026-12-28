/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.DoobMaximal
import AnalysisBase.Stochastic.NullSets
import AnalysisBase.Stochastic.ItoContinuousPaths

/-!
# The continuous version of the Itô integral, a martingale (Øksendal, 3.2.5 and 3.2.6)

For a real Brownian motion `B` for a filtration `ℱ` (Øksendal, *Stochastic Differential
Equations*, Section 3.2), the indefinite integral `t ↦ ∫_0^t f dB` of `f ∈ V(0, T)` has a version
with continuous paths on `[0, T]` (Theorem 3.2.5), when the paths of `B` are continuous almost
surely. The proof, Øksendal's, is in `AnalysisBase.Stochastic.ItoContinuousPaths`: the indefinite
integrals of elementary approximations are continuous martingales, and Doob's inequality and the
Borel–Cantelli lemma make them converge uniformly on `[0, T]` almost surely
(`AnalysisBase.Stochastic.MartingaleUniformLimit`).

The Itô integral `∫_S^T f dB` has conditional expectation `0` given
`ℱ_S`, and so the indefinite integral `t ↦ ∫_0^t f dB` is a martingale in `L²(P)`: for `s ≤ t`,
`E[∫_0^t f dB | ℱ_s] = ∫_0^s f dB`. When `ℱ_0` contains the null sets, every measurable version
of it is a martingale (Corollary 3.2.6), and Doob's inequality (Theorem 3.2.4) then gives the
maximal inequality `P[sup_{0 ≤ t ≤ T} |M_t| ≥ ε] ≤ ε⁻² E[∫_0^T f² dt]` for a version with
continuous paths.

As for the mean zero (Theorem 3.2.1 (iii)), the conditional expectation `0` is first proved for
elementary processes, from the independence of the increments of `B` from the past, and passes
to the closure of the elementary processes by continuity; off that closure the integral is `0`.

## Main results

* `AnalysisBase.Stochastic.exists_continuousOn_itoIntegral`: the continuous version (Øksendal,
  Theorem 3.2.5).
* `AnalysisBase.Stochastic.condExp_itoIntegral_eq_zero`: `E[∫_S^T f dB | ℱ_S] = 0`.
* `AnalysisBase.Stochastic.condExp_itoIntegral`: `E[∫_0^t f dB | ℱ_s] = ∫_0^s f dB` for `s ≤ t`.
* `AnalysisBase.Stochastic.martingale_itoIntegral`: a measurable version of `t ↦ ∫_0^t f dB` is
  a martingale (Øksendal, Corollary 3.2.6).
* `AnalysisBase.Stochastic.measure_sup_itoIntegral_le`: the maximal inequality of Corollary 3.2.6.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace AnalysisBase.Stochastic

/-- The integral over a measurable set `A` is continuous on `L²(P)` for a finite `P`: it is the
inner product with the indicator of `A`. -/
theorem continuous_setIntegral_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    Continuous fun X : Lp ℝ 2 P ↦ ∫ ω in A, X ω ∂P := by
  have heq : (fun X : Lp ℝ 2 P ↦ ∫ ω in A, X ω ∂P) =
      fun X ↦ ⟪indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ), X⟫ := by
    funext X
    exact (L2.inner_indicatorConstLp_one hA (measure_ne_top P A) X).symm
  rw [heq]
  exact continuous_const.inner continuous_id

section Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- **The integral of an elementary process on `[S, T]` has mean zero on every event of `ℱ_S`**:
`E[1_A ∑ c e (B_b - B_a)] = 0` for `A ∈ ℱ_S`, since each `1_A e` is `ℱ_a`-measurable and the
increment `B_b - B_a` is independent of `ℱ_a`. -/
theorem setIntegral_elementaryIntegral (hB : IsFilteredPreBrownianReal B ℱ P)
    (φ : ElementaryGen ℱ S T →₀ ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ S] A) :
    ∫ ω in A, elementaryIntegral B ℱ P S T φ ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hA' : MeasurableSet A := ℱ.le S A hA
  rw [setIntegral_congr_ae hA' ((elementaryIntegral_ae_eq hB φ).mono fun ω hω _ ↦ hω)]
  unfold Finsupp.sum
  rw [integral_finsetSum _ fun g _ ↦
    (((g.memLp_integrand hB).integrable one_le_two).const_mul _).integrableOn]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [integral_const_mul, ← integral_indicator hA']
  simp only [Set.indicator_mul_left]
  rw [hB.integral_mul_inc g.a_le_b (g.measurable_e.indicator (ℱ.mono g.le_a A hA)), mul_zero]

/-- **The Itô integral of a process of the closure of the elementary processes on `[S, T]` has
mean zero on every event of `ℱ_S`**. -/
theorem setIntegral_itoIntegralCLM (hB : IsFilteredPreBrownianReal B ℱ P)
    (x : elementaryClosure ℱ P S T) {A : Set Ω} (hA : MeasurableSet[ℱ S] A) :
    ∫ ω in A, itoIntegralCLM B ℱ P S T x ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine DenseRange.induction_on (p := fun x ↦ ∫ ω in A, itoIntegralCLM B ℱ P S T x ω ∂P = 0)
    (denseRange_elementaryEmbedding_codRestrict ℱ P S T) x ?_ fun φ ↦ ?_
  · exact isClosed_eq ((continuous_setIntegral_L2 P (ℱ.le S A hA)).comp
      (itoIntegralCLM B ℱ P S T).continuous) continuous_const
  · exact (congrArg (fun X : Lp ℝ 2 P ↦ ∫ ω in A, X ω ∂P = 0)
      (itoIntegralCLM_elementaryEmbedding hB φ)).mpr (setIntegral_elementaryIntegral hB φ hA)

/-- **The Itô integral has conditional expectation zero given the past** (Øksendal, proof of
Corollary 3.2.6): `E[∫_S^T f dB | ℱ_S] = 0`. Off the closure of the elementary processes the
integral is `0`, so no hypothesis on `f` is needed. -/
theorem condExp_itoIntegral_eq_zero (hB : IsFilteredPreBrownianReal B ℱ P)
    (f : ℝ≥0 → Ω → ℝ) : P[itoIntegral B ℱ P S T f | ℱ S] =ᵐ[P] 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have key : ∀ A, MeasurableSet[ℱ S] A → ∫ ω in A, itoIntegral B ℱ P S T f ω ∂P = 0 := by
    intro A hA
    unfold itoIntegral
    split_ifs
    · exact setIntegral_itoIntegralCLM hB _ hA
    all_goals
      rw [setIntegral_congr_ae (ℱ.le S A hA) ((Lp.coeFn_zero _ _ _).mono fun ω hω _ ↦ hω)]
      simp
  have hint : Integrable (itoIntegral B ℱ P S T f) P := (Lp.memLp _).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le S) hint
    (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ S] fun _ : Ω ↦ (0 : ℝ)).aestronglyMeasurable
    ).symm
  rw [key s hs]
  simp

/-- The Itô integral over a degenerate interval `[S, S]` is `0`. -/
theorem itoIntegral_self (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (S : ℝ≥0) (f : ℝ≥0 → Ω → ℝ) : itoIntegral B ℱ P S S f = 0 := by
  have hT : timeVolume S S Set.univ = 0 := by
    have h := timeVolume_singleton S S S
    simp only [timeVolume, Set.Icc_self, Measure.restrict_apply_self,
      Measure.restrict_apply_univ] at h ⊢
    exact h
  have huniv : (timeVolume S S).prod P Set.univ = 0 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hT, zero_mul]
  have hX : ∀ X : Lp ℝ 2 ((timeVolume S S).prod P), X = 0 := fun X ↦
    Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.2 (measure_mono_null (Set.subset_univ _) huniv))
  unfold itoIntegral
  split_ifs with h1 h2
  · rw [show (⟨h1.toLp _, h2⟩ : elementaryClosure ℱ P S S) = 0 from Subtype.ext (hX _),
      map_zero]
  all_goals rfl

/-- **The indefinite Itô integral is a martingale in `L²(P)`** (Øksendal, Corollary 3.2.6, for
the classes): for `f ∈ V(0, t)` and `s ≤ t`, `E[∫_0^t f dB | ℱ_s] = ∫_0^s f dB`. -/
theorem condExp_itoIntegral (hB : IsFilteredPreBrownianReal B ℱ P) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) {s t : ℝ≥0} (hst : s ≤ t)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 t).prod P)) :
    P[itoIntegral B ℱ P 0 t f | ℱ s] =ᵐ[P] itoIntegral B ℱ P 0 s f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hint : ∀ u v, Integrable (itoIntegral B ℱ P u v f) P :=
    fun u v ↦ (Lp.memLp _).integrable one_le_two
  have hfs : MemLp (Function.uncurry f) 2 ((timeVolume 0 s).prod P) :=
    hf.mono_measure (timeVolume_prod_le le_rfl hst)
  rcases hst.lt_or_eq with hlt | rfl
  · rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hs | hs
    · rw [itoIntegral_add_itoIntegral hB hs hlt hfm hfa hf]
      refine (condExp_congr_ae (Lp.coeFn_add _ _)).trans ?_
      refine (condExp_add (hint 0 s) (hint s t) _).trans ?_
      filter_upwards [condExp_of_aestronglyMeasurable' (ℱ.le s)
          (aestronglyMeasurable_itoIntegral hB hfm hfa hfs) (hint 0 s),
        condExp_itoIntegral_eq_zero (S := s) (T := t) hB f] with ω h1 h2
      rw [Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
    · subst hs
      rw [itoIntegral_self]
      exact (condExp_itoIntegral_eq_zero hB f).trans (Lp.coeFn_zero _ _ _).symm
  · exact condExp_of_aestronglyMeasurable' (ℱ.le s)
      (aestronglyMeasurable_itoIntegral hB hfm hfa hf) (hint 0 s)

end Martingale

/-- **The Itô integral has a continuous version** (Øksendal, Theorem 3.2.5): for `f ∈ V(0, T)`
there is a stochastic process `J` whose paths are continuous on `[0, T]` and such that
`J_t = ∫_0^t f dB` almost surely, for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral B ℱ P 0 t f :=
  exists_continuousOn_version_itoIntegral hB hBc hfm hfa hf

/-- **The Itô integral is a martingale** (Øksendal, Corollary 3.2.6): if `f ∈ V(0, T)` for every
`T`, then a version `M` of `t ↦ ∫_0^t f dB` is a martingale for `ℱ`, when `ℱ` contains the null
sets. -/
theorem martingale_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ T, MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t))
    (hM : ∀ t, M t =ᵐ[P] itoIntegral B ℱ P 0 t f) :
    Martingale M ℱ P := by
  refine martingale_of_condExp_ae_eq_of_null (fun s hs hPs ↦ ?_) hMm (fun t ↦ ?_)
    fun s t hst ↦ ?_
  · exact hnull s hs hPs
  · exact (aestronglyMeasurable_itoIntegral hB hfm hfa (hf t)).congr (hM t).symm
  · exact (condExp_congr_ae (hM t)).trans
      ((condExp_itoIntegral hB hfm hfa hst (hf t)).trans (hM s).symm)

/-- **The maximal inequality for the Itô integral** (Øksendal, Corollary 3.2.6, (3.2.3)): if
`f ∈ V(0, T)` for every `T` and `M` is a version of `t ↦ ∫_0^t f dB` whose paths are continuous
almost surely, then for `T ≥ 0` and `ε > 0`,
`P[sup_{0 ≤ t ≤ T} |M_t| ≥ ε] ≤ ε⁻² E[∫_0^T f² dt]`, when `ℱ` contains the null sets. -/
theorem measure_sup_itoIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ T, MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t))
    (hMc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegral B ℱ P 0 t f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ 2) *
        ENNReal.ofReal (∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume 0 T) ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmart := martingale_itoIntegral hB hnull hfm hfa hf hMm hM
  refine (doob_maximal_ineq_banach hmart hMc (p := 2) one_le_two T hε).trans_eq ?_
  have hMT : MemLp (M T) 2 P := (Lp.memLp (itoIntegral B ℱ P 0 T f)).ae_eq (hM T).symm
  have hsq : ∫ ω, M T ω ^ 2 ∂P = ∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume 0 T) ∂P := by
    rw [← integral_sq_itoIntegral hB hfm hfa (hf T)]
    exact integral_congr_ae ((hM T).mono fun ω hω ↦ by simp only [hω])
  rw [Real.rpow_two, ← hsq,
    ofReal_integral_eq_lintegral_ofReal hMT.integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end AnalysisBase.Stochastic
