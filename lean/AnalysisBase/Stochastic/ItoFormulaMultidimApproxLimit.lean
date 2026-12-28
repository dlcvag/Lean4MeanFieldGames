/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoFormulaApproxLimit
import AnalysisBase.Stochastic.ItoFormulaMultidimConvergence
import AnalysisBase.Stochastic.ItoFormulaMultidimIncrements
import AnalysisBase.Stochastic.ItoFormulaMultidimRegularity
import AnalysisBase.Stochastic.ItoIntegralWLinear
import AnalysisBase.Stochastic.TendstoInMeasureProd

/-! # The general Itô formula passes to limits of approximating processes

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1. The formula is first proved
for approximating processes `Y_k` in `ℝⁿ`, and then passed to the limit. This file proves the limit
step: if `Y_k → X` in probability at each time `s ≤ t`, the drifts `U_k i → u_i` in `L¹(ds)` and
the integrands `V_k i l → v_il` in `L²(ds)` on `[0, t]`, all in probability, and each `Y_k`
satisfies the Itô formula at time `t` from the initial value `g(0, X_0)`, then so does `X`. This is
the `n`-dimensional analogue of `AnalysisBase.Stochastic.ae_eq_ito_formula_of_approx`.

## Main results

* `AnalysisBase.Stochastic.tendsto_measure_le_finset_sum`: finite sums of functions with values in
  `[0, ∞]` that tend to `0` in probability tend to `0` in probability.
* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim_of_approx`: the limit step of the general
  Itô formula.

## Method

As in one dimension, the proof passes to one subsequence along which all the limits hold almost
surely, and argues path by path. The `ds`-integrals converge by
`tendsto_integral_drift_multidim_of_tendsto`. The `dB_l`-integrands converge in `L²` path by path
(`tendsto_lintegral_sq_sum_mul_sub`), so the `dB_l`-integrals converge in probability, by the
continuity of the integral on `W(0, t)`, and almost surely along a further subsequence. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Finite sums of limits in probability**: if `Z_i k → 0` in probability for every `i ∈ s`, for
functions with values in `[0, ∞]`, then `∑_{i ∈ s} Z_i k → 0` in probability. -/
theorem tendsto_measure_le_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {Z : ι → ℕ → Ω → ℝ≥0∞}
    (h : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤ Z i k ω}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤ ∑ i ∈ s, Z i k ω}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    have hempty : ∀ k, {ω | ENNReal.ofReal ε ≤ ∑ i ∈ (∅ : Finset ι), Z i k ω} = ∅ := by
      intro k
      ext ω
      simp [hε]
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    have h2 : 0 < ε / 2 := half_pos hε
    have hsub : ∀ k, {ω | ENNReal.ofReal ε ≤ ∑ i ∈ insert a s, Z i k ω} ⊆
        {ω | ENNReal.ofReal (ε / 2) ≤ Z a k ω} ∪
          {ω | ENNReal.ofReal (ε / 2) ≤ ∑ i ∈ s, Z i k ω} := by
      intro k ω hω
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      have hlt := ENNReal.add_lt_add (not_le.1 hc.1) (not_le.1 hc.2)
      rw [← ENNReal.ofReal_add h2.le h2.le, add_halves] at hlt
      have hω' : ENNReal.ofReal ε ≤ ∑ i ∈ insert a s, Z i k ω := hω
      rw [Finset.sum_insert ha] at hω'
      exact absurd hω' (not_le.2 hlt)
    have hlim := (h a (Finset.mem_insert_self a s) (ε / 2) h2).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) (ε / 2) h2)
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun k ↦ (measure_mono (hsub k)).trans (measure_union_le _ _)

/-- Almost every point for Lebesgue measure on `[a, b]` lies in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume_mlim (a b : ℝ≥0) :
    ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- A function continuous on `[0, ∞) × ℝⁿ`, at a fixed time `s ≥ 0`, along a convergent sequence
of space points. -/
private lemma tendsto_slice_of_continuousOn_mlim {n : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ)) (s : ℝ≥0)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i ↦ G s (y i)) atTop (𝓝 (G s x)) :=
  ((hG.comp_continuous
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ((s : ℝ), z))
    fun _ ↦ ⟨NNReal.coe_nonneg s, trivial⟩).tendsto x).comp hy

/-- A bounded, jointly measurable, adapted factor times a process of `W(0, t)` is in `W(0, t)`. -/
private lemma mul_mem_itoClassW_of_abs_le_mlim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {b w : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hbm : Measurable (Function.uncurry b)) (hba : Adapted ℱ b) {D : ℝ}
    (hbD : ∀ s ω, s ≤ t → |b s ω| ≤ D) (hw : w ∈ itoClassW ℱ P 0 t) :
    (fun s ω ↦ b s ω * w s ω) ∈ itoClassW ℱ P 0 t := by
  refine ⟨hbm.mul hw.1, fun s ↦ (hba s).mul (hw.2.1 s), ?_⟩
  filter_upwards [hw.2.2] with ω hω
  calc ∫⁻ s, ENNReal.ofReal ((b s ω * w s ω) ^ 2) ∂(timeVolume 0 t)
      ≤ ∫⁻ s, ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (w s ω ^ 2) ∂(timeVolume 0 t) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Icc_timeVolume_mlim 0 t] with s hs
        rw [← ENNReal.ofReal_mul (sq_nonneg D)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        have hb := hbD s ω hs.2
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2)
          (sq_nonneg _)
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

/-- `‖a - b‖` is at `edist` from `0` what `a` is from `b`. -/
private lemma edist_norm_sub_zero {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    edist (‖a - b‖) (0 : ℝ) = edist a b := by
  rw [edist_dist, edist_dist, dist_zero_right, norm_norm, dist_eq_norm]

/-- **The limit step of the general Itô formula** (Øksendal, proof of Theorem 4.2.1): let `g` be
`C²` on `[0, ∞) × ℝⁿ` and vanish for `‖x‖ ≥ R`, and let `X` be an `n`-dimensional Itô process with
drifts `u_i`, integrands `v_il` and continuous paths. Let `Y_k` satisfy the Itô formula at time `t`
from the initial value `g(0, X_0)`, with drifts `U_k i` and integrands `V_k i l ∈ W(0, t)`, with
`Y_k s → X s` in probability for `s ≤ t`, `∫_0^t |U_k i - u_i| ds → 0` and
`∫_0^t (V_k i l - v_il)² ds → 0` in probability. Then `X` satisfies the Itô formula at time `t`. -/
theorem ae_eq_ito_formula_multidim_of_approx {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : Fin n → ℝ≥0 → Ω → ℝ} {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hX : IsItoProcessMultidim X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) {t : ℝ≥0}
    {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {U : ℕ → Fin n → ℝ≥0 → Ω → ℝ}
    {V : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ}
    (hYm : ∀ k, Measurable (Function.uncurry (Y k))) (hYa : ∀ k, Adapted ℱ (Y k))
    (hUm : ∀ k i, Measurable (Function.uncurry (U k i)))
    (hV : ∀ k i l, V k i l ∈ itoClassW ℱ P 0 t)
    (hY : ∀ s, s ≤ t → TendstoInMeasure P (fun k ↦ Y k s) atTop (X s))
    (hU : ∀ i, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ‖U k i s ω - u i s ω‖ₑ ∂(timeVolume 0 t)}) atTop (𝓝 0))
    (hVv : ∀ i l, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal ((V k i l s ω - v i l s ω) ^ 2) ∂(timeVolume 0 t)}) atTop (𝓝 0))
    (hform : ∀ k, (fun ω ↦ g t (Y k t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (Y k s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (Y k s ω) (EuclideanSpace.single i 1) * U k i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (Y k s ω)
            (EuclideanSpace.single j 1) * ∑ l, V k i l s ω * V k j l s ω) / 2)
          ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (Y k s ω) (EuclideanSpace.single i 1) * V k i l s ω) ω) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support_multidim hg hgR t
  -- the partial derivatives are continuous
  have hG₀ : ContinuousOn (Function.uncurry fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s)
      (Set.Ici 0 ×ˢ Set.univ) := continuousOn_partialTime_multidim hg
  have hG₁ : ∀ i : Fin n, ContinuousOn
      (Function.uncurry fun s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1))
      (Set.Ici 0 ×ˢ Set.univ) := fun i ↦
    (continuousOn_fderiv_slice_multidim hg).clm_apply continuousOn_const
  have hG₂ : ∀ i j : Fin n, ContinuousOn (Function.uncurry fun s x ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)) (Set.Ici 0 ×ˢ Set.univ) := by
    intro i j
    refine (((continuousOn_fderiv_fderiv_slice_multidim hg).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j 1))).clm_apply
        (continuousOn_const (c := EuclideanSpace.single i 1))).congr fun q hq ↦ ?_
    exact fderiv_partial_eq_fderiv_fderiv (contDiff_slice_space_multidim hg hq.1) q.2 i j
  -- measurability of the compositions
  have hm₀ : ∀ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦
        derivWithin (fun r ↦ g r (Z s ω)) (Set.Ici 0) s) := fun _ hZ ↦
    measurable_uncurry_comp_of_continuousOn_multidim
      (G := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s) hG₀ hZ
  have hm₁ : ∀ i, ∀ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦
        fderiv ℝ (g s) (Z s ω) (EuclideanSpace.single i 1)) := fun i _ hZ ↦
    measurable_uncurry_comp_of_continuousOn_multidim (hG₁ i) hZ
  have hm₂ : ∀ i j, ∀ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry Z) →
      Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (Z s ω)
          (EuclideanSpace.single j 1)) := fun i j _ hZ ↦
    measurable_uncurry_comp_of_continuousOn_multidim (hG₂ i j) hZ
  have hdm := measurable_drift_comp_multidim hX hXm
    (G₀ := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s)
    (G₁ := fun i s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1))
    (G₂ := fun i j s x ↦ fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)) hG₀ hG₁ hG₂
  have hdi := ae_lintegral_drift_comp_multidim_lt_top hX hXc
    (G₀ := fun s x ↦ derivWithin (fun r ↦ g r x) (Set.Ici 0) s)
    (G₁ := fun i s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1))
    (G₂ := fun i j s x ↦ fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)) hG₀ hG₁ hG₂
  -- one subsequence along which all the limits hold almost surely
  obtain ⟨φ, hφ, hφU, hφV, hφY, hφt⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂P, ∀ i, Tendsto (fun k ↦ ∫⁻ s, ‖U (φ k) i s ω - u i s ω‖ₑ ∂(timeVolume 0 t))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ i l, Tendsto (fun k ↦ ∫⁻ s,
        ENNReal.ofReal ((V (φ k) i l s ω - v i l s ω) ^ 2) ∂(timeVolume 0 t)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(timeVolume 0 t), Tendsto (fun k ↦ Y (φ k) s ω) atTop (𝓝 (X s ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ Y (φ k) t ω) atTop (𝓝 (X t ω))) := by
    let W : Fin n ⊕ (Fin n × Fin m) → ℕ → Ω → ℝ≥0∞ := Sum.elim
      (fun i k ω ↦ ∫⁻ s, ‖U k i s ω - u i s ω‖ₑ ∂(timeVolume 0 t))
      (fun p k ω ↦ ∫⁻ s, ENNReal.ofReal ((V k p.1 p.2 s ω - v p.1 p.2 s ω) ^ 2)
        ∂(timeVolume 0 t))
    have hW : ∀ p ∈ (Finset.univ : Finset (Fin n ⊕ (Fin n × Fin m))), ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε ≤ W p k ω}) atTop (𝓝 0) := by
      rintro (i | ⟨i, l⟩) - ε hε
      · exact hU i ε hε
      · exact hVv i l ε hε
    obtain ⟨n₁, hn₁, h₁⟩ := exists_subseq_ae_tendsto_zero_of_tendsto_measure (P := P)
      (Z := fun k ω ↦ ∑ p, W p k ω) (tendsto_measure_le_finset_sum Finset.univ hW)
    have hterm : ∀ ω, Tendsto (fun k ↦ ∑ p, W p (n₁ k) ω) atTop (𝓝 0) →
        ∀ p, Tendsto (fun k ↦ W p (n₁ k) ω) atTop (𝓝 0) := fun ω hω p ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ ↦ zero_le)
        fun k ↦ Finset.single_le_sum (f := fun p ↦ W p (n₁ k) ω) (fun _ _ ↦ zero_le)
          (Finset.mem_univ p)
    have hYn : ∀ s, s ≤ t → TendstoInMeasure P (fun k ω ↦ ‖Y (n₁ k) s ω - X s ω‖) atTop
        (fun _ ↦ (0 : ℝ)) := by
      intro s hs ε hε
      simp only [edist_norm_sub_zero]
      exact (hY s hs).comp hn₁.tendsto_atTop ε hε
    obtain ⟨n₂, hn₂, h₂⟩ := exists_subseq_ae_ae_tendsto_of_ae_tendstoInMeasure
      (μ := timeVolume 0 t) (P := P) (F := fun k s ω ↦ ‖Y (n₁ k) s ω - X s ω‖)
      (f := fun _ _ ↦ 0) (fun k ↦ ((hYm (n₁ k)).sub hXm).norm) measurable_const (by
        filter_upwards [ae_mem_Icc_timeVolume_mlim 0 t] with s hs
        exact hYn s hs.2)
    obtain ⟨n₃, hn₃, h₃⟩ :=
      ((hY t le_rfl).comp (hn₁.comp hn₂).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨fun k ↦ n₁ (n₂ (n₃ k)), hn₁.comp (hn₂.comp hn₃), ?_, ?_, ?_, h₃⟩
    · filter_upwards [h₁] with ω hω i
      exact (hterm ω hω (Sum.inl i)).comp (hn₂.comp hn₃).tendsto_atTop
    · filter_upwards [h₁] with ω hω i l
      exact (hterm ω hω (Sum.inr (i, l))).comp (hn₂.comp hn₃).tendsto_atTop
    · filter_upwards [h₂] with ω hω
      filter_upwards [hω] with s hs
      exact tendsto_iff_norm_sub_tendsto_zero.2 (hs.comp hn₃.tendsto_atTop)
  -- the `ds`-integrals converge path by path
  have hds : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ s, (derivWithin (fun r ↦ g r (Y (φ k) s ω))
      (Set.Ici 0) s +
      ∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) * U (φ k) i s ω +
      (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (Y (φ k) s ω)
          (EuclideanSpace.single j 1) * ∑ l, V (φ k) i l s ω * V (φ k) j l s ω) / 2)
        ∂(timeVolume 0 t)) atTop
      (𝓝 (∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2)
          ∂(timeVolume 0 t))) := by
    filter_upwards [hφU, hφV, hφY, ae_all_iff.2 hX.ae_lintegral_drift_lt_top,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ (hX.mem_itoClassW i l t).2.2, hdi]
      with ω h1 h2 h3 h4 h5 h6
    refine tendsto_integral_drift_multidim_of_tendsto (D := D)
      (a := fun k s ↦ derivWithin (fun r ↦ g r (Y (φ k) s ω)) (Set.Ici 0) s)
      (b := fun k i (s : ℝ≥0) ↦ fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1))
      (c := fun k i j (s : ℝ≥0) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (Y (φ k) s ω)
          (EuclideanSpace.single j 1))
      (U := fun k i s ↦ U (φ k) i s ω) (V := fun k i l s ↦ V (φ k) i l s ω)
      (a' := fun s ↦ derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s)
      (b' := fun i (s : ℝ≥0) ↦ fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1))
      (c' := fun i j (s : ℝ≥0) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
          (EuclideanSpace.single j 1))
      (u := fun i s ↦ u i s ω) (v := fun i l s ↦ v i l s ω)
      (fun k ↦ (hm₀ _ (hYm (φ k))).of_uncurry_right)
      (fun k i ↦ (hm₁ i _ (hYm (φ k))).of_uncurry_right)
      (fun k i j ↦ (hm₂ i j _ (hYm (φ k))).of_uncurry_right)
      (fun k i ↦ (hUm (φ k) i).of_uncurry_right)
      (fun k i l ↦ (hV (φ k) i l).1.of_uncurry_right)
      (hm₀ _ hXm).of_uncurry_right (fun i ↦ (hm₁ i _ hXm).of_uncurry_right)
      (fun i j ↦ (hm₂ i j _ hXm).of_uncurry_right)
      (fun i ↦ (hX.measurable_drift i).of_uncurry_right)
      (fun i l ↦ (hX.mem_itoClassW i l t).1.of_uncurry_right) ?_ ?_ h1 h2
      (fun i ↦ h4 i t) h5 ⟨hdm.of_uncurry_right.aestronglyMeasurable, h6 t⟩
    · filter_upwards [ae_mem_Icc_timeVolume_mlim 0 t] with s hs k
      exact hD s (Y (φ k) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs.2)
    · filter_upwards [h3] with s hs
      exact ⟨tendsto_slice_of_continuousOn_mlim hG₀ s hs,
        fun i ↦ tendsto_slice_of_continuousOn_mlim (hG₁ i) s hs,
        fun i j ↦ tendsto_slice_of_continuousOn_mlim (hG₂ i j) s hs⟩
  -- the `dB_l`-integrands converge in `L²` path by path
  have hdB : ∀ᵐ ω ∂P, ∀ l, Tendsto (fun k ↦ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
      ((∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) * V (φ k) i l s ω -
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2)
        ∂(timeVolume 0 t)) atTop (𝓝 0) := by
    filter_upwards [hφV, hφY,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ (hX.mem_itoClassW i l t).2.2]
      with ω h2 h3 h5 l
    refine tendsto_lintegral_sq_sum_mul_sub (D := D)
      (b := fun k i (s : ℝ≥0) ↦ fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1))
      (V := fun k i s ↦ V (φ k) i l s ω)
      (b' := fun i (s : ℝ≥0) ↦ fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1))
      (v := fun i s ↦ v i l s ω)
      (fun k i ↦ (hm₁ i _ (hYm (φ k))).of_uncurry_right)
      (fun k i ↦ (hV (φ k) i l).1.of_uncurry_right)
      (fun i ↦ (hm₁ i _ hXm).of_uncurry_right)
      (fun i ↦ (hX.mem_itoClassW i l t).1.of_uncurry_right) ?_ ?_ (fun i ↦ h2 i l)
      (fun i ↦ h5 i l)
    · filter_upwards [ae_mem_Icc_timeVolume_mlim 0 t] with s hs k i
      exact (hD s (Y (φ k) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs.2)).2.1 i
    · filter_upwards [h3] with s hs i
      exact tendsto_slice_of_continuousOn_mlim (hG₁ i) s hs
  -- the `dB_l`-integrands are in `W(0, t)`
  have hFW : ∀ k l, (fun (s : ℝ≥0) ω ↦
      ∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) * V (φ k) i l s ω) ∈
      itoClassW ℱ P 0 t := fun k l ↦
    finset_sum_mem_itoClassW Finset.univ fun i _ ↦
      mul_mem_itoClassW_of_abs_le_mlim (hm₁ i _ (hYm (φ k)))
        (adapted_comp_of_continuousOn_multidim (hG₁ i) (hYa (φ k)))
        (fun s ω hs ↦
          (hD s (Y (φ k) s ω) (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hs)).2.1 i)
        (hV (φ k) i l)
  have hfW : ∀ l, (fun (s : ℝ≥0) ω ↦
      ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ∈
      itoClassW ℱ P 0 t := fun l ↦
    sum_mul_mem_itoClassW_multidim hXm hXa hXc
      (G := fun i s x ↦ fderiv ℝ (g s) x (EuclideanSpace.single i 1)) hG₁
      (fun i ↦ hX.mem_itoClassW i l t)
  -- the `dB_l`-integrals converge in probability along `φ`
  have hconv : ∀ l, TendstoInMeasure P (fun k ↦ itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
      (fun s ω ↦ ∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) *
        V (φ k) i l s ω)) atTop
      (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω)) := by
    intro l
    refine tendstoInMeasure_itoIntegralW_of_tendsto (hB.isFilteredPreBrownianReal_coord l)
      zero_le (fun k ↦ hFW k l) (fun ω ↦ (hfW l).1.of_uncurry_right.aemeasurable) ?_
    intro ε hε
    have hmeas : ∀ k, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
        ((∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) * V (φ k) i l s ω -
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2)
          ∂(timeVolume 0 t)} := by
      intro k
      refine measurableSet_le measurable_const ?_
      exact Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal
        ((∑ i, fderiv ℝ (g s) (Y (φ k) s ω) (EuclideanSpace.single i 1) * V (φ k) i l s ω -
          ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ^ 2))
        (ENNReal.measurable_ofReal.comp (((hFW k l).1.sub (hfW l).1).pow_const 2))
    have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using h0
    · filter_upwards [hdB] with ω hω
      filter_upwards [(hω l).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with k hk
      simp only [Set.mem_empty_iff_false, iff_false, not_le]
      exact hk
  -- a further subsequence along which the `dB`-integrals converge almost surely
  obtain ⟨n₅, hn₅, he⟩ :=
    (tendstoInMeasure_finset_sum Finset.univ fun l _ ↦ hconv l).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hform, hds, hφt, he] with ω hωf hωds hωt hωe
  have hL : Tendsto (fun i ↦ g t (Y (φ (n₅ i)) t ω)) atTop (𝓝 (g t (X t ω))) :=
    ((contDiff_slice_space_multidim hg (NNReal.coe_nonneg t)).continuous.tendsto _).comp
      (hωt.comp hn₅.tendsto_atTop)
  have hR := ((tendsto_const_nhds (x := g 0 (X 0 ω))).add
    (hωds.comp hn₅.tendsto_atTop)).add hωe
  exact tendsto_nhds_unique (hL.congr fun i ↦ hωf (φ (n₅ i))) hR

end AnalysisBase.Stochastic
