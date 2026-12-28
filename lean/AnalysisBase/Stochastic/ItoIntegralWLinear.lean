/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralWContinuity

/-!
# Linearity of the Itô integral on `W(S, T)`

Øksendal, *Stochastic Differential Equations*, Section 3.3: the class `W(S, T)` of
Definition 3.3.2 is closed under sums, and the integral (3.3.1) on it is additive, almost surely.
The proof of the general Itô formula (Theorem 4.2.1) adds up the integrals of several processes of
`W(S, T)`, and this file proves what that needs:

* the zero process lies in `W(S, T)`, and `W(S, T)` is closed under sums and finite sums;
* `∫_S^T 0 dB = 0` and `∫_S^T (f + g) dB = ∫_S^T f dB + ∫_S^T g dB` almost surely, so the integral
  of a finite sum is almost surely the sum of the integrals;
* limits in measure of finitely many sequences of real functions add up.

For additivity, elementary processes `φ_n` and `ψ_n` approximate `f` and `g` in probability
(`exists_elementary_tendsto_lintegral_sq_sub`). Since `(a + b)² ≤ 2 a² + 2 b²`, the elementary
processes `φ_n + ψ_n` approximate `f + g`, so their integrals converge in probability to
`∫_S^T (f + g) dB` (`tendstoInMeasure_itoIntegralW`). The elementary integral is linear, so these
integrals are almost surely the sums of the integrals of `φ_n` and of `ψ_n`, which converge in
probability to `∫_S^T f dB + ∫_S^T g dB`. Limits in probability agree almost surely.

## Main results

* `AnalysisBase.Stochastic.zero_mem_itoClassW`
* `AnalysisBase.Stochastic.add_mem_itoClassW`
* `AnalysisBase.Stochastic.finset_sum_mem_itoClassW`
* `AnalysisBase.Stochastic.tendstoInMeasure_finset_sum`
* `AnalysisBase.Stochastic.itoIntegralW_zero_ae`
* `AnalysisBase.Stochastic.itoIntegralW_add_ae`
* `AnalysisBase.Stochastic.itoIntegralW_finset_sum_ae`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

section Helpers

/-- The pointwise inequality `(a + b)² ≤ 2 a² + 2 b²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_add_le (a b : ℝ) :
    ENNReal.ofReal ((a + b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  have h : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc ENNReal.ofReal ((a + b) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The bound `∫ (u + v)² ≤ 2 ∫ u² + 2 ∫ v²`, when `u` is a.e.-measurable. -/
private lemma lintegral_sq_add_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {u v : α → ℝ} (hu : AEMeasurable u μ) :
    ∫⁻ x, ENNReal.ofReal ((u x + v x) ^ 2) ∂μ ≤
      2 * ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ + 2 * ∫⁻ x, ENNReal.ofReal (v x ^ 2) ∂μ := by
  calc ∫⁻ x, ENNReal.ofReal ((u x + v x) ^ 2) ∂μ
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (u x ^ 2) + 2 * ENNReal.ofReal (v x ^ 2)) ∂μ :=
        lintegral_mono fun x ↦ ofReal_sq_add_le (u x) (v x)
    _ = 2 * ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ + 2 * ∫⁻ x, ENNReal.ofReal (v x ^ 2) ∂μ := by
      rw [lintegral_add_left' ((hu.pow_const 2).ennreal_ofReal.const_mul 2),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- If `X_n ≤ 2 Y_n + 2 Z_n`, and `Y_n → 0` and `Z_n → 0` in probability, then `X_n → 0` in
probability. -/
private lemma tendsto_measure_le_of_le_two_mul_add {X Y Z : ℕ → Ω → ℝ≥0∞}
    (hXYZ : ∀ n ω, X n ω ≤ 2 * Y n ω + 2 * Z n ω)
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ Y n ω}) atTop (𝓝 0))
    (hZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ Z n ω}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ X n ω}) atTop (𝓝 0) := by
  have hε8 : 0 < ε / 8 := by positivity
  have hlim := (hY _ hε8).add (hZ _ hε8)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h8 : 2 * ENNReal.ofReal (ε / 8) + 2 * ENNReal.ofReal (ε / 8) =
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hle : ENNReal.ofReal ε ≤ ENNReal.ofReal (ε / 2) := by
    refine hω.trans ((hXYZ n ω).trans ?_)
    rw [← h8]
    gcongr
    · exact hcon.1.le
    · exact hcon.2.le
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  linarith

end Helpers

/-! ### The class `W(S, T)` is closed under sums -/

/-- The zero process lies in the class `W(S, T)`. -/
theorem zero_mem_itoClassW : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) ∈ itoClassW ℱ P S T :=
  ⟨measurable_const, adapted_const _ _, ae_of_all _ fun _ ↦ by simp⟩

/-- **The class `W(S, T)` is closed under sums**: if `f` and `g` lie in `W(S, T)`, so does
`f + g`, since `∫_S^T (f + g)² dt ≤ 2 ∫_S^T f² dt + 2 ∫_S^T g² dt`. -/
theorem add_mem_itoClassW {f g : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P S T)
    (hg : g ∈ itoClassW ℱ P S T) : (fun s ω ↦ f s ω + g s ω) ∈ itoClassW ℱ P S T := by
  obtain ⟨hfm, hfa, hf2⟩ := hf
  obtain ⟨hgm, hga, hg2⟩ := hg
  refine ⟨hfm.add hgm, fun t ↦ (hfa t).add (hga t), ?_⟩
  filter_upwards [hf2, hg2] with ω hω₁ hω₂
  refine (lintegral_sq_add_le (u := fun t ↦ f t ω) (v := fun t ↦ g t ω)
    (hfm.comp measurable_prodMk_right).aemeasurable).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hω₁,
    ENNReal.mul_lt_top (by norm_num) hω₂⟩

/-- **The class `W(S, T)` is closed under finite sums.** -/
theorem finset_sum_mem_itoClassW {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i ∈ s, f i ∈ itoClassW ℱ P S T) :
    (fun r ω ↦ ∑ i ∈ s, f i r ω) ∈ itoClassW ℱ P S T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_mem_itoClassW
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add_mem_itoClassW (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Finite sums of limits in measure -/

/-- **Limits in measure of finitely many sequences of real functions add up**: if
`f i n → F i` in measure for each `i ∈ s`, then `∑ i ∈ s, f i n → ∑ i ∈ s, F i` in measure. -/
theorem tendstoInMeasure_finset_sum {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → ℕ → α → ℝ} {F : ι → α → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (F i)) :
    TendstoInMeasure μ (fun n x ↦ ∑ i ∈ s, f i n x) atTop (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro ε hε
    simp [hε.ne']
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact TendstoInMeasure.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### The Itô integral on `W(S, T)` is additive -/

/-- **The Itô integral on `W(S, T)` of the zero process is zero**, almost surely. -/
theorem itoIntegralW_zero_ae (hB : IsFilteredPreBrownianReal B ℱ P) (hST : S ≤ T) :
    itoIntegralW B ℱ P S T (fun _ _ ↦ 0) =ᵐ[P] 0 := by
  have h := itoIntegralW_elementary_ae_eq hB hST (0 : ElementaryGen ℱ S T →₀ ℝ)
  simp only [Finsupp.sum_zero_index, map_zero] at h
  exact h.trans (Lp.coeFn_zero _ _ _)

/-- **The Itô integral on `W(S, T)` is additive** (Øksendal, Section 3.3): for a real Brownian
motion `B` for `ℱ` and `f, g ∈ W(S, T)`, `∫_S^T (f + g) dB = ∫_S^T f dB + ∫_S^T g dB` almost
surely. -/
theorem itoIntegralW_add_ae (hB : IsFilteredPreBrownianReal B ℱ P) (hST : S ≤ T)
    {f g : ℝ≥0 → Ω → ℝ} (hf : f ∈ itoClassW ℱ P S T) (hg : g ∈ itoClassW ℱ P S T) :
    itoIntegralW B ℱ P S T (fun s ω ↦ f s ω + g s ω) =ᵐ[P]
      fun ω ↦ itoIntegralW B ℱ P S T f ω + itoIntegralW B ℱ P S T g ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hfm, hfa, hf2⟩ := hf
  obtain ⟨hgm, hga, hg2⟩ := hg
  have hft : ∀ ω, Measurable fun t ↦ f t ω := fun ω ↦ hfm.comp measurable_prodMk_right
  have hgt : ∀ ω, Measurable fun t ↦ g t ω := fun ω ↦ hgm.comp measurable_prodMk_right
  -- elementary processes `φ n` and `ψ n` approximate `f` and `g`
  obtain ⟨φ, hφ⟩ := exists_elementary_tendsto_lintegral_sq_sub hfm hfa hf2
  obtain ⟨ψ, hψ⟩ := exists_elementary_tendsto_lintegral_sq_sub hgm hga hg2
  -- the process of `φ n + ψ n` is the sum of their processes
  have hproc : ∀ n t ω, ((φ n + ψ n).sum fun γ c ↦ c * γ.process t ω) =
      ((φ n).sum fun γ c ↦ c * γ.process t ω) + (ψ n).sum fun γ c ↦ c * γ.process t ω :=
    fun n t ω ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  -- so the elementary processes `φ n + ψ n` approximate `f + g`
  have hφψ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((φ n + ψ n).sum fun γ c ↦ c * γ.process t ω) - (f t ω + g t ω)) ^ 2)
        ∂(timeVolume S T)}) atTop (𝓝 0) := by
    refine fun ε hε ↦ tendsto_measure_le_of_le_two_mul_add (fun n ω ↦ ?_) hφ hψ hε
    have hu : Measurable fun t ↦ ((φ n).sum fun γ c ↦ c * γ.process t ω) - f t ω :=
      (measurable_uncurry_sum_process (φ n)).of_uncurry_right.sub (hft ω)
    refine (lintegral_congr fun t ↦ ?_).trans_le (lintegral_sq_add_le hu.aemeasurable)
    rw [hproc]
    congr 1
    ring
  -- the integrals of `φ n + ψ n` converge to the integral of `f + g`
  have h₁ : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n + ψ n))) atTop
      (itoIntegralW B ℱ P S T fun s ω ↦ f s ω + g s ω) :=
    tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ ((hft ω).add (hgt ω)).aemeasurable) hφψ
  -- and, by linearity, to the sum of the integrals of `f` and `g`
  have h₂ : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n + ψ n))) atTop
      fun ω ↦ itoIntegralW B ℱ P S T f ω + itoIntegralW B ℱ P S T g ω := by
    refine (TendstoInMeasure.add
      (tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ (hft ω).aemeasurable) hφ)
      (tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ (hgt ω).aemeasurable) hψ)).congr_left
        fun n ↦ ?_
    simp only [map_add]
    exact (Lp.coeFn_add _ _).symm
  exact tendstoInMeasure_ae_unique h₁ h₂

/-- **The Itô integral on `W(S, T)` of a finite sum is the sum of the integrals**, almost
surely. -/
theorem itoIntegralW_finset_sum_ae (hB : IsFilteredPreBrownianReal B ℱ P) (hST : S ≤ T)
    {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0 → Ω → ℝ} (hf : ∀ i ∈ s, f i ∈ itoClassW ℱ P S T) :
    itoIntegralW B ℱ P S T (fun r ω ↦ ∑ i ∈ s, f i r ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, itoIntegralW B ℱ P S T (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact itoIntegralW_zero_ae hB hST
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ itoClassW ℱ P S T := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun r ω ↦ ∑ i ∈ insert a s, f i r ω) =
        fun r ω ↦ f a r ω + ∑ i ∈ s, f i r ω := by
      funext r ω
      exact Finset.sum_insert ha
    rw [hsum]
    filter_upwards [itoIntegralW_add_ae hB hST (hf a (Finset.mem_insert_self a s))
      (finset_sum_mem_itoClassW s hs), ih hs] with ω h₁ h₂
    rw [h₁, h₂, Finset.sum_insert ha]

end AnalysisBase.Stochastic
