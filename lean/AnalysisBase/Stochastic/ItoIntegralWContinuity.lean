/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Continuity of the Itô integral on `W(S, T)`, and its value on elementary processes

Øksendal, *Stochastic Differential Equations*, Section 3.3, extends the Itô integral to the class
`W(S, T)` by (3.3.1). The proof of the Itô formula (Theorem 4.1.2) approximates a process of
`W(S, T)` by other processes of `W(S, T)`, not only by elementary ones, and uses that on an
elementary process the extended integral is the integral (3.1.10). This file proves both facts:

* the integral on `W(S, T)` is continuous in probability: if `F_n ∈ W(S, T)` and
  `∫_S^T (F_n - f)² dt → 0` in probability, then `∫_S^T F_n dB → ∫_S^T f dB` in probability;
* on an elementary process, the integral on `W(S, T)` is almost surely its elementary integral
  (3.1.10).

The first is a diagonal argument. Each `F_n` is approximated by elementary processes `ψ_{n,m}`
(`exists_elementary_tendsto_lintegral_sq_sub`), whose integrals converge in probability to
`∫_S^T F_n dB` (`tendstoInMeasure_itoIntegralW`). For each `n` an index `m_n` makes both errors at
most `1 / (n + 1)`. The elementary processes `φ_n = ψ_{n,m_n}` then approximate `f`, since
`(φ_n - f)² ≤ 2 (φ_n - F_n)² + 2 (F_n - f)²`, so their integrals converge to `∫_S^T f dB`; and
those integrals are close in probability to `∫_S^T F_n dB`. The second applies
`tendstoInMeasure_itoIntegralW` to a constant sequence, and compares the two limits.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_itoIntegralW_of_tendsto`
* `AnalysisBase.Stochastic.itoIntegralW_elementary_ae_eq`
* `AnalysisBase.Stochastic.itoIntegralW_elementary_ae_eq_sum`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

section Helpers

/-- The path of an elementary process is measurable in time. -/
private lemma measurable_sum_process_path {S T : ℝ≥0} (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω) :
    Measurable fun t ↦ φ.sum fun g c ↦ c * g.process t ω := by
  refine Finset.measurable_sum _ fun g _ ↦ ?_
  exact ((measurable_one.indicator measurableSet_Ico).mul_const _).const_mul _

/-- The pointwise inequality `(p - q)² ≤ 2 (p - x)² + 2 (x - q)²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_sub_le_two_mul_add (p q x : ℝ) :
    ENNReal.ofReal ((p - q) ^ 2) ≤
      2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((x - q) ^ 2) := by
  have h : (p - q) ^ 2 ≤ 2 * (p - x) ^ 2 + 2 * (x - q) ^ 2 := by
    nlinarith [sq_nonneg (p + q - 2 * x)]
  calc ENNReal.ofReal ((p - q) ^ 2) ≤ ENNReal.ofReal (2 * (p - x) ^ 2 + 2 * (x - q) ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal ((p - x) ^ 2) + 2 * ENNReal.ofReal ((x - q) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The bound `∫ (p - q)² ≤ 2 ∫ (p - x)² + 2 ∫ (x - q)²`, when `p - x` is a.e.-measurable. -/
private lemma lintegral_sq_sub_le_two_mul_add {μ : Measure ℝ≥0} {p q x : ℝ≥0 → ℝ}
    (hpx : AEMeasurable (fun t ↦ p t - x t) μ) :
    ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ ≤
      2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((x t - q t) ^ 2) ∂μ := by
  calc ∫⁻ t, ENNReal.ofReal ((p t - q t) ^ 2) ∂μ
      ≤ ∫⁻ t, (2 * ENNReal.ofReal ((p t - x t) ^ 2) + 2 * ENNReal.ofReal ((x t - q t) ^ 2)) ∂μ :=
        lintegral_mono fun t ↦ ofReal_sq_sub_le_two_mul_add (p t) (q t) (x t)
    _ = 2 * ∫⁻ t, ENNReal.ofReal ((p t - x t) ^ 2) ∂μ +
        2 * ∫⁻ t, ENNReal.ofReal ((x t - q t) ^ 2) ∂μ := by
      rw [lintegral_add_left' ((hpx.pow_const 2).ennreal_ofReal.const_mul 2),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- `ENNReal.ofReal (1 / (n + 1)) → 0`. -/
private lemma tendsto_ofReal_one_div_add_one_nat :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [ENNReal.ofReal_zero] at h

/-- If the sets `{δ_n ≤ X_n}` have measures at most `c_n → 0`, and eventually `δ_n ≤ ε`, then
the measures of the sets `{ε ≤ X_n}` tend to `0`. -/
private lemma tendsto_measure_le_of_forall_measure_le {α : Type*} [Preorder α]
    {X : ℕ → Ω → α} {δ : ℕ → α} {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ n, P {ω | δ n ≤ X n ω} ≤ c n) {ε : α} (hε : ∀ᶠ n in atTop, δ n ≤ ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ X n ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hε] with n hn
  refine (measure_mono ?_).trans (h n)
  intro ω hω
  exact hn.trans hω

/-- If `u_n → g` in measure and `u_n` and `v_n` are close in measure, then `v_n → g` in
measure. -/
private lemma tendstoInMeasure_of_tendsto_measure_le_dist {α ι E : Type*} [PseudoMetricSpace E]
    {_ : MeasurableSpace α} {μ : Measure α} {l : Filter ι} {u v : ι → α → E} {g : α → E}
    (hu : TendstoInMeasure μ u l g)
    (huv : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ {x | ε ≤ dist (u i x) (v i x)}) l (𝓝 0)) :
    TendstoInMeasure μ v l g := by
  rw [tendstoInMeasure_iff_dist] at hu ⊢
  intro ε hε
  have hlim := (huv _ (half_pos hε)).add (hu _ (half_pos hε))
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
  by_contra hcon
  push Not at hcon
  linarith [dist_triangle_left (v i x) (g x) (u i x), hcon.1, hcon.2]

end Helpers

/-- **The Itô integral on `W(S, T)` of an elementary process is its elementary integral**
(3.1.10). -/
theorem itoIntegralW_elementary_ae_eq (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (hST : S ≤ T) (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegralW B ℱ P S T (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) =ᵐ[P]
      elementaryIntegral B ℱ P S T φ := by
  -- the constant sequence `φ` approximates its own process
  have h0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun _ : ℕ ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal (((φ.sum fun g c ↦ c * g.process t ω) -
        φ.sum fun g c ↦ c * g.process t ω) ^ 2) ∂(timeVolume S T)}) atTop (𝓝 0) := by
    intro ε hε
    simp [not_le.2 hε]
  have h1 := tendstoInMeasure_itoIntegralW hB hST
    (f := fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω)
    (fun ω ↦ (measurable_sum_process_path φ ω).aemeasurable) (φ := fun _ ↦ φ) h0
  have h2 : TendstoInMeasure P (fun _ : ℕ ↦ ⇑(elementaryIntegral B ℱ P S T φ)) atTop
      (elementaryIntegral B ℱ P S T φ) := by
    intro ε hε
    simp [hε.ne']
  exact tendstoInMeasure_ae_unique h1 h2

/-- **The Itô integral on `W(S, T)` of an elementary process** (3.1.10), as an explicit sum: for
`φ = ∑ c_g e_g 1_{[a_g, b_g)}`, `∫_S^T φ dB = ∑ c_g e_g (B_{b_g} - B_{a_g})` almost surely. -/
theorem itoIntegralW_elementary_ae_eq_sum (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (hST : S ≤ T) (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegralW B ℱ P S T (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) =ᵐ[P]
      fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) :=
  (itoIntegralW_elementary_ae_eq hB hST φ).trans (elementaryIntegral_ae_eq hB φ)

/-- **The Itô integral on `W(S, T)` is continuous in probability** (Øksendal, Section 3.3): if
`F n ∈ W(S, T)` and `∫_S^T (F_n - f)² dt → 0` in probability, then
`∫_S^T F_n dB → ∫_S^T f dB` in probability. -/
theorem tendstoInMeasure_itoIntegralW_of_tendsto (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} (hST : S ≤ T) {F : ℕ → ℝ≥0 → Ω → ℝ} (hF : ∀ n, F n ∈ itoClassW ℱ P S T)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    (hFf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤
      ∫⁻ t, ENNReal.ofReal ((F n t ω - f t ω) ^ 2) ∂(timeVolume S T)}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ itoIntegralW B ℱ P S T (F n)) atTop
      (itoIntegralW B ℱ P S T f) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hF' : ∀ n, Measurable (Function.uncurry (F n)) ∧ Adapted ℱ (F n) ∧
      ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (F n t ω ^ 2) ∂(timeVolume S T) < ∞ := hF
  -- the paths of each `F n` are measurable
  have hFt : ∀ n ω, Measurable fun t ↦ F n t ω := fun n ω ↦
    (hF' n).1.comp measurable_prodMk_right
  -- (a) elementary processes `ψ n m` approximate `F n` as `m → ∞`
  choose ψ hψ using fun n ↦
    exists_elementary_tendsto_lintegral_sq_sub (hF' n).1 (hF' n).2.1 (hF' n).2.2
  -- (b) so their integrals converge to the integral of `F n`
  have hconv : ∀ n, TendstoInMeasure P (fun m ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n m))) atTop
      (itoIntegralW B ℱ P S T (F n)) := fun n ↦
    tendstoInMeasure_itoIntegralW hB hST (fun ω ↦ (hFt n ω).aemeasurable) (hψ n)
  -- (c) an index `m n` makes both errors at most `1 / (n + 1)`
  have hm : ∀ n : ℕ, ∃ m, P {ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ∫⁻ t,
        ENNReal.ofReal ((((ψ n m).sum fun g c ↦ c * g.process t ω) - F n t ω) ^ 2)
          ∂(timeVolume S T)} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      P {ω | 1 / ((n : ℝ) + 1) ≤ dist (elementaryIntegral B ℱ P S T (ψ n m) ω)
        (itoIntegralW B ℱ P S T (F n) ω)} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.2 hδ
    exact (((hψ n _ hδ).eventually_le_const hpos).and
      ((tendstoInMeasure_iff_dist.1 (hconv n) _ hδ).eventually_le_const hpos)).exists
  choose m hm using hm
  -- (d) the elementary processes `ψ n (m n)` approximate `f`
  have hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((ψ n (m n)).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)}) atTop (𝓝 0) := by
    intro ε hε
    have hε8 : 0 < ε / 8 := by positivity
    have h1 : Tendsto (fun n ↦ P {ω | ENNReal.ofReal (ε / 8) ≤ ∫⁻ t,
        ENNReal.ofReal ((((ψ n (m n)).sum fun g c ↦ c * g.process t ω) - F n t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0) :=
      tendsto_measure_le_of_forall_measure_le tendsto_ofReal_one_div_add_one_nat
        (fun n ↦ (hm n).1)
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε8).mono
          fun n hn ↦ ENNReal.ofReal_le_ofReal hn)
    have hlim := h1.add (hFf _ hε8)
    rw [zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    push Not at hcon
    have hle := lintegral_sq_sub_le_two_mul_add (μ := timeVolume S T)
      (p := fun t ↦ (ψ n (m n)).sum fun g c ↦ c * g.process t ω) (q := fun t ↦ f t ω)
      (x := fun t ↦ F n t ω)
      ((measurable_sum_process_path (ψ n (m n)) ω).sub (hFt n ω)).aemeasurable
    have h8 : 2 * ENNReal.ofReal (ε / 8) + 2 * ENNReal.ofReal (ε / 8) =
        ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hle' : ENNReal.ofReal ε ≤ ENNReal.ofReal (ε / 2) := by
      refine hω.trans (hle.trans ?_)
      rw [← h8]
      gcongr
      · exact hcon.1.le
      · exact hcon.2.le
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
    linarith
  -- (e) so their integrals converge to the integral of `f`
  have he := tendstoInMeasure_itoIntegralW hB hST hf (φ := fun n ↦ ψ n (m n)) hφ
  -- (f) and they are close in probability to the integrals of the `F n`
  have hclose : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ε ≤
      dist (elementaryIntegral B ℱ P S T (ψ n (m n)) ω) (itoIntegralW B ℱ P S T (F n) ω)})
      atTop (𝓝 0) := fun ε hε ↦
    tendsto_measure_le_of_forall_measure_le tendsto_ofReal_one_div_add_one_nat
      (fun n ↦ (hm n).2)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε)
  -- (g) hence the integrals of the `F n` converge to the integral of `f`
  exact tendstoInMeasure_of_tendsto_measure_le_dist he hclose

end AnalysisBase.Stochastic
