/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaPartition
import AnalysisBase.Stochastic.ItoFormulaRegularity

/-!
# The Itô formula along exact increments (Øksendal, Theorem 4.1.2)

The core identity of the one-dimensional Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.1.2), for a process `X` whose increments along a sequence of partitions
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` with mesh tending to `0` are given exactly by
`ΔX_j = ∫_{τ_j}^{τ_{j+1}} u ds + v(τ_j) ΔB_j`, with `v` bounded and constant on each interval of
the partitions. The two limits in probability that the proof needs are hypotheses here: the
quadratic variation of `B` along the partitions, weighted by bounded adapted coefficients (`hQV`),
and the convergence of the Riemann sums `∑_j ∂ₓg(τ_j, X_{τ_j}) v(τ_j) ΔB_j` to the Itô integral
(`hI`).

## Main results

* `continuous_comp_path`: a function continuous on `[0, ∞) × ℝ` along a continuous path is
  continuous.
* `exists_bound_partials_of_support`: if `g` vanishes for `|x| ≥ R`, its partial derivatives
  `∂ₜg`, `∂ₓg` and `∂ₓₓg` are bounded on `[0, t] × ℝ`.
* `ae_eq_ito_formula_of_increments_of_limits`: almost surely,
  `g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²) ds + ∫_0^t ∂ₓg v dB`.

## Method

Mathlib has no arithmetic of limits in probability, so the proof passes to one subsequence of the
partitions along which the three limits in probability hold almost surely, and then argues path
by path. On a fixed path, the Taylor expansion along the partitions
(`tendsto_ito_taylor_sum_sub`) writes `g(t, X_t) - g(0, X_0)` as a vanishing error plus the sums
`∑_j ∂ₜg Δτ_j`, `∑_j ∂ₓg ∫_j u`, `∑_j ∂ₓg v_j ΔB_j` and `½ ∑_j ∂ₓₓg v_j² ΔB_j²`. The first two are
Riemann sums (`tendsto_sum_mul_integral_timeVolume`), the third tends to the Itô integral, and
the last differs from the Riemann sum `½ ∑_j ∂ₓₓg v_j² Δτ_j` by a quantity that tends to `0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- A function continuous on `[0, ∞) × ℝ` along a continuous path is continuous. -/
theorem continuous_comp_path {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ)) {x : ℝ≥0 → ℝ}
    (hx : Continuous x) : Continuous fun s : ℝ≥0 ↦ G s (x s) :=
  hG.comp_continuous (NNReal.continuous_coe.prodMk hx) fun s ↦
    ⟨NNReal.coe_nonneg s, Set.mem_univ _⟩

/-- If `g` vanishes for `|x| ≥ R`, its three partial derivatives are bounded on `[0, t] × ℝ`. -/
theorem exists_bound_partials_of_support {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {R : ℝ}
    (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0) (t : ℝ) :
    ∃ D, ∀ s x, 0 ≤ s → s ≤ t → |derivWithin (fun r ↦ g r x) (Set.Ici 0) s| ≤ D ∧
      |deriv (g s) x| ≤ D ∧ |deriv (deriv (g s)) x| ≤ D := by
  have hsub : Set.Icc (0 : ℝ) t ×ˢ Set.Icc (-R) R ⊆ Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)
  have hK : IsCompact (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D₁, hD₁⟩ := hK.exists_bound_of_continuousOn ((continuousOn_partialTime hg).mono hsub)
  obtain ⟨D₂, hD₂⟩ := hK.exists_bound_of_continuousOn ((continuousOn_partialSpace hg).mono hsub)
  obtain ⟨D₃, hD₃⟩ := hK.exists_bound_of_continuousOn ((continuousOn_partialSpace2 hg).mono hsub)
  refine ⟨max (max D₁ D₂) (max D₃ 0), fun s x hs hst ↦ ?_⟩
  rcases le_or_gt |x| R with hx | hx
  · have hp : ((s, x) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (-R) R :=
      ⟨⟨hs, hst⟩, abs_le.1 hx⟩
    have h₁ := hD₁ _ hp
    have h₂ := hD₂ _ hp
    have h₃ := hD₃ _ hp
    simp only [Real.norm_eq_abs] at h₁ h₂ h₃
    refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · have hD0 : (0 : ℝ) ≤ max (max D₁ D₂) (max D₃ 0) :=
      (le_max_right _ _).trans (le_max_right _ _)
    -- Near `x`, the slice `g s` vanishes.
    have hev : g s =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hgR s y hs (le_of_lt hy)
    have h₂ : deriv (g s) x = 0 := by
      rw [hev.deriv_eq]
      simp
    have h₃ : deriv (deriv (g s)) x = 0 := by
      rw [hev.deriv.deriv_eq]
      simp
    have h₁ : derivWithin (fun r ↦ g r x) (Set.Ici 0) s = 0 := by
      rw [derivWithin_congr (f := fun _ ↦ (0 : ℝ)) (fun r hr ↦ hgR r x hr hx.le)
        (hgR s x hs hx.le)]
      simp
    rw [h₁, h₂, h₃, abs_zero]
    exact ⟨hD0, hD0, hD0⟩

/-! ### Lebesgue measure on an interval -/

/-- Almost every point for Lebesgue measure on `[a, b]` lies in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume (a b : ℝ≥0) : ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- Almost every point for Lebesgue measure on `[a, b]` differs from a given point. -/
private lemma ae_ne_timeVolume (a b x : ℝ≥0) : ∀ᵐ s ∂(timeVolume a b), s ≠ x := by
  have h0 : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {x} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  have h : timeVolume a b {x} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs
  simpa using hs

/-- Lebesgue measure on `[a, b]` has total mass `b - a`, for `a ≤ b`. -/
private lemma timeVolume_real_univ {a b : ℝ≥0} (hab : a ≤ b) :
    (timeVolume a b).real Set.univ = (b : ℝ) - a := by
  rw [measureReal_def, timeVolume, Measure.restrict_apply_univ,
    measurableEmbedding_coe_nnreal'.comap_apply, NNReal.image_coe_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))]

/-- The integral of `1` over `[a, b]` is `b - a`, for `a ≤ b`. -/
private lemma integral_one_timeVolume {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ _, (1 : ℝ) ∂(timeVolume a b) = (b : ℝ) - a := by
  rw [integral_const, smul_eq_mul, mul_one, timeVolume_real_univ hab]

/-- If `v` equals `v a` on `[a, b)`, then `∫_a^b v² = v(a)² (b - a)`. -/
private lemma integral_sq_timeVolume_of_eq {v : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hv : ∀ s ∈ Set.Ico a b, v s = v a) :
    ∫ s, v s ^ 2 ∂(timeVolume a b) = v a ^ 2 * ((b : ℝ) - a) := by
  have hae : (fun s ↦ v s ^ 2) =ᵐ[timeVolume a b] fun _ ↦ v a ^ 2 := by
    filter_upwards [ae_mem_Icc_timeVolume a b, ae_ne_timeVolume a b b] with s hs hne
    rw [hv s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, timeVolume_real_univ hab, mul_comm]

/-- A continuous function is integrable for Lebesgue measure on `[a, b]`. -/
private lemma integrable_timeVolume_of_continuous {h : ℝ≥0 → ℝ} (hh : Continuous h)
    (a b : ℝ≥0) : Integrable h (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact Integrable.of_bound hh.aestronglyMeasurable C
    ((ae_mem_Icc_timeVolume a b).mono fun s hs ↦ hC s hs)

/-- A continuous function times an integrable one is integrable for Lebesgue measure on
`[a, b]`. -/
private lemma integrable_mul_timeVolume_of_continuous {h w : ℝ≥0 → ℝ} (hh : Continuous h)
    {a b : ℝ≥0} (hw : Integrable w (timeVolume a b)) :
    Integrable (fun s ↦ h s * w s) (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact hw.bdd_mul hh.aestronglyMeasurable ((ae_mem_Icc_timeVolume a b).mono fun s hs ↦ hC s hs)

/-! ### Subsequences converging almost surely -/

/-- Three sequences that converge in measure have a common subsequence along which all three
converge almost everywhere. -/
private lemma exists_strictMono_ae_tendsto₃ {f₁ f₂ f₃ : ℕ → Ω → ℝ} {g₁ g₂ g₃ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂)
    (h₃ : TendstoInMeasure P f₃ atTop g₃) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ f₁ (ns k) ω) atTop (𝓝 (g₁ ω)) ∧
      Tendsto (fun k ↦ f₂ (ns k) ω) atTop (𝓝 (g₂ ω)) ∧
      Tendsto (fun k ↦ f₃ (ns k) ω) atTop (𝓝 (g₃ ω)) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, e₂⟩ := (h₂.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₃, hn₃, e₃⟩ := (h₃.comp (hn₁.comp hn₂).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨n₁ ∘ n₂ ∘ n₃, hn₁.comp (hn₂.comp hn₃), ?_⟩
  filter_upwards [e₁, e₂, e₃] with ω h₁ω h₂ω h₃ω
  exact ⟨h₁ω.comp (hn₂.comp hn₃).tendsto_atTop, h₂ω.comp hn₃.tendsto_atTop, h₃ω⟩

/-! ### The identity along one path -/

/-- **The Itô formula along one path.** Along partitions of `[0, t]` whose mesh tends to `0`, let
the increments of a continuous `x` be `Δx_j = ∫_{τ_j}^{τ_{j+1}} u + v(τ_j) Δb_j`, with `u`
integrable, `b` continuous, and `v` measurable, bounded and constant on each interval of the
partitions. If `∑_j ∂ₓₓg_j v_j² (Δb_j² - Δτ_j)` and `∑_j v_j² (Δb_j² - Δτ_j)` tend to `0` and
`∑_j ∂ₓg_j v_j Δb_j` tends to `I`, then
`g(t, x_t) = g(0, x_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²) ds + I`. -/
private theorem eq_ito_formula_path {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {x b u v : ℝ≥0 → ℝ} (hx : Continuous x) (hb : Continuous b)
    (hu : Integrable u (timeVolume 0 t)) (hvm : Measurable v) {M : ℝ} (hvM : ∀ s, |v s| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j))
    (hΔ : ∀ N, ∀ j < K N, x (τ N (j + 1)) - x (τ N j) =
      ∫ s, u s ∂(timeVolume (τ N j) (τ N (j + 1))) + v (τ N j) * (b (τ N (j + 1)) - b (τ N j)))
    (h₁ : Tendsto (fun N ↦
      ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          (b (τ N (j + 1)) - b (τ N j)) ^ 2 -
        ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          ((τ N (j + 1) : ℝ) - τ N j)) atTop (𝓝 0))
    (h₂ : Tendsto (fun N ↦
      ∑ j ∈ Finset.range (K N), v (τ N j) ^ 2 * (b (τ N (j + 1)) - b (τ N j)) ^ 2 -
        ∑ j ∈ Finset.range (K N), v (τ N j) ^ 2 * ((τ N (j + 1) : ℝ) - τ N j)) atTop (𝓝 0))
    {I : ℝ} (hI : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      deriv (g (τ N j)) (x (τ N j)) * v (τ N j) * (b (τ N (j + 1)) - b (τ N j))) atTop (𝓝 I)) :
    g t (x t) = g 0 (x 0) + ∫ s, (derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s +
      deriv (g s) (x s) * u s + deriv (deriv (g s)) (x s) * v s ^ 2 / 2) ∂(timeVolume 0 t) +
      I := by
  -- The partial derivatives along the path are continuous.
  have hcT : Continuous fun s : ℝ≥0 ↦ derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s :=
    continuous_comp_path (G := fun s y ↦ derivWithin (fun r ↦ g r y) (Set.Ici 0) s)
      (continuousOn_partialTime hg) hx
  have hc1 : Continuous fun s : ℝ≥0 ↦ deriv (g s) (x s) :=
    continuous_comp_path (G := fun s y ↦ deriv (g s) y) (continuousOn_partialSpace hg) hx
  have hc2 : Continuous fun s : ℝ≥0 ↦ deriv (deriv (g s)) (x s) :=
    continuous_comp_path (G := fun s y ↦ deriv (deriv (g s)) y)
      (continuousOn_partialSpace2 hg) hx
  -- Integrability.
  have hv2M : ∀ s, v s ^ 2 ≤ M ^ 2 := fun s ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvM s) 2
  have hv2 : Integrable (fun s ↦ v s ^ 2) (timeVolume 0 t) :=
    Integrable.of_bound (hvm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hv2M s)
  have hiT := integrable_timeVolume_of_continuous hcT 0 t
  have hi1 := integrable_mul_timeVolume_of_continuous hc1 hu
  have hi2 := integrable_mul_timeVolume_of_continuous hc2 hv2
  -- Facts about the partitions.
  have hle : ∀ N j, (τ N j : ℝ) ≤ τ N (j + 1) := fun N j ↦ NNReal.coe_le_coe.2 (hτ N j.le_succ)
  have hsumτ : ∀ N, ∑ j ∈ Finset.range (K N), ((τ N (j + 1) : ℝ) - τ N j) = t := by
    intro N
    have h := Finset.sum_range_sub (fun j ↦ (τ N j : ℝ)) (K N)
    simp only [hτK, hτ0, NNReal.coe_zero, sub_zero] at h
    exact h
  -- The sums `∑_j v_j² Δb_j²` are bounded.
  obtain ⟨C₀, hC₀⟩ := h₂.bddAbove_range
  have hQ : ∀ N, ∑ j ∈ Finset.range (K N), v (τ N j) ^ 2 * (b (τ N (j + 1)) - b (τ N j)) ^ 2 ≤
      C₀ + M ^ 2 * t := by
    intro N
    have h1 := hC₀ ⟨N, rfl⟩
    have h2 : ∑ j ∈ Finset.range (K N), v (τ N j) ^ 2 * ((τ N (j + 1) : ℝ) - τ N j) ≤
        M ^ 2 * t := by
      rw [← hsumτ N, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hv2M _) (sub_nonneg.2 (hle N j))
    linarith
  -- The Taylor expansion and the Riemann sums.
  have hE := tendsto_ito_taylor_sum_sub hτ hτ0 hτK hmesh hg hx hb hu hvM hΔ hQ
  have hA : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j))
      atTop (𝓝 (∫ s, derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s ∂(timeVolume 0 t))) := by
    have h := tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh hcT.continuousOn
      (integrable_const (1 : ℝ))
    simp only [mul_one] at h
    refine h.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_one_timeVolume (hτ N j.le_succ)]
  have hU := tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh hc1.continuousOn hu
  have hS : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 * ((τ N (j + 1) : ℝ) - τ N j))
      atTop (𝓝 (∫ s, deriv (deriv (g s)) (x s) * v s ^ 2 ∂(timeVolume 0 t))) := by
    refine (tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh hc2.continuousOn hv2).congr
      fun N ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_sq_timeVolume_of_eq (hτ N j.le_succ) (hvτ N j (Finset.mem_range.1 hj)),
      mul_assoc]
  -- The exact decomposition of the Taylor sums.
  have hdec : ∀ N, ∑ j ∈ Finset.range (K N),
      (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j) +
        deriv (g (τ N j)) (x (τ N j)) * (x (τ N (j + 1)) - x (τ N j)) +
        deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          (b (τ N (j + 1)) - b (τ N j)) ^ 2 / 2) =
      ∑ j ∈ Finset.range (K N),
        derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j) +
      ∑ j ∈ Finset.range (K N),
        deriv (g (τ N j)) (x (τ N j)) * ∫ s, u s ∂(timeVolume (τ N j) (τ N (j + 1))) +
      ∑ j ∈ Finset.range (K N),
        deriv (g (τ N j)) (x (τ N j)) * v (τ N j) * (b (τ N (j + 1)) - b (τ N j)) +
      (∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          (b (τ N (j + 1)) - b (τ N j)) ^ 2 -
        ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          ((τ N (j + 1) : ℝ) - τ N j)) / 2 +
      (∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (x (τ N j)) * v (τ N j) ^ 2 *
          ((τ N (j + 1) : ℝ) - τ N j)) / 2 := by
    intro N
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hΔ N j (Finset.mem_range.1 hj)]
    ring
  -- Pass to the limit.
  have hlim := hE.add ((((hA.add hU).add hI).add (h₁.div_const 2)).add (hS.div_const 2))
  have heq := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr (f₂ := fun _ ↦ g t (x t) - g 0 (x 0)) fun N ↦ by
      rw [hdec N]
      ring)
  have hint : ∫ s, (derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s +
      deriv (g s) (x s) * u s + deriv (deriv (g s)) (x s) * v s ^ 2 / 2) ∂(timeVolume 0 t) =
      ∫ s, derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s ∂(timeVolume 0 t) +
        ∫ s, deriv (g s) (x s) * u s ∂(timeVolume 0 t) +
        (∫ s, deriv (deriv (g s)) (x s) * v s ^ 2 ∂(timeVolume 0 t)) / 2 := by
    have h12 : Integrable (fun s ↦ derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s +
        deriv (g s) (x s) * u s) (timeVolume 0 t) := hiT.add hi1
    have h3 : Integrable (fun s : ℝ≥0 ↦ deriv (deriv (g s)) (x s) * v s ^ 2 / 2)
        (timeVolume 0 t) := hi2.div_const 2
    rw [integral_add h12 h3, integral_add hiT hi1, integral_div]
  rw [hint]
  linarith

/-- **The Itô formula along exact increments** (Øksendal, proof of Theorem 4.1.2): let the
increments of `X` along partitions `τ N` of `[0, t]` whose mesh tends to `0` be, almost surely,
`ΔX_j = ∫_{τ_j}^{τ_{j+1}} u ds + v(τ_j) ΔB_j`, with the paths of `X` and `B` almost surely
continuous, the paths of `u` almost surely integrable on `[0, t]`, and `v` adapted, bounded and
constant on each interval of the partitions.
Let `g` be `C²` on `[0, ∞) × ℝ` and vanish for `|x| ≥ R`. Assume that, for bounded coefficients
`a_j` measurable for `ℱ (τ_j)`, `∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j` tends to `0` in probability
(`hQV`), and that `∑_j ∂ₓg(τ_j, X_{τ_j}) v(τ_j) ΔB_j` tends in probability to the Itô integral
`∫_0^t ∂ₓg(s, X_s) v_s dB_s` (`hI`). Then, almost surely,
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∂ₓg u + ½ ∂ₓₓg v²) ds + ∫_0^t ∂ₓg v dB`. -/
theorem ae_eq_ito_formula_of_increments_of_limits
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {X u v : ℝ≥0 → Ω → ℝ} (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω) (hum : Measurable (Function.uncurry u))
    (hu : ∀ᵐ ω ∂P, ∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t) < ∞)
    (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) {M : ℝ}
    (hvM : ∀ s ω, |v s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j))
    (hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, X (τ N (j + 1)) ω - X (τ N j) ω =
      ∫ s, u s ω ∂(timeVolume (τ N j) (τ N (j + 1))) +
        v (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ |x| → g s x = 0)
    (hQV : ∀ a : ℕ → ℕ → Ω → ℝ, (∀ N j, Measurable[ℱ (τ N j)] (a N j)) → ∀ C : ℝ,
      (∀ N j ω, |a N j ω| ≤ C) →
      TendstoInMeasure P (fun N ω ↦
        ∑ j ∈ Finset.range (K N), a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), a N j ω * ((τ N (j + 1) : ℝ) - τ N j)) atTop 0)
    (hI : TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N),
        deriv (g (τ N j)) (X (τ N j) ω) * v (τ N j) ω * (B (τ N (j + 1)) ω - B (τ N j) ω))
      atTop (itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω))) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s + deriv (g s) (X s ω) * u s ω +
        deriv (deriv (g s)) (X s ω) * v s ω ^ 2 / 2) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun s ω ↦ deriv (g s) (X s ω) * v s ω) ω := by
  -- Bounds on the partial derivatives of `g` over `[0, t] × ℝ`, and on `v²`.
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support hg hgR t
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 le_rfl t.2).1
  have hv2M : ∀ s ω, v s ω ^ 2 ≤ M ^ 2 := fun s ω ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvM s ω) 2
  -- The quadratic variations weighted by `∂ₓₓg(τ_j, X_{τ_j}) v_j²` and by `v_j²`.
  have hQ₁ := hQV (fun N j ω ↦ if j < K N then
      deriv (deriv (g (τ N j))) (X (τ N j) ω) * v (τ N j) ω ^ 2 else 0)
    (fun N j ↦ by
      by_cases hj : j < K N
      · simp only [hj, ↓reduceIte]
        exact (adapted_comp_of_continuousOn (G := fun s y ↦ deriv (deriv (g s)) y)
          (continuousOn_partialSpace2 hg) hXa (τ N j)).mul ((hva _).pow_const 2)
      · simp only [hj, ↓reduceIte]
        exact measurable_const)
    (D * M ^ 2) (fun N j ω ↦ by
      by_cases hj : j < K N
      · simp only [hj, ↓reduceIte]
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v (τ N j) ω))]
        exact mul_le_mul (hD _ _ (NNReal.coe_nonneg _)
          (NNReal.coe_le_coe.2 ((hτ N hj.le).trans_eq (hτK N)))).2.2 (hv2M _ _)
          (sq_nonneg _) hD0
      · simp only [hj, ↓reduceIte, abs_zero]
        exact mul_nonneg hD0 (sq_nonneg _))
  have hQ₂ := hQV (fun N j ω ↦ v (τ N j) ω ^ 2) (fun N j ↦ (hva _).pow_const 2) (M ^ 2)
    (fun N j ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hv2M _ _)
  -- One subsequence along which the three limits hold almost surely, then path by path.
  obtain ⟨ns, hns, hae⟩ := exists_strictMono_ae_tendsto₃ hQ₁ hQ₂ hI
  filter_upwards [hBc, hXc, hu, hΔ, hae] with ω hBω hXω huω hΔω hω
  obtain ⟨h₁ω, h₂ω, h₃ω⟩ := hω
  exact eq_ito_formula_path (t := t) (K := fun k ↦ K (ns k)) (τ := fun k ↦ τ (ns k))
    (x := fun s ↦ X s ω) (b := fun s ↦ B s ω) (u := fun s ↦ u s ω) (v := fun s ↦ v s ω)
    (fun k ↦ hτ (ns k)) (fun k ↦ hτ0 (ns k)) (fun k ↦ hτK (ns k))
    (hmesh.comp hns.tendsto_atTop) hg hXω hBω ⟨hum.of_uncurry_right.aestronglyMeasurable, huω⟩
    hvm.of_uncurry_right (fun s ↦ hvM s ω)
    (fun k j hj s hs ↦ congrFun (hvτ (ns k) j hj s hs) ω) (fun k ↦ hΔω (ns k))
    (h₁ω.congr fun k ↦ by
      congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_ <;>
        simp only [Finset.mem_range.1 hj, ↓reduceIte])
    h₂ω h₃ω

end AnalysisBase.Stochastic
