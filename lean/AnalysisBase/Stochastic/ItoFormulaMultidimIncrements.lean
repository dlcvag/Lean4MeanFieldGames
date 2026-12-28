/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoFormulaMultidimPartition
import AnalysisBase.Stochastic.ItoFormulaMultidimRegularity
import AnalysisBase.Stochastic.ItoFormulaPartition

/-!
# The general Itô formula along exact increments (Øksendal, Theorem 4.2.1)

The core identity of the general, `n`-dimensional Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.2.1), for a process `X` in `ℝⁿ` whose increments along a sequence of
partitions `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` of `[0, t]` with mesh tending to `0` are given exactly by
`ΔXᵢ(j) = ∫_{τ_j}^{τ_{j+1}} uᵢ ds + ∑_l v_il(τ_j) ΔB_l(j)`, with the `v_il` bounded and constant
on each interval of the partitions, and `B` in `ℝᵐ`. The two limits in probability that the proof
needs are hypotheses here: the rule `dB_l dB_l' = δ_ll' dt` along the partitions, with bounded
adapted matrix weights (`hQV`), and the convergence of the sums
`∑_j ∑_l (∑ᵢ ∂ᵢg(τ_j, X_{τ_j}) v_il(τ_j)) ΔB_l(j)` to the Itô integrals (`hI`). This file is the
`n`-dimensional analogue of `AnalysisBase.Stochastic.ItoFormulaIncrements`.

Here `∂ᵢg(s, y) = Dg(s, y) eᵢ` and `∂ᵢⱼg(s, y)` is the derivative in the direction `e_j` of
`∂ᵢg(s, ·)` at `y`, with `eᵢ = EuclideanSpace.single i 1`.

## Main results

* `exists_bound_partials_of_support_multidim`: if `g` vanishes for `‖x‖ ≥ R`, its partial
  derivatives `∂ₜg`, `∂ᵢg` and `∂ᵢⱼg` are bounded on `[0, t] × ℝⁿ`.
* `eq_ito_formula_path_multidim`: the formula along one path, with the limits of the sums of the
  second-order terms and of the stochastic terms as hypotheses.
* `ae_eq_ito_formula_multidim_of_increments_of_limits`: almost surely,
  `g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl) ds
    + ∑_l ∫_0^t ∑ᵢ ∂ᵢg v_il dB_l`.

## Method

As in one dimension, the proof passes to one subsequence of the partitions along which the limits
in probability hold almost surely, and then argues path by path. On a fixed path, write
`ΔX(j) = U_j + V_j` with `(U_j)ᵢ = ∫_{τ_j}^{τ_{j+1}} uᵢ` and `(V_j)ᵢ = ∑_l v_il(τ_j) ΔB_l(j)`.
The Taylor expansion along the partitions (`tendsto_ito_taylor_sum_sub_multidim`) writes
`g(t, X_t) - g(0, X_0)` as a vanishing error plus the sums of `∂ₜg Δτ_j`, of
`Dg ΔX(j) = ∑ᵢ ∂ᵢg (U_j)ᵢ + ∑_l (∑ᵢ ∂ᵢg v_il) ΔB_l(j)` and of
`½ D²g V_j V_j = ½ ∑_{l, l'} (∑ᵢⱼ ∂ᵢⱼg v_il v_jl') ΔB_l(j) ΔB_l'(j)`. The first two are Riemann
sums (`tendsto_sum_mul_integral_timeVolume`), the third tends to the Itô integrals, and the last
differs from the Riemann sum `½ ∑_j ∑_l (∑ᵢⱼ ∂ᵢⱼg v_il v_jl) Δτ_j` by a quantity that tends to `0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {n m : ℕ}

/-! ### Partial derivatives -/

/-- `∂ᵢg(s, y) = Dg(s, y) eᵢ` is continuous on `[0, ∞) × ℝⁿ`. -/
private lemma continuousOn_partial_inc {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (i : Fin n) :
    ContinuousOn (Function.uncurry fun s y ↦ fderiv ℝ (g s) y (EuclideanSpace.single i 1))
      (Set.Ici 0 ×ˢ Set.univ) :=
  (continuousOn_fderiv_slice_multidim hg).clm_apply continuousOn_const

/-- `∂ᵢⱼg(s, y)`, the derivative in the direction `e_j` of `∂ᵢg(s, ·)` at `y`, is continuous on
`[0, ∞) × ℝⁿ`. -/
private lemma continuousOn_partial2_inc {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (i j : Fin n) :
    ContinuousOn (Function.uncurry fun s y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single j 1)) (Set.Ici 0 ×ˢ Set.univ) := by
  refine (((continuousOn_fderiv_fderiv_slice_multidim hg).clm_apply
    (continuousOn_const (c := EuclideanSpace.single j 1))).clm_apply
      (continuousOn_const (c := EuclideanSpace.single i 1))).congr fun q hq ↦ ?_
  exact fderiv_partial_eq_fderiv_fderiv (contDiff_slice_space_multidim hg hq.1) q.2 i j

/-- A function continuous on `[0, ∞) × ℝⁿ` along a continuous path is continuous. -/
private lemma continuous_comp_path_inc {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    Continuous fun s : ℝ≥0 ↦ G s (x s) :=
  hG.comp_continuous (NNReal.continuous_coe.prodMk hx) fun s ↦
    ⟨NNReal.coe_nonneg s, Set.mem_univ _⟩

/-- If `g` vanishes for `‖x‖ ≥ R`, its partial derivatives `∂ₜg`, `∂ᵢg` and `∂ᵢⱼg` are bounded on
`[0, t] × ℝⁿ`. -/
theorem exists_bound_partials_of_support_multidim {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {R : ℝ}
    (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) (t : ℝ) :
    ∃ D, ∀ s x, 0 ≤ s → s ≤ t → |derivWithin (fun r ↦ g r x) (Set.Ici 0) s| ≤ D ∧
      (∀ i, |fderiv ℝ (g s) x (EuclideanSpace.single i 1)| ≤ D) ∧
      ∀ i j, |fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)| ≤ D := by
  -- Bounds on `∂ₜg`, `Dg` and `D²g` over the compact set `[0, t] × closedBall 0 R`.
  have hsub : Set.Icc (0 : ℝ) t ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)
  have hK : IsCompact (Set.Icc (0 : ℝ) t ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨D₁, hD₁⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_partialTime_multidim hg).mono hsub)
  obtain ⟨D₂, hD₂⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_fderiv_slice_multidim hg).mono hsub)
  obtain ⟨D₃, hD₃⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_fderiv_fderiv_slice_multidim hg).mono hsub)
  refine ⟨max (max D₁ D₂) (max D₃ 0), fun s x hs hst ↦ ?_⟩
  have hD0 : (0 : ℝ) ≤ max (max D₁ D₂) (max D₃ 0) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have he : ∀ i : Fin n, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by simp
  rcases le_or_gt ‖x‖ R with hx | hx
  · have hp : ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)) ∈
        Set.Icc (0 : ℝ) t ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      ⟨⟨hs, hst⟩, mem_closedBall_zero_iff.2 hx⟩
    have h₁ := hD₁ _ hp
    have h₂ := hD₂ _ hp
    have h₃ := hD₃ _ hp
    rw [Real.norm_eq_abs] at h₁
    refine ⟨h₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (g s) x (EuclideanSpace.single i 1)‖
          ≤ ‖fderiv ℝ (g s) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (g s) x‖ := by rw [he, mul_one]
        _ ≤ D₂ := h₂
        _ ≤ _ := (le_max_right _ _).trans (le_max_left _ _)
    · rw [fderiv_partial_eq_fderiv_fderiv (contDiff_slice_space_multidim hg hs) x i j,
        ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ (g s)) x (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (g s)) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ *
              ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ = ‖fderiv ℝ (fderiv ℝ (g s)) x‖ := by rw [he, he, mul_one, mul_one]
        _ ≤ D₃ := h₃
        _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · -- Near `x`, the slice `g s` and its derivative vanish.
    have hev : g s =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hgR s y hs (le_of_lt hy)
    have hDg : fderiv ℝ (g s) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
      rw [hy, fderiv_fun_const]
      rfl
    have h₂ : ∀ i, fderiv ℝ (g s) x (EuclideanSpace.single i 1) = 0 := fun i ↦ by
      rw [hDg.eq_of_nhds]
      rfl
    have h₃ : ∀ i j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) = 0 := fun i j ↦ by
      have hDi : (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
          fun _ ↦ 0 := by
        filter_upwards [hDg] with y hy
        rw [hy]
        rfl
      rw [hDi.fderiv_eq, fderiv_const_apply]
      rfl
    have h₁ : derivWithin (fun r ↦ g r x) (Set.Ici 0) s = 0 := by
      rw [derivWithin_congr (f := fun _ ↦ (0 : ℝ)) (fun r hr ↦ hgR r x hr hx.le)
        (hgR s x hs hx.le)]
      simp
    refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [h₁, abs_zero]
      exact hD0
    · rw [h₂ i, abs_zero]
      exact hD0
    · rw [h₃ i j, abs_zero]
      exact hD0

/-! ### Lebesgue measure on an interval -/

/-- Almost every point for Lebesgue measure on `[a, b]` lies in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume_inc (a b : ℝ≥0) : ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- Almost every point for Lebesgue measure on `[a, b]` differs from a given point. -/
private lemma ae_ne_timeVolume_inc (a b x : ℝ≥0) : ∀ᵐ s ∂(timeVolume a b), s ≠ x := by
  have h0 : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {x} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  have h : timeVolume a b {x} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs
  simpa using hs

/-- Lebesgue measure on `[a, b]` has total mass `b - a`, for `a ≤ b`. -/
private lemma timeVolume_real_univ_inc {a b : ℝ≥0} (hab : a ≤ b) :
    (timeVolume a b).real Set.univ = (b : ℝ) - a := by
  rw [measureReal_def, timeVolume, Measure.restrict_apply_univ,
    measurableEmbedding_coe_nnreal'.comap_apply, NNReal.image_coe_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))]

/-- The integral of `1` over `[a, b]` is `b - a`, for `a ≤ b`. -/
private lemma integral_one_timeVolume_inc {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ _, (1 : ℝ) ∂(timeVolume a b) = (b : ℝ) - a := by
  rw [integral_const, smul_eq_mul, mul_one, timeVolume_real_univ_inc hab]

/-- If `w` equals `w a` on `[a, b)`, then `∫_a^b w = w(a) (b - a)`. -/
private lemma integral_timeVolume_of_eq_inc {w : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hw : ∀ s ∈ Set.Ico a b, w s = w a) :
    ∫ s, w s ∂(timeVolume a b) = w a * ((b : ℝ) - a) := by
  have hae : w =ᵐ[timeVolume a b] fun _ ↦ w a := by
    filter_upwards [ae_mem_Icc_timeVolume_inc a b, ae_ne_timeVolume_inc a b b] with s hs hne
    exact hw s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, timeVolume_real_univ_inc hab, mul_comm]

/-- A continuous function is integrable for Lebesgue measure on `[a, b]`. -/
private lemma integrable_timeVolume_of_continuous_inc {h : ℝ≥0 → ℝ} (hh : Continuous h)
    (a b : ℝ≥0) : Integrable h (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact Integrable.of_bound hh.aestronglyMeasurable C
    ((ae_mem_Icc_timeVolume_inc a b).mono fun s hs ↦ hC s hs)

/-- A continuous function times an integrable one is integrable for Lebesgue measure on
`[a, b]`. -/
private lemma integrable_mul_timeVolume_of_continuous_inc {h w : ℝ≥0 → ℝ} (hh : Continuous h)
    {a b : ℝ≥0} (hw : Integrable w (timeVolume a b)) :
    Integrable (fun s ↦ h s * w s) (timeVolume a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hh.continuousOn
  exact hw.bdd_mul hh.aestronglyMeasurable
    ((ae_mem_Icc_timeVolume_inc a b).mono fun s hs ↦ hC s hs)

/-! ### Finite sums -/

/-- In `ℝⁿ`, `‖y‖ ≤ ∑ᵢ |yᵢ|`. -/
private lemma norm_le_sum_abs_inc (y : EuclideanSpace ℝ (Fin n)) : ‖y‖ ≤ ∑ i, |y i| := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  calc ‖y‖ = ‖∑ i, y i • EuclideanSpace.single i (1 : ℝ)‖ := congrArg _ hy
    _ ≤ ∑ i, ‖y i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i, |y i| := by simp [norm_smul]

/-- `∑ᵢ (Uᵢ + ∑ₗ wᵢₗ dₗ) aᵢ = ∑ᵢ aᵢ Uᵢ + ∑ₗ (∑ᵢ aᵢ wᵢₗ) dₗ`: the first-order term in coordinates. -/
private lemma sum_add_sum_mul_eq_inc {ι κ : Type*} [Fintype ι] [Fintype κ] (a U : ι → ℝ)
    (w : ι → κ → ℝ) (d : κ → ℝ) :
    ∑ i, (U i + ∑ l, w i l * d l) * a i = ∑ i, a i * U i + ∑ l, (∑ i, a i * w i l) * d l := by
  have h1 : ∀ i, (U i + ∑ l, w i l * d l) * a i = a i * U i + ∑ l, a i * w i l * d l :=
    fun i ↦ by
      rw [add_mul, Finset.sum_mul, mul_comm (U i)]
      exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by ring)
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm)

/-- `∑ᵢ (∑ₗ wᵢₗ dₗ)² = ∑ₗ ∑ₗ' (∑ᵢ wᵢₗ wᵢₗ') dₗ dₗ'`: the squared norm of `V_j` in coordinates. -/
private lemma sum_sq_sum_mul_eq_inc {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ)
    (d : κ → ℝ) :
    ∑ i, (∑ l, w i l * d l) ^ 2 = ∑ l, ∑ l', (∑ i, w i l * w i l') * (d l * d l') := by
  calc ∑ i, (∑ l, w i l * d l) ^ 2 = ∑ i, ∑ l, ∑ l', w i l * w i l' * (d l * d l') :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
    _ = ∑ l, ∑ i, ∑ l', w i l * w i l' * (d l * d l') := Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ i, w i l * w i l' * (d l * d l') :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ l', (∑ i, w i l * w i l') * (d l * d l') := by
        simp only [Finset.sum_mul]

/-- `∑ᵢ ∑ᵢ' (∑ₗ wᵢₗ dₗ) (∑ₗ' wᵢ'ₗ' dₗ') cᵢᵢ' = ∑ₗ ∑ₗ' (∑ᵢ ∑ᵢ' cᵢᵢ' wᵢₗ wᵢ'ₗ') dₗ dₗ'`: the
second-order term in coordinates. -/
private lemma sum_sum_mul_mul_eq_inc {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ι → ℝ)
    (w : ι → κ → ℝ) (d : κ → ℝ) :
    ∑ i, ∑ i', (∑ l, w i l * d l) * (∑ l', w i' l' * d l') * c i i' =
      ∑ l, ∑ l', (∑ i, ∑ i', c i i' * (w i l * w i' l')) * (d l * d l') := by
  have h : ∀ i i', (∑ l, w i l * d l) * (∑ l', w i' l' * d l') * c i i' =
      ∑ l, ∑ l', c i i' * (w i l * w i' l') * (d l * d l') := fun i i' ↦ by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l' _ ↦ by ring
  calc ∑ i, ∑ i', (∑ l, w i l * d l) * (∑ l', w i' l' * d l') * c i i'
      = ∑ i, ∑ i', ∑ l, ∑ l', c i i' * (w i l * w i' l') * (d l * d l') :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ h i i'
    _ = ∑ i, ∑ l, ∑ i', ∑ l', c i i' * (w i l * w i' l') * (d l * d l') :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ i', ∑ l', c i i' * (w i l * w i' l') * (d l * d l') := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ l', ∑ i', c i i' * (w i l * w i' l') * (d l * d l') :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ i, ∑ i', c i i' * (w i l * w i' l') * (d l * d l') :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ l', (∑ i, ∑ i', c i i' * (w i l * w i' l')) * (d l * d l') := by
        simp only [Finset.sum_mul]

/-- `∑ₗ (∑ᵢ ∑ᵢ' cᵢᵢ' wᵢₗ wᵢ'ₗ) e = ∑ᵢ ∑ᵢ' cᵢᵢ' ((∑ₗ wᵢₗ wᵢ'ₗ) e)`: the diagonal of the
second-order term. -/
private lemma sum_sum_sum_mul_diag_eq_inc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ι → ℝ) (w : ι → κ → ℝ) (e : ℝ) :
    ∑ l, (∑ i, ∑ i', c i i' * (w i l * w i' l)) * e =
      ∑ i, ∑ i', c i i' * ((∑ l, w i l * w i' l) * e) := by
  calc ∑ l, (∑ i, ∑ i', c i i' * (w i l * w i' l)) * e
      = ∑ l, ∑ i, ∑ i', c i i' * (w i l * w i' l * e) := by
        simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ l, ∑ i', c i i' * (w i l * w i' l * e) := Finset.sum_comm
    _ = ∑ i, ∑ i', ∑ l, c i i' * (w i l * w i' l * e) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ i', c i i' * ((∑ l, w i l * w i' l) * e) := by
        simp only [Finset.sum_mul, Finset.mul_sum]

/-! ### Subsequences converging almost surely -/

/-- Three sequences that converge in measure have a common subsequence along which all three
converge almost everywhere. -/
private lemma exists_strictMono_ae_tendsto₃_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f₁ f₂ f₃ : ℕ → Ω → ℝ} {g₁ g₂ g₃ : Ω → ℝ}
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

/-- **The general Itô formula along one path.** Along partitions of `[0, t]` whose mesh tends to
`0`, let the increments of a continuous path `x` in `ℝⁿ` be
`Δxᵢ(j) = ∫_{τ_j}^{τ_{j+1}} uᵢ + ∑_l v_il(τ_j) Δb_l(j)`, with the `uᵢ` integrable, `b` a
continuous path in `ℝᵐ`, and the `v_il` measurable, bounded and constant on each interval of the
partitions. If `∑_j ∑_{l, l'} c_ll'(j) Δb_l(j) Δb_l'(j) - ∑_j ∑_l c_ll(j) Δτ_j` tends to `0` for
the weights `c_ll'(j) = ∑ᵢ ∑ᵢ' ∂ᵢᵢ'g v_il v_i'l'` and `c_ll'(j) = ∑ᵢ v_il v_il'`, and
`∑_j ∑_l (∑ᵢ ∂ᵢg v_il) Δb_l(j)` tends to `I`, the derivatives being taken at `(τ_j, x(τ_j))`, then
`g(t, x_t) = g(0, x_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl) ds + I`. -/
theorem eq_ito_formula_path_multidim {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {b : ℝ≥0 → EuclideanSpace ℝ (Fin m)}
    {u : Fin n → ℝ≥0 → ℝ} {v : Fin n → Fin m → ℝ≥0 → ℝ}
    (hx : Continuous x) (hb : Continuous b) (hu : ∀ i, Integrable (u i) (timeVolume 0 t))
    (hvm : ∀ i l, Measurable (v i l)) {M : ℝ} (hvM : ∀ i l s, |v i l s| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), ∀ i l,
      v i l s = v i l (τ N j))
    (hΔ : ∀ N, ∀ j < K N, ∀ i, x (τ N (j + 1)) i - x (τ N j) i =
      ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))) +
        ∑ l, v i l (τ N j) * (b (τ N (j + 1)) l - b (τ N j) l))
    (h₁ : Tendsto (fun N ↦
      ∑ j ∈ Finset.range (K N), ∑ l, ∑ l',
          (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
              (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l' (τ N j))) *
            ((b (τ N (j + 1)) l - b (τ N j) l) * (b (τ N (j + 1)) l' - b (τ N j) l')) -
        ∑ j ∈ Finset.range (K N), ∑ l,
          (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
              (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l (τ N j))) *
            ((τ N (j + 1) : ℝ) - τ N j)) atTop (𝓝 0))
    (h₂ : Tendsto (fun N ↦
      ∑ j ∈ Finset.range (K N), ∑ l, ∑ l', (∑ i, v i l (τ N j) * v i l' (τ N j)) *
          ((b (τ N (j + 1)) l - b (τ N j) l) * (b (τ N (j + 1)) l' - b (τ N j) l')) -
        ∑ j ∈ Finset.range (K N), ∑ l, (∑ i, v i l (τ N j) * v i l (τ N j)) *
          ((τ N (j + 1) : ℝ) - τ N j)) atTop (𝓝 0))
    {I : ℝ} (hI : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N), ∑ l,
      (∑ i, fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) * v i l (τ N j)) *
        (b (τ N (j + 1)) l - b (τ N j) l)) atTop (𝓝 I)) :
    g t (x t) = g 0 (x 0) + ∫ s, (derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s +
      ∑ i, fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) * u i s +
      (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (x s)
          (EuclideanSpace.single j 1) * ∑ l, v i l s * v j l s) / 2) ∂(timeVolume 0 t) + I := by
  -- The coefficients along the path are continuous.
  have hcT : Continuous fun s : ℝ≥0 ↦ derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s :=
    continuous_comp_path_inc (G := fun s y ↦ derivWithin (fun r ↦ g r y) (Set.Ici 0) s)
      (continuousOn_partialTime_multidim hg) hx
  have hc1 : ∀ i, Continuous fun s : ℝ≥0 ↦ fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) :=
    fun i ↦ continuous_comp_path_inc (continuousOn_partial_inc hg i) hx
  have hc2 : ∀ i j, Continuous fun s : ℝ≥0 ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (x s)
        (EuclideanSpace.single j 1) :=
    fun i j ↦ continuous_comp_path_inc (continuousOn_partial2_inc hg i j) hx
  -- Integrability.
  have hvv : ∀ i j, Integrable (fun s ↦ ∑ l, v i l s * v j l s) (timeVolume 0 t) := fun i j ↦
    integrable_finsetSum _ fun l _ ↦ Integrable.of_bound
      ((hvm i l).mul (hvm j l)).aestronglyMeasurable (M * M) (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hvM i l s) (hvM j l s) (abs_nonneg _)
          ((abs_nonneg _).trans (hvM i l s)))
  have hiT := integrable_timeVolume_of_continuous_inc hcT 0 t
  have hi1 : ∀ i, Integrable
      (fun s : ℝ≥0 ↦ fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) * u i s)
      (timeVolume 0 t) :=
    fun i ↦ integrable_mul_timeVolume_of_continuous_inc (hc1 i) (hu i)
  have hi2 : ∀ i j, Integrable (fun s : ℝ≥0 ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (x s)
        (EuclideanSpace.single j 1) * ∑ l, v i l s * v j l s) (timeVolume 0 t) :=
    fun i j ↦ integrable_mul_timeVolume_of_continuous_inc (hc2 i j) (hvv i j)
  -- Facts about the partitions.
  have hle : ∀ N j, (τ N j : ℝ) ≤ τ N (j + 1) := fun N j ↦ NNReal.coe_le_coe.2 (hτ N j.le_succ)
  have hsumτ : ∀ N, ∑ j ∈ Finset.range (K N), ((τ N (j + 1) : ℝ) - τ N j) = t := by
    intro N
    have h := Finset.sum_range_sub (fun j ↦ (τ N j : ℝ)) (K N)
    simp only [hτK, hτ0, NNReal.coe_zero, sub_zero] at h
    exact h
  -- The increments split as `Δx_j = U_j + V_j`.
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → EuclideanSpace ℝ (Fin n), ∀ N j i,
      U N j i = ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))) :=
    ⟨fun N j ↦ WithLp.toLp 2 fun i ↦ ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))),
      fun _ _ _ ↦ rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℕ → EuclideanSpace ℝ (Fin n), ∀ N j i,
      V N j i = ∑ l, v i l (τ N j) * (b (τ N (j + 1)) l - b (τ N j) l) :=
    ⟨fun N j ↦ WithLp.toLp 2 fun i ↦ ∑ l, v i l (τ N j) * (b (τ N (j + 1)) l - b (τ N j) l),
      fun _ _ _ ↦ rfl⟩
  have hΔUV : ∀ N, ∀ j < K N, x (τ N (j + 1)) - x (τ N j) = U N j + V N j := by
    intro N j hj
    ext i
    rw [PiLp.sub_apply, PiLp.add_apply, hU, hV, hΔ N j hj i]
  -- `∑_j ‖U_j‖ ≤ ∑ᵢ ∫_0^t |uᵢ|`.
  have hUA : ∀ N, ∑ j ∈ Finset.range (K N), ‖U N j‖ ≤ ∑ i, ∫ s, |u i s| ∂(timeVolume 0 t) := by
    intro N
    calc ∑ j ∈ Finset.range (K N), ‖U N j‖
        ≤ ∑ j ∈ Finset.range (K N), ∑ i,
            ∫ s, |u i s| ∂(timeVolume (τ N j) (τ N (j + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦
            (norm_le_sum_abs_inc _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [hU]
          exact abs_integral_le_integral_abs
      _ = ∑ i, ∫ s, |u i s| ∂(timeVolume 0 t) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦
            (integral_timeVolume_eq_sum_partition hτ hτ0 hτK N (hu i).abs).symm
  -- `‖V_j‖ ≤ c ‖Δb_j‖`, which is uniformly small.
  obtain ⟨c, hc0, hVb⟩ : ∃ c : ℝ, 0 ≤ c ∧
      ∀ N j, ‖V N j‖ ≤ c * ‖b (τ N (j + 1)) - b (τ N j)‖ := by
    refine ⟨∑ _i : Fin n, ∑ _l : Fin m, |M|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg M, fun N j ↦ ?_⟩
    refine (norm_le_sum_abs_inc _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hV, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hbl : |b (τ N (j + 1)) l - b (τ N j) l| ≤ ‖b (τ N (j + 1)) - b (τ N j)‖ := by
      simpa using PiLp.norm_apply_le (b (τ N (j + 1)) - b (τ N j)) l
    rw [abs_mul]
    exact mul_le_mul ((hvM i l _).trans (le_abs_self M)) hbl (abs_nonneg _) (abs_nonneg M)
  have hVη : ∀ η > 0, ∀ᶠ N in atTop, ∀ j < K N, ‖V N j‖ ≤ η := by
    intro η hη
    have hc1' : 0 < c + 1 := by linarith
    filter_upwards [eventually_norm_sub_le_partition hτ hτK hmesh hb.continuousOn
      (div_pos hη hc1')] with N hN j hj
    have h1 := hN j hj (τ N (j + 1)) ⟨hτ N j.le_succ, le_rfl⟩
    calc ‖V N j‖ ≤ c * ‖b (τ N (j + 1)) - b (τ N j)‖ := hVb N j
      _ ≤ c * (η / (c + 1)) := mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ (c + 1) * (η / (c + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hη hc1').le
      _ = η := by field_simp
  -- `∑_j ‖V_j‖²` is bounded.
  have hVsq : ∀ N j, ‖V N j‖ ^ 2 = ∑ l, ∑ l', (∑ i, v i l (τ N j) * v i l' (τ N j)) *
      ((b (τ N (j + 1)) l - b (τ N j) l) * (b (τ N (j + 1)) l' - b (τ N j) l')) := by
    intro N j
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hV]
    exact sum_sq_sum_mul_eq_inc (fun i l ↦ v i l (τ N j))
      fun l ↦ b (τ N (j + 1)) l - b (τ N j) l
  obtain ⟨C₀, hC₀⟩ := h₂.bddAbove_range
  have hT₂ : ∀ N, ∑ j ∈ Finset.range (K N), ∑ l, (∑ i, v i l (τ N j) * v i l (τ N j)) *
      ((τ N (j + 1) : ℝ) - τ N j) ≤ (∑ _l : Fin m, ∑ _i : Fin n, M * M) * t := by
    intro N
    rw [← hsumτ N, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ ?_) (sub_nonneg.2 (hle N j))
    rw [← abs_mul_abs_self (v i l (τ N j))]
    exact mul_le_mul (hvM i l (τ N j)) (hvM i l (τ N j)) (abs_nonneg _)
      ((abs_nonneg _).trans (hvM i l (τ N j)))
  have hVQ : ∀ᶠ N in atTop, ∑ j ∈ Finset.range (K N), ‖V N j‖ ^ 2 ≤
      C₀ + (∑ _l : Fin m, ∑ _i : Fin n, M * M) * t := by
    refine Filter.Eventually.of_forall fun N ↦ ?_
    have h1 := hC₀ ⟨N, rfl⟩
    have h2 := hT₂ N
    simp only [hVsq]
    linarith
  -- The Taylor expansion along the partitions.
  have hE := tendsto_ito_taylor_sum_sub_multidim hτ hτ0 hτK hmesh hg hx hΔUV hUA hVη hVQ
  -- The Riemann sums.
  have hA : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N),
      derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j))
      atTop (𝓝 (∫ s, derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s ∂(timeVolume 0 t))) := by
    have h := tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh hcT.continuousOn
      (integrable_const (1 : ℝ))
    simp only [mul_one] at h
    refine h.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_one_timeVolume_inc (hτ N j.le_succ)]
  have hP : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N), ∑ i,
      fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) *
        ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))))
      atTop (𝓝 (∑ i, ∫ s, fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) * u i s
        ∂(timeVolume 0 t))) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK
      hmesh (hc1 i).continuousOn (hu i)).congr fun N ↦ Finset.sum_comm
  have hS : Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N), ∑ l,
      (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
          (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l (τ N j))) *
        ((τ N (j + 1) : ℝ) - τ N j))
      atTop (𝓝 (∑ i, ∑ i', ∫ s, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1))
          (x s) (EuclideanSpace.single i' 1) * ∑ l, v i l s * v i' l s ∂(timeVolume 0 t))) := by
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun i' _ ↦
      tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh (hc2 i i').continuousOn
        (hvv i i')).congr fun N ↦ ?_
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sum_sum_sum_mul_diag_eq_inc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [integral_timeVolume_of_eq_inc (hτ N j.le_succ) fun s hs ↦ by
      simp only [hvτ N j (Finset.mem_range.1 hj) s hs]]
  -- The terms of the Taylor sums in coordinates.
  have hlin : ∀ N, ∀ j < K N, fderiv ℝ (g (τ N j)) (x (τ N j)) (x (τ N (j + 1)) - x (τ N j)) =
      ∑ i, fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) *
          ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))) +
        ∑ l, (∑ i, fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) *
          v i l (τ N j)) * (b (τ N (j + 1)) l - b (τ N j) l) := by
    intro N j hj
    rw [fderiv_apply_eq_sum_partial (fderiv ℝ (g (τ N j)) (x (τ N j))), hΔUV N j hj]
    simp only [PiLp.add_apply, hU, hV]
    exact sum_add_sum_mul_eq_inc _ _ _ _
  have hquad : ∀ N j, fderiv ℝ (fderiv ℝ (g (τ N j))) (x (τ N j)) (V N j) (V N j) =
      ∑ l, ∑ l', (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z
          (EuclideanSpace.single i 1)) (x (τ N j)) (EuclideanSpace.single i' 1) *
            (v i l (τ N j) * v i' l' (τ N j))) *
        ((b (τ N (j + 1)) l - b (τ N j) l) * (b (τ N (j + 1)) l' - b (τ N j) l')) := by
    intro N j
    rw [fderiv_fderiv_apply_eq_sum_partial
      (contDiff_slice_space_multidim hg (NNReal.coe_nonneg (τ N j))) (x (τ N j)) (V N j)]
    simp only [hV]
    exact sum_sum_mul_mul_eq_inc _ _ _
  have hdec : ∀ N, ∑ j ∈ Finset.range (K N),
      (derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j) +
        fderiv ℝ (g (τ N j)) (x (τ N j)) (x (τ N (j + 1)) - x (τ N j)) +
        fderiv ℝ (fderiv ℝ (g (τ N j))) (x (τ N j)) (V N j) (V N j) / 2) =
      ∑ j ∈ Finset.range (K N),
        derivWithin (fun r ↦ g r (x (τ N j))) (Set.Ici 0) (τ N j) * ((τ N (j + 1) : ℝ) - τ N j) +
      ∑ j ∈ Finset.range (K N), ∑ i,
        fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) *
          ∫ s, u i s ∂(timeVolume (τ N j) (τ N (j + 1))) +
      ∑ j ∈ Finset.range (K N), ∑ l,
        (∑ i, fderiv ℝ (g (τ N j)) (x (τ N j)) (EuclideanSpace.single i 1) * v i l (τ N j)) *
          (b (τ N (j + 1)) l - b (τ N j) l) +
      (∑ j ∈ Finset.range (K N), ∑ l, ∑ l',
          (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
              (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l' (τ N j))) *
            ((b (τ N (j + 1)) l - b (τ N j) l) * (b (τ N (j + 1)) l' - b (τ N j) l')) -
        ∑ j ∈ Finset.range (K N), ∑ l,
          (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
              (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l (τ N j))) *
            ((τ N (j + 1) : ℝ) - τ N j)) / 2 +
      (∑ j ∈ Finset.range (K N), ∑ l,
          (∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
              (x (τ N j)) (EuclideanSpace.single i' 1) * (v i l (τ N j) * v i' l (τ N j))) *
            ((τ N (j + 1) : ℝ) - τ N j)) / 2 := by
    intro N
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hlin N j (Finset.mem_range.1 hj), hquad N j]
    ring
  -- Pass to the limit.
  have hlim := hE.add ((((hA.add hP).add hI).add (h₁.div_const 2)).add (hS.div_const 2))
  have heq := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr (f₂ := fun _ ↦ g t (x t) - g 0 (x 0)) fun N ↦ by
      rw [hdec N]
      ring)
  have hs1 : Integrable
      (fun s : ℝ≥0 ↦ ∑ i, fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) * u i s)
      (timeVolume 0 t) := integrable_finsetSum _ fun i _ ↦ hi1 i
  have hs2 : ∀ i, Integrable (fun s : ℝ≥0 ↦ ∑ j,
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (x s)
        (EuclideanSpace.single j 1) * ∑ l, v i l s * v j l s) (timeVolume 0 t) :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hi2 i j
  have h12 : Integrable (fun s : ℝ≥0 ↦ derivWithin (fun r ↦ g r (x s)) (Set.Ici 0) s +
      ∑ i, fderiv ℝ (g s) (x s) (EuclideanSpace.single i 1) * u i s) (timeVolume 0 t) :=
    hiT.add hs1
  have h3 : Integrable (fun s : ℝ≥0 ↦ (∑ i, ∑ j,
      fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (x s)
        (EuclideanSpace.single j 1) * ∑ l, v i l s * v j l s) / 2) (timeVolume 0 t) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hs2 i).div_const 2
  rw [integral_add h12 h3, integral_add hiT hs1, integral_div,
    integral_finsetSum _ fun i _ ↦ hi1 i, integral_finsetSum _ fun i _ ↦ hs2 i,
    Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hi2 i j]
  linarith

/-- **The general Itô formula along exact increments** (Øksendal, proof of Theorem 4.2.1): let the
increments of `X` in `ℝⁿ` along partitions `τ N` of `[0, t]` whose mesh tends to `0` be, almost
surely, `ΔXᵢ(j) = ∫_{τ_j}^{τ_{j+1}} uᵢ ds + ∑_l v_il(τ_j) ΔB_l(j)`, with `B` in `ℝᵐ`, the paths of
`X` and `B` almost surely continuous, the paths of the `uᵢ` almost surely integrable on `[0, t]`,
and the `v_il` adapted, bounded and constant on each interval of the partitions. Let `g` be `C²`
on `[0, ∞) × ℝⁿ` and vanish for `‖x‖ ≥ R`. Assume that, for bounded matrix coefficients
`c_ll'(j)` measurable for `ℱ (τ_j)`,
`∑_j ∑_{l, l'} c_ll'(j) ΔB_l(j) ΔB_l'(j) - ∑_j ∑_l c_ll(j) Δτ_j` tends to `0` in probability
(`hQV`), and that `∑_j ∑_l (∑ᵢ ∂ᵢg(τ_j, X_{τ_j}) v_il(τ_j)) ΔB_l(j)`
tends in probability to `∑_l ∫_0^t ∑ᵢ ∂ᵢg(s, X_s) v_il(s) dB_l(s)` (`hI`). Then, almost surely,
`g(t, X_t) = g(0, X_0) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl) ds
  + ∑_l ∫_0^t ∑ᵢ ∂ᵢg v_il dB_l`. -/
theorem ae_eq_ito_formula_multidim_of_increments_of_limits
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j)
      atTop (𝓝 0))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
    {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω) (hum : ∀ i, Measurable (Function.uncurry (u i)))
    (hu : ∀ᵐ ω ∂P, ∀ i, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞)
    (hvm : ∀ i l, Measurable (Function.uncurry (v i l))) (hva : ∀ i l, Adapted ℱ (v i l))
    {M : ℝ} (hvM : ∀ i l s ω, |v i l s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), ∀ i l,
      v i l s = v i l (τ N j))
    (hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, ∀ i, X (τ N (j + 1)) ω i - X (τ N j) ω i =
      ∫ s, u i s ω ∂(timeVolume (τ N j) (τ N (j + 1))) +
        ∑ l, v i l (τ N j) ω * (B (τ N (j + 1)) ω l - B (τ N j) ω l))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0)
    (hQV : ∀ c : ℕ → ℕ → Fin m → Fin m → Ω → ℝ,
      (∀ N j l l', Measurable[ℱ (τ N j)] (c N j l l')) → ∀ C : ℝ,
      (∀ N j l l' ω, |c N j l l' ω| ≤ C) →
      TendstoInMeasure P (fun N ω ↦
        ∑ j ∈ Finset.range (K N), ∑ l, ∑ l', c N j l l' ω *
            ((B (τ N (j + 1)) ω l - B (τ N j) ω l) * (B (τ N (j + 1)) ω l' - B (τ N j) ω l')) -
          ∑ j ∈ Finset.range (K N), ∑ l, c N j l l ω * ((τ N (j + 1) : ℝ) - τ N j)) atTop 0)
    (hI : TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N), ∑ l,
        (∑ i, fderiv ℝ (g (τ N j)) (X (τ N j) ω) (EuclideanSpace.single i 1) *
            v i l (τ N j) ω) * (B (τ N (j + 1)) ω l - B (τ N j) ω l))
      atTop (fun ω ↦ ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω)) :
    (fun ω ↦ g t (X t ω)) =ᵐ[P] fun ω ↦ g 0 (X 0 ω) +
      ∫ s, (derivWithin (fun r ↦ g r (X s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * u i s ω +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1)) (X s ω)
            (EuclideanSpace.single j 1) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (X s ω) (EuclideanSpace.single i 1) * v i l s ω) ω := by
  -- Bounds on the partial derivatives of `g` over `[0, t] × ℝⁿ`.
  obtain ⟨D, hD⟩ := exists_bound_partials_of_support_multidim hg hgR t
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 le_rfl t.2).1
  -- The rule `dB_l dB_l' = δ_ll' dt` with the weights `∑ᵢ ∑ᵢ' ∂ᵢᵢ'g v_il v_i'l'`, cut off after
  -- the end of the partition, and with the weights `∑ᵢ v_il v_il'`.
  have hQ₁ := hQV (fun N j l l' ω ↦ if j < K N then
      ∑ i, ∑ i', fderiv ℝ (fun z ↦ fderiv ℝ (g (τ N j)) z (EuclideanSpace.single i 1))
          (X (τ N j) ω) (EuclideanSpace.single i' 1) * (v i l (τ N j) ω * v i' l' (τ N j) ω)
      else 0)
    (fun N j l l' ↦ by
      by_cases hj : j < K N
      · simp only [hj, ↓reduceIte]
        exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun i' _ ↦
          (adapted_comp_of_continuousOn_multidim (continuousOn_partial2_inc hg i i') hXa
            (τ N j)).mul ((hva i l (τ N j)).mul (hva i' l' (τ N j)))
      · simp only [hj, ↓reduceIte]
        exact measurable_const)
    (∑ _i : Fin n, ∑ _i' : Fin n, D * (|M| * |M|)) (fun N j l l' ω ↦ by
      by_cases hj : j < K N
      · simp only [hj, ↓reduceIte]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul ((hD _ _ (NNReal.coe_nonneg _)
            (NNReal.coe_le_coe.2 ((hτ N hj.le).trans_eq (hτK N)))).2.2 i i')
          (mul_le_mul ((hvM i l _ ω).trans (le_abs_self M))
            ((hvM i' l' _ ω).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg M))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD0
      · simp only [hj, ↓reduceIte, abs_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg hD0 (mul_nonneg (abs_nonneg M) (abs_nonneg M)))
  have hQ₂ := hQV (fun N j l l' ω ↦ ∑ i, v i l (τ N j) ω * v i l' (τ N j) ω)
    (fun N j l l' ↦ Finset.measurable_sum _ fun i _ ↦
      (hva i l (τ N j)).mul (hva i l' (τ N j)))
    (∑ _i : Fin n, |M| * |M|) (fun N j l l' ω ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul ((hvM i l _ ω).trans (le_abs_self M))
        ((hvM i l' _ ω).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg M))
  -- One subsequence along which the three limits hold almost surely, then path by path.
  obtain ⟨ns, hns, hae⟩ := exists_strictMono_ae_tendsto₃_inc hQ₁ hQ₂ hI
  filter_upwards [hBc, hXc, hu, hΔ, hae] with ω hBω hXω huω hΔω hω
  obtain ⟨h₁ω, h₂ω, h₃ω⟩ := hω
  exact eq_ito_formula_path_multidim (t := t) (K := fun k ↦ K (ns k)) (τ := fun k ↦ τ (ns k))
    (x := fun s ↦ X s ω) (b := fun s ↦ B s ω) (u := fun i s ↦ u i s ω)
    (v := fun i l s ↦ v i l s ω)
    (fun k ↦ hτ (ns k)) (fun k ↦ hτ0 (ns k)) (fun k ↦ hτK (ns k))
    (hmesh.comp hns.tendsto_atTop) hg hXω hBω
    (fun i ↦ ⟨(hum i).of_uncurry_right.aestronglyMeasurable, huω i⟩)
    (fun i l ↦ (hvm i l).of_uncurry_right) (fun i l s ↦ hvM i l s ω)
    (fun k j hj s hs i l ↦ congrFun (hvτ (ns k) j hj s hs i l) ω) (fun k ↦ hΔω (ns k))
    (h₁ω.congr fun k ↦ by
      congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_ <;>
        simp only [Finset.mem_range.1 hj, ↓reduceIte])
    h₂ω h₃ω

end AnalysisBase.Stochastic
