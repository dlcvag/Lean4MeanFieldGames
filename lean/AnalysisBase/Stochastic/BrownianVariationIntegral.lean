/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianVariationMesh
import AnalysisBase.Stochastic.ItoFormulaIncrements

/-!
# `∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` in `L²(P)` (Øksendal, (4.1.13))

Øksendal, *Stochastic Differential Equations*, in the proof of Theorem 4.1.2 (printed pp. 47–48),
shows that `∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` in `L²(P)` as the mesh of the partitions tends to `0`,
for `a(s) = ∂ₓₓg(s, X_s) v_s²` and `a_j = a(t_j)`: "the striking formula `(dB_t)² = dt`" (4.1.13).

## Main results

* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_integral_of_mesh`: for `h` jointly
  measurable, adapted and bounded with almost every path continuous on `[0, t]`, and `w` jointly
  measurable, adapted, bounded and constant on each cell of the partitions,
  `∑_j h(τ_j) w(τ_j) (ΔB_j)² → ∫_0^t h w ds` in `L²(P)`.
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`: (4.1.13) with
  the book's `a(s) = ∂ₓₓg(s, X_s) v_s²`.

## Method

Split `∑_j a_j (ΔB_j)² - ∫_0^t a = (∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j) + (∑_j a_j Δτ_j - ∫_0^t a)`.
The first part tends to `0` in `L²(P)` by `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`.
Since `w` is constant on each cell, `∑_j a_j Δτ_j = ∑_j h(τ_j) ∫_{τ_j}^{τ_{j+1}} w`, which tends to
`∫_0^t h w` along every path where `h` is continuous (`tendsto_sum_mul_integral_timeVolume`). The
second part is bounded uniformly in `ω` and `N`, so it tends to `0` in `L²(P)` by dominated
convergence.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- If `f` equals `f a` on `[a, b)`, then `∫_a^b f = f(a) (b - a)`. -/
private lemma integral_timeVolume_of_eq_left {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Ico a b, f s = f a) :
    ∫ s, f s ∂(timeVolume a b) = f a * ((b : ℝ) - a) := by
  have h0 : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  have hb : timeVolume a b {b} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
  have hmem : ∀ᵐ s ∂(timeVolume a b), s ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc
  have hae : (fun s ↦ f s) =ᵐ[timeVolume a b] fun _ ↦ f a := by
    filter_upwards [hmem, measure_eq_zero_iff_ae_notMem.1 hb] with s hs hsb
    exact hf s ⟨hs.1, lt_of_le_of_ne hs.2 (by simpa using hsb)⟩
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def, timeVolume,
    Measure.restrict_apply_univ, measurableEmbedding_coe_nnreal'.comap_apply,
    NNReal.image_coe_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hab)), mul_comm]

/-- The cells of a partition of `[0, t]` add up to `t`. -/
private lemma sum_coe_sub_of_partition {σ : ℕ → ℝ≥0} {n : ℕ} {t : ℝ≥0} (h0 : σ 0 = 0)
    (hn : σ n = t) : ∑ j ∈ Finset.range n, ((σ (j + 1) : ℝ) - σ j) = t :=
  (Finset.sum_range_sub (fun j ↦ (σ j : ℝ)) n).trans (by simp [hn, h0])

/-- On a probability space, random variables bounded by a common constant that tend to `0` almost
surely tend to `0` in `L²(P)`. -/
private lemma tendsto_eLpNorm_of_ae_tendsto_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} (hFm : ∀ N, Measurable (F N))
    {c : ℝ} (hFb : ∀ N ω, |F N ω| ≤ c) (hF : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (F N) 2 P) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ MemLp.of_bound
    (hFm N).aestronglyMeasurable c (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hFb N ω)) ?_
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω ^ 2) atTop (𝓝 0) := by
    filter_upwards [hF] with ω hω
    simpa using hω.pow 2
  have hdct := tendsto_integral_of_dominated_convergence (μ := P) (F := fun N ω ↦ F N ω ^ 2)
    (f := fun _ ↦ 0) (fun _ ↦ c ^ 2) (fun N ↦ ((hFm N).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb N ω) 2) hlim
  simpa using hdct

/-- **`∑_j h(τ_j) w(τ_j) (ΔB_j)² → ∫_0^t h w ds` in `L²(P)`** (Øksendal, (4.1.13), in the proof of
Theorem 4.1.2): for a real Brownian motion `B` for `ℱ`, partitions
`0 = τ_{N,0} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` whose mesh tends to `0`, `h` jointly measurable,
adapted and bounded with almost every path continuous on `[0, t]`, and `w` jointly measurable,
adapted, bounded and constant on each cell `[τ_{N,j}, τ_{N,j+1})`,
`∑_j h(τ_{N,j}) w(τ_{N,j}) (ΔB_j)² → ∫_0^t h(s) w(s) ds`. -/
theorem tendsto_eLpNorm_sum_mul_sq_inc_sub_integral_of_mesh {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {h w : ℝ≥0 → Ω → ℝ} (hhm : Measurable (Function.uncurry h)) (hha : Adapted ℱ h)
    {Mh : ℝ} (hhM : ∀ s ω, |h s ω| ≤ Mh)
    (hhc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ h s ω) (Set.Icc 0 t))
    (hwm : Measurable (Function.uncurry w)) (hwa : Adapted ℱ w) {Mw : ℝ}
    (hwM : ∀ s ω, |w s ω| ≤ Mw)
    (hwτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), w s = w (τ N j)) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω *
          (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∫ s, h s ω * w s ω ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hab : ∀ s ω, |h s ω * w s ω| ≤ Mh * Mw := fun s ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hhM s ω) (hwM s ω) (abs_nonneg _) ((abs_nonneg _).trans (hhM s ω))
  -- The first part, `∑_j a_j (ΔB_j)² - ∑_j a_j Δτ_j → 0` in `L²(P)`.
  have h1 := tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh hB t hτ hτ0 hτK hmesh
    (a := fun N j ω ↦ h (τ N j) ω * w (τ N j) ω) (fun N j ↦ (hha _).mul (hwa _))
    (fun N j ω ↦ hab _ _)
  -- The second part, `∑_j a_j Δτ_j - ∫_0^t h w → 0` in `L²(P)`.
  have h2 : Tendsto (fun N ↦ eLpNorm (fun ω ↦
      ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω * ((τ N (j + 1) : ℝ) - τ N j) -
        ∫ s, h s ω * w s ω ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0) := by
    have hIm : Measurable fun ω ↦ ∫ s, h s ω * w s ω ∂(timeVolume 0 t) :=
      (StronglyMeasurable.integral_prod_left (μ := timeVolume 0 t)
        (f := fun s ω ↦ h s ω * w s ω) (hhm.mul hwm).stronglyMeasurable).measurable
    refine tendsto_eLpNorm_of_ae_tendsto_of_abs_le
      (F := fun N ω ↦ ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω *
        ((τ N (j + 1) : ℝ) - τ N j) - ∫ s, h s ω * w s ω ∂(timeVolume 0 t))
      (c := Mh * Mw * t + Mh * Mw * (timeVolume 0 t).real Set.univ) (fun N ↦ ?_)
      (fun N ω ↦ ?_) ?_
    · exact (Finset.measurable_sum _ fun j _ ↦ (((hha (τ N j)).mono (ℱ.le _) le_rfl).mul
        ((hwa (τ N j)).mono (ℱ.le _) le_rfl)).mul_const _).sub hIm
    · have hS : |∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω *
          ((τ N (j + 1) : ℝ) - τ N j)| ≤ Mh * Mw * t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← sum_coe_sub_of_partition (hτ0 N) (hτK N), Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hd : 0 ≤ (τ N (j + 1) : ℝ) - τ N j :=
          sub_nonneg.2 (NNReal.coe_le_coe.2 (hτ N j.le_succ))
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (hab _ _) hd
      have hI : |∫ s, h s ω * w s ω ∂(timeVolume 0 t)| ≤
          Mh * Mw * (timeVolume 0 t).real Set.univ := by
        have := norm_integral_le_of_norm_le_const (μ := timeVolume 0 t)
          (f := fun s ↦ h s ω * w s ω) (C := Mh * Mw)
          (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact hab s ω)
        rwa [Real.norm_eq_abs] at this
      exact (abs_sub _ _).trans (add_le_add hS hI)
    · filter_upwards [hhc] with ω hω
      have hwi : Integrable (fun s ↦ w s ω) (timeVolume 0 t) :=
        Integrable.of_bound hwm.of_uncurry_right.aestronglyMeasurable Mw
          (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact hwM s ω)
      have hR := (tendsto_sum_mul_integral_timeVolume hτ hτ0 hτK hmesh hω hwi).sub_const
        (∫ s, h s ω * w s ω ∂(timeVolume 0 t))
      rw [sub_self] at hR
      refine hR.congr fun N ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_timeVolume_of_eq_left (f := fun s ↦ w s ω) (hτ N j.le_succ)
        (fun s hs ↦ congrFun (hwτ N j (Finset.mem_range.1 hj) s hs) ω), mul_assoc]
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
    (fun N ↦ zero_le) (fun N ↦ ?_)
  have heq : (fun ω ↦ ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω *
        (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 - ∫ s, h s ω * w s ω ∂(timeVolume 0 t)) =
      (fun ω ↦ ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω *
          (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω * ((τ N (j + 1) : ℝ) - τ N j)) +
      (fun ω ↦
        ∑ j ∈ Finset.range (K N), h (τ N j) ω * w (τ N j) ω * ((τ N (j + 1) : ℝ) - τ N j) -
          ∫ s, h s ω * w s ω ∂(timeVolume 0 t)) := by
    funext ω
    simp only [Pi.add_apply]
    ring
  rw [heq]
  exact eLpNorm_add_le one_le_two

/-- **`∑_j a_j (ΔB_j)² → ∫_0^t a(s) ds` in `L²(P)`** (Øksendal, (4.1.13), in the proof of
Theorem 4.1.2), with the book's `a(s) = ∂ₓₓg(s, X_s) v_s²`: for a real Brownian motion `B` for
`ℱ`, partitions `0 = τ_{N,0} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` whose mesh tends to `0`, `g` of
class `C²` on `[0, ∞) × ℝ` with `∂ₓₓg` bounded, `X` jointly measurable and adapted with almost
every path continuous, and `v` jointly measurable, adapted, bounded and constant on each cell
`[τ_{N,j}, τ_{N,j+1})`,
`∑_j ∂ₓₓg(τ_{N,j}, X_{τ_{N,j}}) v_{τ_{N,j}}² (ΔB_j)² → ∫_0^t ∂ₓₓg(s, X_s) v_s² ds`. -/
theorem tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {τ : ℕ → ℕ → ℝ≥0} {K : ℕ → ℕ}
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {C : ℝ}
    (hgC : ∀ s x, 0 ≤ s → |deriv (deriv (g s)) x| ≤ C)
    {X v : ℝ≥0 → Ω → ℝ} (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω)
    (hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) {M : ℝ}
    (hvM : ∀ s ω, |v s ω| ≤ M)
    (hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j)) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (X (τ N j) ω) * v (τ N j) ω ^ 2 *
          (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
        ∫ s, deriv (deriv (g s)) (X s ω) * v s ω ^ 2 ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0) := by
  have hG := continuousOn_partialSpace2 hg
  exact tendsto_eLpNorm_sum_mul_sq_inc_sub_integral_of_mesh hB t hτ hτ0 hτK hmesh
    (h := fun s ω ↦ deriv (deriv (g s)) (X s ω)) (w := fun s ω ↦ v s ω ^ 2)
    (measurable_uncurry_comp_of_continuousOn (G := fun s x ↦ deriv (deriv (g s)) x) hG hXm)
    (adapted_comp_of_continuousOn (G := fun s x ↦ deriv (deriv (g s)) x) hG hXa)
    (fun s ω ↦ hgC s (X s ω) (NNReal.coe_nonneg s))
    (by
      filter_upwards [hXc] with ω hω
      exact (continuous_comp_path (G := fun s x ↦ deriv (deriv (g s)) x) hG hω).continuousOn)
    (hvm.pow_const 2) (fun s ↦ (hva s).pow_const 2)
    (fun s ω ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvM s ω) 2)
    (fun N j hj s hs ↦ congrArg (fun f ω ↦ f ω ^ 2) (hvτ N j hj s hs))

end AnalysisBase.Stochastic
