/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoExponentialDensity

/-! # Smooth compactly supported cylinder functions approximate the exponentials

Øksendal, *Stochastic Differential Equations*, Lemma 4.3.1, says that the random variables
`φ(B_{t_1}, …, B_{t_k})`, for times `tᵢ ≤ T` and smooth compactly supported `φ`, are dense in
`L²(ℱ_T, P)`. This file gives the step that derives it from Lemma 4.3.2 as proved in
`AnalysisBase.Stochastic.ItoExponentialDensity`: a finite linear combination of exponentials
`exp (∑ᵢ aᵢ B_{tᵢ})` is a smooth function `ψ` of finitely many values of `B`, after merging the
tuples of times into one, and a smooth cut-off of `ψ` approximates it in `L²` by dominated
convergence. Lemma 4.3.1 itself, `AnalysisBase.Stochastic.exists_smooth_cylinder_eLpNorm_sub_lt`,
is in `AnalysisBase.Stochastic.ItoRepresentationDensity`, with the other targets of its
challenge.

## Main results

* `AnalysisBase.Stochastic.exists_contDiff_hasCompactSupport_eLpNorm_comp_sub_lt`: if `ψ` is
  smooth and `ψ ∘ X` is square integrable, for a random vector `X` in a finite-dimensional
  space such as `ℝ^K`, then `ψ ∘ X` is approximated in `L²` by `φ ∘ X` with `φ` smooth and
  compactly supported.
* `AnalysisBase.Stochastic.exists_smooth_cylinder_eLpNorm_sum_exp_sub_lt`: a finite linear
  combination of exponentials `exp (∑ᵢ aᵢ B_{tᵢ})`, with `tᵢ ≤ T`, is approximated in `L²` by
  `φ(B_{τ_1}, …, B_{τ_K})` with `φ` smooth and compactly supported and `τᵢ ≤ T`. -/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- Dominated convergence to `0` in `Lˢ`, for `1 ≤ s < ∞`. A copy of the private lemma
`AnalysisBase.Lp.tendsto_eLpNorm_zero_of_dominated` of `AnalysisBase.Lp.Nemytskii`. -/
private lemma tendsto_eLpNorm_zero_of_dominated' {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {s : ℝ} (hs : 1 ≤ s) {w : ℕ → α → ℝ} {G : α → ℝ}
    (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hG : MemLp G (ENNReal.ofReal s) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖w n x‖ ≤ ‖G x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hp_ne_zero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hp_ne_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs_pos.le
  have h_eq : ∀ n, eLpNorm (w n) (ENNReal.ofReal s) μ =
      (∫⁻ x, ‖w n x‖ₑ ^ s ∂μ) ^ (1 / s) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top (hw n), htoReal]
  simp_rw [h_eq]
  have h_lint : Tendsto (fun n => ∫⁻ x, ‖w n x‖ₑ ^ s ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : α, 0 ∂μ := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖G x‖ₑ ^ s)
      (fun n => (hw n).enorm.pow_const s) (fun n => ?_) ?_ ?_
    · filter_upwards [hbound n] with x hx
      exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) hs_pos.le
    · rw [← htoReal]
      exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp_ne_zero hp_ne_top
        hG.eLpNorm_lt_top).ne
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun n => ‖w n x‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp hx
      have h2 := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using h2
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto 0).comp h_lint
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hs_pos)] using h3

/-- **Smooth cut-off in `L²`**: if `ψ : E → ℝ` is smooth, on a finite-dimensional real normed
space `E` such as `ℝ^K`, and `ψ ∘ X` is square integrable, for a measurable random vector `X` in
`E`, then for every `δ > 0` some smooth compactly supported `φ` has `‖ψ ∘ X - φ ∘ X‖_{L²} < δ`.
One takes `φ = χ ψ` for a smooth bump `χ` equal to `1` on a large ball, and lets the ball grow,
by dominated convergence. -/
theorem exists_contDiff_hasCompactSupport_eLpNorm_comp_sub_lt {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : Ω → E} (hX : Measurable X)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψX : MemLp (fun ω ↦ ψ (X ω)) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun ω ↦ ψ (X ω) - φ (X ω)) 2 P < ENNReal.ofReal δ := by
  -- the bumps `χ N`, equal to `1` on the closed ball of radius `N + 1`
  let χ : ℕ → ContDiffBump (0 : E) := fun N ↦
    ⟨N + 1, N + 2, by positivity, by linarith⟩
  have hψc : Continuous ψ := hψ.continuous
  have hlim : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ ψ (X ω) - χ N (X ω) * ψ (X ω)) 2 P)
      atTop (𝓝 0) := by
    have hG : MemLp (fun ω ↦ ψ (X ω)) (ENNReal.ofReal 2) P := by
      rwa [ENNReal.ofReal_ofNat]
    have h := tendsto_eLpNorm_zero_of_dominated' (s := 2) one_le_two
      (w := fun N ω ↦ ψ (X ω) - χ N (X ω) * ψ (X ω)) (G := fun ω ↦ ψ (X ω))
      (fun N ↦ ?_) hG (fun N ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · simpa only [ENNReal.ofReal_ofNat] using h
    · exact ((hψc.sub ((χ N).continuous.mul hψc)).measurable.comp hX).aestronglyMeasurable
    · -- `|ψ - χ ψ| = (1 - χ) |ψ| ≤ |ψ|`
      have h0 : 0 ≤ χ N (X ω) := (χ N).nonneg
      have h1 : χ N (X ω) ≤ 1 := (χ N).le_one
      have hfac : ψ (X ω) - χ N (X ω) * ψ (X ω) = (1 - χ N (X ω)) * ψ (X ω) := by ring
      simp only [Real.norm_eq_abs]
      rw [hfac, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - χ N (X ω))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · -- the difference vanishes once `N ≥ ‖X ω‖`
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖X ω‖
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hNN : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      have hone : χ N (X ω) = 1 := by
        refine (χ N).one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff]
        change ‖X ω‖ ≤ (N : ℝ) + 1
        linarith
      simp only [hone, one_mul, sub_self]
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).exists
  exact ⟨fun x ↦ χ N x * ψ x, (χ N).contDiff.mul hψ, (χ N).hasCompactSupport.mul_right, hN⟩

/-- **Linear combinations of exponentials of Brownian cylinder sums are approximated by smooth
compactly supported cylinder functions**: for a real pre-Brownian motion `B`, times
`t j i ≤ T` and `δ > 0`, there are finitely many times `τ i ≤ T` and a smooth compactly supported
`φ` such that `∑ⱼ cⱼ exp (∑ᵢ aⱼᵢ B_{tⱼᵢ})` is within `δ` of `φ(B_{τ_1}, …, B_{τ_K})` in
`L²(P)`. -/
theorem exists_smooth_cylinder_eLpNorm_sum_exp_sub_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) {T : ℝ≥0} {n : ℕ} (c : Fin n → ℝ) (k : Fin n → ℕ)
    (a : ∀ j, Fin (k j) → ℝ) (t : ∀ j, Fin (k j) → ℝ≥0) (ht : ∀ j i, t j i ≤ T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (τ : Fin K → ℝ≥0) (φ : (Fin K → ℝ) → ℝ), 0 < K ∧ (∀ i, τ i ≤ T) ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun ω ↦ (∑ j, c j * Real.exp (∑ i, a j i * B (t j i) ω)) -
        φ (fun i ↦ B (τ i) ω)) 2 P < ENNReal.ofReal δ := by
  -- merge the tuples `t j` into one tuple `τ`, with an extra time `0` in front
  let e : (Σ j, Fin (k j)) ≃ Fin (∑ j, k j) := finSigmaFinEquiv
  let τ : Fin (∑ j, k j + 1) → ℝ≥0 := Fin.cons 0 fun m ↦ t (e.symm m).1 (e.symm m).2
  let ψ : (Fin (∑ j, k j + 1) → ℝ) → ℝ := fun x ↦
    ∑ j, c j * Real.exp (∑ i, a j i * x (e ⟨j, i⟩).succ)
  have hτ : ∀ j i, τ (e ⟨j, i⟩).succ = t j i := by
    intro j i
    simp only [τ, Fin.cons_succ]
    rw [Equiv.symm_apply_apply]
  have hψX : ∀ ω, ψ (fun m ↦ B (τ m) ω) = ∑ j, c j * Real.exp (∑ i, a j i * B (t j i) ω) := by
    intro ω
    simp only [ψ, hτ]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    simp only [ψ]
    fun_prop
  have hX : Measurable fun ω (m : Fin (∑ j, k j + 1)) ↦ B (τ m) ω :=
    measurable_pi_iff.mpr fun m ↦ (hBm (τ m)).measurable
  have hmem : MemLp (fun ω ↦ ψ (fun m ↦ B (τ m) ω)) 2 P := by
    simp only [hψX]
    exact memLp_finsetSum _ fun j _ ↦
      (memLp_exp_sum_mul_of_isPreBrownianReal hB (a j) (t j)).const_mul (c j)
  obtain ⟨φ, hφ, hφc, hφlt⟩ :=
    exists_contDiff_hasCompactSupport_eLpNorm_comp_sub_lt hX hψ hmem hδ
  refine ⟨∑ j, k j + 1, τ, φ, Nat.succ_pos _, fun m ↦ ?_, hφ, hφc, ?_⟩
  · refine Fin.cases ?_ (fun m ↦ ?_) m
    · simp [τ]
    · simp only [τ, Fin.cons_succ]
      exact ht _ _
  · simpa only [hψX] using hφlt

end AnalysisBase.Stochastic
