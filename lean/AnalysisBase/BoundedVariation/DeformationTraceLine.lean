/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceDir
import AnalysisBase.Lp.MollifierSequence

/-!
# Green's formula for test functions that are differentiable along `α`

Temam and Strang, *Functions of bounded deformation* (1980), formula (1.12), is proved in
`TraceDataDir.green` for test functions `φ` smooth with compact support. The test functions
needed to compare the traces along different slicings are not smooth: they are the primitives
along `α` of continuous functions, so they are continuous with compact support and have a
continuous derivative along `α`, and nothing more. This module extends the formula to them by
mollification.

* `mollify n φ`: the convolution `∫ ρₙ(t) φ(p - t) dt` with the standard mollifier.
* `hasDerivAt_mollify`: the mollification of `φ` has, along `α`, the mollified derivative.
* `TraceDataDir.green_lineDeriv`: if `φ` is continuous with compact support and has the
  continuous derivative `D` along `α`, then
  `∫ f D + ∫ φ dμ = - α₀ ∫ g(y') φ(sheetPoint y') dy'`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

section Mollify

variable {d : ℕ}

instance volume_prod_isAddLeftInvariant' :
    (volume : Measure (ℝ × E d)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

instance volume_prod_isAddHaarMeasure' : (volume : Measure (ℝ × E d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The standard mollifier of radius `1 / (n + 1)` on `ℝ × E d`. -/
abbrev mol (d n : ℕ) : ℝ × E d → ℝ := AnalysisBase.Lp.mollifier (ℝ × E d) volume n

/-- Mollification: `∫ ρₙ(t) φ(p - t) dt`. -/
def mollify (n : ℕ) (φ : ℝ × E d → ℝ) (p : ℝ × E d) : ℝ := ∫ t, mol d n t * φ (p - t)

theorem mol_props (d : ℕ) :
    (∀ n, ContDiff ℝ ∞ (mol d n)) ∧
      (∀ n, tsupport (mol d n) ⊆ closedBall (0 : ℝ × E d) (1 / ((n : ℝ) + 1))) ∧
      (∀ n, ∫ x, mol d n x = 1) ∧ ∀ n x, 0 ≤ mol d n x :=
  AnalysisBase.Lp.mollifier_props (ℝ × E d) volume

theorem hasCompactSupport_mol (n : ℕ) : HasCompactSupport (mol d n) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    ((mol_props d).2.1 n)

theorem integrable_mol (n : ℕ) : Integrable (mol d n) :=
  ((mol_props d).1 n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mol n)

theorem mollify_eq_convolution (n : ℕ) (φ : ℝ × E d → ℝ) :
    mollify n φ = (mol d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := by
  funext p
  simp [mollify, convolution_def]

theorem contDiff_mollify (n : ℕ) {φ : ℝ × E d → ℝ} (hφ : Continuous φ) :
    ContDiff ℝ ∞ (mollify n φ) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_mol n).contDiff_convolution_left _ ((mol_props d).1 n)
    hφ.locallyIntegrable

theorem hasCompactSupport_mollify (n : ℕ) {φ : ℝ × E d → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (mollify n φ) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_mol n).convolution _ hφ

theorem abs_mollify_le (n : ℕ) {φ : ℝ × E d → ℝ} {B : ℝ} (hB : ∀ p, |φ p| ≤ B)
    (p : ℝ × E d) : |mollify n φ p| ≤ B := by
  obtain ⟨-, -, hint, hnn⟩ := mol_props d
  have h1 : Integrable (fun t => mol d n t * B) := (integrable_mol n).mul_const B
  have := norm_integral_le_of_norm_le h1 (f := fun t => mol d n t * φ (p - t))
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n t)]
      exact mul_le_mul_of_nonneg_left (hB _) (hnn n t))
  rw [integral_mul_const, hint, one_mul] at this
  simpa [mollify] using this

theorem tendsto_mollify {φ : ℝ × E d → ℝ} (hφ : Continuous φ) (p : ℝ × E d) :
    Tendsto (fun n => mollify n φ p) atTop (𝓝 (φ p)) := by
  obtain ⟨-, hsupp, hint, hnn⟩ := mol_props d
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηφ⟩ := Metric.continuousAt_iff.1 hφ.continuousAt (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N, fun n hn => ?_⟩
  have hρ := integrable_mol (d := d) n
  have hsub : ∀ t, mol d n t ≠ 0 → ‖t‖ < η := by
    intro t ht
    have h1 : t ∈ closedBall (0 : ℝ × E d) (1 / ((n : ℝ) + 1)) :=
      hsupp n (subset_tsupport _ ht)
    rw [mem_closedBall_zero_iff] at h1
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact lt_of_le_of_lt (h1.trans h2) hN
  have hkey : (∫ t, mol d n t * φ (p - t)) - φ p =
      ∫ t, mol d n t * (φ (p - t) - φ p) := by
    have : ∫ t, mol d n t * φ p = φ p := by rw [integral_mul_const, hint, one_mul]
    have hI : Integrable (fun t => mol d n t * φ (p - t)) :=
      (((mol_props d).1 n).continuous.mul (hφ.comp (continuous_const.sub continuous_id))
        ).integrable_of_hasCompactSupport (hasCompactSupport_mol n).mul_right
    simp only [mul_sub]
    rw [integral_sub hI (hρ.mul_const _), this]
  have hb := norm_integral_le_of_norm_le (hρ.mul_const (ε / 2))
    (f := fun t => mol d n t * (φ (p - t) - φ p))
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n t)]
      by_cases ht : mol d n t = 0
      · simp [ht]
      · refine mul_le_mul_of_nonneg_left ?_ (hnn n t)
        have := hηφ (x := p - t) (by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hsub t ht)
        rw [Real.dist_eq] at this
        exact this.le)
  rw [integral_mul_const, hint, one_mul] at hb
  rw [Real.dist_eq]
  unfold mollify
  rw [hkey]
  exact lt_of_le_of_lt (by simpa using hb) (by linarith)

theorem hasDerivAt_line {α : ℝ × E d} {φ D : ℝ × E d → ℝ}
    (hφD : ∀ p, HasDerivAt (fun r : ℝ => φ (p + r • α)) (D p) 0) (p : ℝ × E d) (r : ℝ) :
    HasDerivAt (fun u : ℝ => φ (p + u • α)) (D (p + r • α)) r := by
  have h : HasDerivAt (fun v : ℝ => φ ((p + r • α) + v • α)) (D (p + r • α)) (r - r) := by
    rw [sub_self]; exact hφD _
  have h2 := h.comp_sub_const r r
  convert h2 using 1
  funext u
  simp only [sub_smul, add_assoc]
  congr 2
  abel

theorem integrable_mol_mul (n : ℕ) {φ : ℝ × E d → ℝ} (hφ : Continuous φ) (q : ℝ × E d) :
    Integrable (fun t => mol d n t * φ (q - t)) :=
  (((mol_props d).1 n).continuous.mul (hφ.comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport (hasCompactSupport_mol n).mul_right

/-- The mollification of `φ` has, along `α`, the mollified derivative. -/
theorem hasDerivAt_mollify {α : ℝ × E d} {φ D : ℝ × E d → ℝ} (hφ : Continuous φ)
    (hD : Continuous D) (hDc : HasCompactSupport D)
    (hφD : ∀ p, HasDerivAt (fun r : ℝ => φ (p + r • α)) (D p) 0) (n : ℕ) (p : ℝ × E d) :
    HasDerivAt (fun r : ℝ => mollify n φ (p + r • α)) (mollify n D p) 0 := by
  obtain ⟨B, hB⟩ := hD.norm.bounded_above_of_compact_support hDc.norm
  have hBD : ∀ q, |D q| ≤ B := fun q => by simpa using hB q
  obtain ⟨-, -, hint, hnn⟩ := mol_props d
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun r t => mol d n t * φ (p + r • α - t))
    (F' := fun r t => mol d n t * D (p + r • α - t)) (bound := fun t => mol d n t * B)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun r => (integrable_mol_mul n hφ (p + r • α)).aestronglyMeasurable)
    (integrable_mol_mul n hφ (p + (0 : ℝ) • α))
    (integrable_mol_mul n hD (p + (0 : ℝ) • α)).aestronglyMeasurable
    (Eventually.of_forall fun t r _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n t)]
      exact mul_le_mul_of_nonneg_left (hBD _) (hnn n t))
    ((integrable_mol n).mul_const B)
    (Eventually.of_forall fun t r _ => by
      have e : ∀ x : ℝ, p + x • α - t = p - t + x • α := fun x => by abel
      have h1 := (hasDerivAt_line hφD (p - t) r).const_mul (mol d n t)
      simp only [e]
      exact h1)
  simpa [mollify] using key.2

theorem fderiv_mollify_apply {α : ℝ × E d} {φ D : ℝ × E d → ℝ} (hφ : Continuous φ)
    (hD : Continuous D) (hDc : HasCompactSupport D)
    (hφD : ∀ p, HasDerivAt (fun r : ℝ => φ (p + r • α)) (D p) 0) (n : ℕ) (p : ℝ × E d) :
    fderiv ℝ (mollify n φ) p α = mollify n D p := by
  have hsm := contDiff_mollify n hφ
  have hl : HasDerivAt (fun r : ℝ => p + r • α) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const α).const_add p
  have hf : HasFDerivAt (mollify n φ) (fderiv ℝ (mollify n φ) p) (p + (0 : ℝ) • α) := by
    rw [zero_smul, add_zero]; exact ((hsm.differentiable (by simp)) p).hasFDerivAt
  have h1 := hf.comp_hasDerivAt (0 : ℝ) hl
  exact h1.unique (hasDerivAt_mollify hφ hD hDc hφD n p)

end Mollify

section Green

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

theorem TraceDataDir.continuous_graph (h : TraceDataDir C α a f μ) : Continuous h.graph := by
  obtain ⟨C', hC'⟩ := tiltGraph_lipschitz h.lipschitz (dirSlope α) h.transversal
  exact hC'.continuous

theorem TraceDataDir.continuous_sheetPoint (h : TraceDataDir C α a f μ) :
    Continuous h.sheetPoint :=
  (continuous_untilt _).comp (h.continuous_graph.prodMk continuous_id)

/-- **Green's formula (1.12) along `α` for a test function with a continuous derivative along
`α`.** If `φ` is continuous with compact support and has the continuous derivative `D` along `α`,
then `∫ f D + ∫ φ dμ = - α₀ ∫ g(y') φ(sheetPoint y') dy'`. -/
theorem TraceDataDir.green_lineDeriv (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {φ D : ℝ × E d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hD : Continuous D) (hDc : HasCompactSupport D)
    (hφD : ∀ p, HasDerivAt (fun r : ℝ => φ (p + r • α)) (D p) 0) :
    (∫ p, f p * D p) + jordanIntegral μ φ = -(α.1 * ∫ y, g y * φ (h.sheetPoint y)) := by
  have hn : ∀ n, (∫ p, f p * mollify n D p) + jordanIntegral μ (mollify n φ) =
      -(α.1 * ∫ y, g y * mollify n φ (h.sheetPoint y)) := fun n => by
    have := h.green hg (contDiff_mollify n hφ) (hasCompactSupport_mollify n hφc)
    simpa only [fderiv_mollify_apply hφ hD hDc hφD n] using this
  obtain ⟨Bφ, hBφ⟩ := hφ.norm.bounded_above_of_compact_support hφc.norm
  obtain ⟨BD, hBD⟩ := hD.norm.bounded_above_of_compact_support hDc.norm
  have hBφ' : ∀ q, |φ q| ≤ Bφ := fun q => by simpa using hBφ q
  have hBD' : ∀ q, |D q| ≤ BD := fun q => by simpa using hBD q
  have hgi : Integrable g := hg.1
  have t1 : Tendsto (fun n => ∫ p, f p * mollify n D p) atTop (𝓝 (∫ p, f p * D p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |f p| * BD) (fun n => ?_)
      (h.integrable.abs.mul_const BD) (fun n => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · exact h.integrable.aestronglyMeasurable.mul
        (contDiff_mollify n hD).continuous.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mollify_le n hBD' p) (abs_nonneg _)
    · exact (tendsto_mollify hD p).const_mul _
  have t2 : Tendsto (fun n => jordanIntegral μ (mollify n φ)) atTop
      (𝓝 (jordanIntegral μ φ)) :=
    tendsto_jordanIntegral μ (fun n => (contDiff_mollify n hφ).continuous.measurable)
      (fun n p => abs_mollify_le n hBφ' p) (fun p => tendsto_mollify hφ p)
  have t3 : Tendsto (fun n => ∫ y, g y * mollify n φ (h.sheetPoint y)) atTop
      (𝓝 (∫ y, g y * φ (h.sheetPoint y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |g y| * Bφ) (fun n => ?_)
      (hgi.abs.mul_const Bφ) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · exact hgi.aestronglyMeasurable.mul
        ((contDiff_mollify n hφ).continuous.comp h.continuous_sheetPoint).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mollify_le n hBφ' _) (abs_nonneg _)
    · exact (tendsto_mollify hφ _).const_mul _
  refine tendsto_nhds_unique (t1.add t2) ?_
  simp_rw [hn]
  exact (t3.const_mul α.1).neg

end Green

end

end AnalysisBase.BoundedVariation
