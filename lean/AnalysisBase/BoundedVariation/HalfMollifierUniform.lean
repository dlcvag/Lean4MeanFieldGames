/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierTerminal

/-!
# Uniform convergence of the torus mollification of a continuous periodic function

In `main.tex` 2307-2312 (`Dupsilon_n.formula`, `upsilon_n.defined`) the terms
`u_T - ζ̄_ξ * u_T` and `Du_T - ζ̄_ξ * Du_T` "converge to zero uniformly because `u_T ∈ C¹`".

* `uniformContinuous_of_periodic`: a continuous function on `ℝᵈ` which is invariant under the
  integer lattice is uniformly continuous;
* `abs_torusMollify_sub_le`: for `a : 𝕋ᵈ → ℝ` whose lift `a ∘ [·]` is a uniformly continuous `g`,
  `|ζ̄_ξ * a - g| ≤ ε` on all of `ℝᵈ` for `ξ` small.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- A continuous lattice-periodic function on `ℝᵈ` is uniformly continuous. -/
theorem uniformContinuous_of_periodic {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hper : ∀ (n : Fin d → ℤ) x, g (x + shift n) = g x) : UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  set B : Set (Fin d → ℝ) := Set.pi univ (fun _ => Icc (-1 : ℝ) 2) with hB
  have hBc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact ((WithLp.toLp 2) '' B) :=
    hBc.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  have huc := hK.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun u v huv => ?_⟩
  set n : Fin d → ℤ := fun i => ⌈u i⌉ - 1 with hn
  set u' := u - shift n with hu'
  set v' := v - shift n with hv'
  have hcoord : ∀ i, u' i ∈ Ioc (0 : ℝ) 1 := by
    intro i
    have h1 := Int.le_ceil (u i)
    have h2 := Int.ceil_lt_add_one (u i)
    simp only [hu', hn, shift, PiLp.sub_apply, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  have hdist : dist u' v' = dist u v := by simp [hu', hv']
  have hvu : ∀ i, |v i - u i| ≤ dist u v := by
    intro i
    have := PiLp.norm_apply_le (v - u) i
    rw [dist_comm, dist_eq_norm]
    simpa using this
  have hu'K : u' ∈ (WithLp.toLp 2) '' B := by
    refine ⟨WithLp.ofLp u', fun i _ => ?_, rfl⟩
    exact ⟨by linarith [(hcoord i).1], by linarith [(hcoord i).2]⟩
  have hv'K : v' ∈ (WithLp.toLp 2) '' B := by
    refine ⟨WithLp.ofLp v', fun i _ => ?_, rfl⟩
    have h1 : dist u v < 1 := lt_of_lt_of_le huv (min_le_right _ _)
    have h2 := abs_le.1 ((hvu i).trans h1.le)
    have h3 : v' i = u' i + (v i - u i) := by simp [hu', hv']
    rw [h3]
    constructor <;> linarith [(hcoord i).1, (hcoord i).2, h2.1, h2.2]
  have hgu : g u = g u' := by
    have := hper n u'
    rw [hu', sub_add_cancel] at this
    exact this
  have hgv : g v = g v' := by
    have := hper n v'
    rw [hv', sub_add_cancel] at this
    exact this
  rw [hgu, hgv]
  exact h u' hu'K v' hv'K (by rw [hdist]; exact lt_of_lt_of_le huv (min_le_left _ _))

/-- The spatial kernel `ξ⁻ᵈ ζ̄(y/ξ)` has integral `1`. -/
theorem integral_spatialKernel {ζx : EuclideanSpace ℝ (Fin d) → ℝ} (hζ1 : ∫ y, ζx y = 1) {ξ : ℝ}
    (hξ : 0 < ξ) : ∫ y : EuclideanSpace ℝ (Fin d), (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y) = 1 := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul, hζ1, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, mul_one]
  rw [abs_of_pos (pow_pos hξ _), inv_mul_cancel₀ (pow_pos hξ _).ne']

/-- **Uniform convergence of the torus mollification.** If the lift of `a` is a uniformly
continuous `g`, then for every `ε > 0` there is `δ > 0` with `|ζ̄_ξ * a - g| ≤ ε` on `ℝᵈ`
for all `0 < ξ < δ`. -/
theorem abs_torusMollify_sub_le {a : UnitAddTorus (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : UniformContinuous g)
    (hag : ∀ z, a (torusQuotient d z) = g z) {ζx : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζc : Continuous ζx) (hζs : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hζ0 : ∀ y, 0 ≤ ζx y) (hζ1 : ∫ y, ζx y = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℝ, 0 < ξ → ξ < δ → ∀ x, |torusMollify ζx ξ a x - g x| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hg ε hε
  refine ⟨δ, hδ, fun ξ hξ hξδ x => ?_⟩
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y) with hk
  have hkc : Continuous k := continuous_const.mul (hζc.comp (continuous_const_smul ξ⁻¹))
  have hk0 : ∀ y, 0 ≤ k y := fun y => mul_nonneg (inv_nonneg.2 (pow_nonneg hξ.le _)) (hζ0 _)
  have hk1 : ∫ y, k y = 1 := integral_spatialKernel hζ1 hξ
  have hksupp : ∀ y, k y ≠ 0 → ‖y‖ ≤ ξ := by
    intro y hy
    have h2 : ζx (ξ⁻¹ • y) ≠ 0 := right_ne_zero_of_mul hy
    have hn := mem_closedBall_zero_iff.1 (hζs h2)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hξ.le] at hn
    rwa [inv_mul_le_iff₀ hξ, mul_one] at hn
  have hkcs : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ξ) fun y hy =>
        mem_closedBall_zero_iff.2 (hksupp y hy)
  have hgc : Continuous g := hg.continuous
  have hint1 : Integrable (fun y => g (x + y) * k y) :=
    (hgc.comp (continuous_const.add continuous_id)).mul hkc |>.integrable_of_hasCompactSupport
      (hkcs.mul_left)
  have hint2 : Integrable (fun y => g x * k y) :=
    (hkc.integrable_of_hasCompactSupport hkcs).const_mul _
  have e1 : torusMollify ζx ξ a x = ∫ y, g (x + y) * k y := by
    unfold torusMollify
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hag, hk]
  have e2 : g x = ∫ y, g x * k y := by rw [integral_const_mul, hk1, mul_one]
  have e3 : (∫ y, g (x + y) * k y) - g x = ∫ y, (g (x + y) * k y - g x * k y) := by
    rw [integral_sub hint1 hint2, ← e2]
  rw [e1, e3]
  have hkint : Integrable k := hkc.integrable_of_hasCompactSupport hkcs
  have hkε : ∫ y, ε * k y = ε := by rw [integral_const_mul, hk1, mul_one]
  refine (norm_integral_le_of_norm_le (f := fun y => g (x + y) * k y - g x * k y)
    (hkint.const_mul ε)
    (Eventually.of_forall fun y => ?_)).trans hkε.le
  by_cases hy : k y = 0
  · simp [hy]
  · have hdist : dist (x + y) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (hksupp y hy) hξδ
    have := h hdist
    rw [Real.dist_eq] at this
    simp only [Real.norm_eq_abs]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hk0 y)]
    exact mul_le_mul_of_nonneg_right this.le (hk0 y)

end

end AnalysisBase.BoundedVariation
