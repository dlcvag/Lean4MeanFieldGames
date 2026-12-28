/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLipschitzApprox

/-!
# `C¹` tests suffice: the Lipschitz extension of the continuity equation (`gap:affine-tests`)

Record: `docs/proposals/GR-DUALITY-3.md`. If `(m, w)` is integrable and satisfies the
continuity equation against every `C¹` pair vanishing at `T`, and `m₀`, `j` are integrable (for
`boxMeasure`, `lateralMeasure`), then it satisfies the equation against every Lipschitz test of the
challenge (`TestLip`). The proof passes to the limit in each term along the sequence of
`exists_c1_approx` by dominated convergence:

* bulk term: `∂ξ_k → ∂ξ` a.e. in `Q_T` with a uniform bound, against `m, w ∈ L¹`;
* initial and lateral terms: `ξ_k → ξ` uniformly on `Q̄_T` (so pointwise and bounded), against
  `m₀ ∈ L¹(Ω)` and `j ∈ L¹(∂Ω × (0,T))`.

The integrability of `m₀` and `j` is a hypothesis: for non-integrable data the Lean integrals
vanish and the statement would be false in general. It holds under `HypothesisPositive`
(`m0_bounds`, `j_bounds`) and, for `m₀`, even under `Hypothesis` alone when `m₀` is bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026
open scoped NNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}

theorem norm_unit_le (i : Fin N) : ‖((0, Pi.single i 1) : SpaceTime N)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (by simp) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  by_cases h : k = i <;> simp [h]

theorem norm_time_unit_le : ‖((1, 0) : SpaceTime N)‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp

/-- **`C¹` tests suffice** (`gap:affine-tests`, second half): the continuity equation against `C¹`
pairs vanishing at `T` implies the equation against every Lipschitz test, for integrable
`(m, w)`, `m₀` and `j`. -/
theorem lipschitz_equation_of_c1 (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hm : Integrable m (cylMeasure a b T))
    (hw : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T))
    (hc1 : ∀ ξ : C1Cyl a b T, ξ ∈ topVanish a b T →
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0)
    (ξ : TestLip N a b T) :
    (∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T))
      + (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T) = 0 := by
  obtain ⟨Gt, B, e, hB0, hd, htop, he0, hunif, hgrad, hae⟩ := exists_c1_approx hT ξ
  -- boundedness of `ξ` and of the error sequence
  obtain ⟨K, hK⟩ := ξ.lipschitz
  obtain ⟨Cξ, hCξ⟩ := (isCompact_closedCylinder a b T).exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨E, hE⟩ := he0.bddAbove_range
  have heE : ∀ k, e k ≤ E := fun k => hE ⟨k, rfl⟩
  have hGtb : ∀ k, ∀ z ∈ closedCylinder a b T, |Gt k z| ≤ |Cξ| + E := by
    intro k z hz
    have h1 := hunif k z hz
    have h2 : |ξ.toFun z| ≤ |Cξ| := by
      have := hCξ z hz; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h3 : |Gt k z| ≤ |ξ.toFun z| + |Gt k z - ξ.toFun z| := by
      have := abs_add_le (ξ.toFun z) (Gt k z - ξ.toFun z)
      simpa using this
    linarith [heE k]
  have hconv : ∀ z ∈ closedCylinder a b T, Tendsto (fun k => Gt k z) atTop (𝓝 (ξ.toFun z)) := by
    intro z hz
    have : Tendsto (fun k => |Gt k z - ξ.toFun z|) atTop (𝓝 0) :=
      squeeze_zero (fun k => abs_nonneg _) (fun k => hunif k z hz) he0
    have h2 := (tendsto_zero_iff_abs_tendsto_zero (fun k => Gt k z - ξ.toFun z)).2 this
    simpa using h2.add_const (ξ.toFun z)
  -- the equation for each approximant
  have hk : ∀ k, ((∫ z, (m z * fderiv ℝ (Gt k) z (1, 0) +
        ∑ i, w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)) ∂(cylMeasure a b T))
      + (∫ x, Gt k (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * Gt k z ∂(lateralMeasure a b T)) = 0 := by
    intro k
    have e1 := hc1 _ (C1Cyl.ofContDiff_mem_topVanish (a := a) (b := b) (hd k) (htop k))
    unfold lamFun at e1
    have hA : (∫ z, (m z * (C1Cyl.ofContDiff a b T (Gt k) (hd k)).dt z +
        w z ⬝ (C1Cyl.ofContDiff a b T (Gt k) (hd k)).grad z) ∂(cylMeasure a b T)) =
        ∫ z, (m z * fderiv ℝ (Gt k) z (1, 0) +
          ∑ i, w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)) ∂(cylMeasure a b T) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      have hzc := cylinder_subset_closedCylinder a b T hz
      simp only [C1Cyl.dt, C1Cyl.grad, C1Cyl.ofContDiff_der (hd k) hzc, dotProduct]
    have hB : (∫ x, (C1Cyl.ofContDiff a b T (Gt k) (hd k)).val (0, x) * m0 x ∂(boxMeasure a b)) =
        ∫ x, Gt k (0, x) * m0 x ∂(boxMeasure a b) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_boxOpen a b] with x hx
      rw [C1Cyl.ofContDiff_val (hd k) ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩]
    have hC : (∫ z, j z * (C1Cyl.ofContDiff a b T (Gt k) (hd k)).val z ∂(lateralMeasure a b T)) =
        ∫ z, j z * Gt k z ∂(lateralMeasure a b T) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      rw [C1Cyl.ofContDiff_val (hd k) (lateralSet_subset a b T hz)]
    rw [hA, hB, hC] at e1
    linarith [e1]
  -- limit of the bulk term
  have hbulk : Tendsto (fun k => ∫ z, (m z * fderiv ℝ (Gt k) z (1, 0) +
        ∑ i, w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)) ∂(cylMeasure a b T)) atTop
      (𝓝 (∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => B * (|m z| + ∑ i, |w z i|)) (fun k => ?_) ?_ (fun k => ?_) ?_
    · have hmeas : ∀ v : SpaceTime N, Measurable fun z => fderiv ℝ (Gt k) z v := fun v =>
        ((hd k).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).measurable
      refine (hm.aestronglyMeasurable.mul (hmeas _).aestronglyMeasurable).add ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hw i).aestronglyMeasurable.mul (hmeas _).aestronglyMeasurable
    · exact ((hm.abs.add (integrable_finsetSum _ fun i _ => (hw i).abs))).const_mul B
    · filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      rw [Real.norm_eq_abs]
      have h1 : |m z * fderiv ℝ (Gt k) z (1, 0)| ≤ B * |m z| := by
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have := hgrad k z hz (1, 0)
        exact this.trans (by
          calc B * ‖((1, 0) : SpaceTime N)‖ ≤ B * 1 :=
                mul_le_mul_of_nonneg_left norm_time_unit_le hB0
            _ = B := mul_one B)
      have h2 : ∀ i, |w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)| ≤ B * |w z i| := by
        intro i
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have := hgrad k z hz (0, Pi.single i 1)
        exact this.trans (by
          calc B * ‖((0, Pi.single i 1) : SpaceTime N)‖ ≤ B * 1 :=
                mul_le_mul_of_nonneg_left (norm_unit_le i) hB0
            _ = B := mul_one B)
      calc _ ≤ |m z * fderiv ℝ (Gt k) z (1, 0)| +
            |∑ i, w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)| := abs_add_le _ _
        _ ≤ B * |m z| + ∑ i, B * |w z i| :=
          add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => h2 i))
        _ = B * (|m z| + ∑ i, |w z i|) := by rw [mul_add, Finset.mul_sum]
    · have h0 := hae (1, 0)
      have hi : ∀ᵐ z ∂(cylMeasure a b T), ∀ i : Fin N,
          Tendsto (fun k => fderiv ℝ (Gt k) z (0, Pi.single i 1)) atTop
            (𝓝 (fderiv ℝ ξ.toFun z (0, Pi.single i 1))) :=
        ae_all_iff.mpr fun i => hae _
      filter_upwards [h0, hi] with z hz0 hzi
      exact (tendsto_const_nhds.mul hz0).add
        (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hzi i))
  -- limit of the initial term
  have hinit : Tendsto (fun k => ∫ x, Gt k (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (|Cξ| + E) * |m0 x|)
      (fun k => ?_) (hm0.abs.const_mul _) (fun k => ?_) ?_
    · have : Continuous fun x : Point N => Gt k (0, x) :=
        (hd k).continuous.comp (continuous_const.prodMk continuous_id)
      exact this.aestronglyMeasurable.mul hm0.aestronglyMeasurable
    · filter_upwards [ae_boxOpen a b] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hGtb k _ ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩) (abs_nonneg _)
    · filter_upwards [ae_boxOpen a b] with x hx
      exact (hconv _ ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩).mul_const _
  -- limit of the lateral term
  have hlat : Tendsto (fun k => ∫ z, j z * Gt k z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |j z| * (|Cξ| + E))
      (fun k => ?_) (hj.abs.mul_const _) (fun k => ?_) ?_
    · exact hj.aestronglyMeasurable.mul (hd k).continuous.aestronglyMeasurable
    · filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hGtb k _ (lateralSet_subset a b T hz)) (abs_nonneg _)
    · filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      exact (hconv _ (lateralSet_subset a b T hz)).const_mul _
  have hsum := (hbulk.add hinit).add hlat
  have hzero : Tendsto (fun k => (∫ z, (m z * fderiv ℝ (Gt k) z (1, 0) +
        ∑ i, w z i * fderiv ℝ (Gt k) z (0, Pi.single i 1)) ∂(cylMeasure a b T))
      + (∫ x, Gt k (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * Gt k z ∂(lateralMeasure a b T)) atTop (𝓝 0) := by
    simp only [hk]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hsum hzero

end GomesRicciardiChallenge
end
