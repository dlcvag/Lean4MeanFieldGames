/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessMajorantTime
import Papers.GomesRicciardi2026.RecoveryLemmaMain
import Papers.GomesRicciardi2026.PointwiseFinite
import Papers.GomesRicciardi2026.NormalizationSolutions
import Papers.GomesRicciardi2026.RecoveryReflect

/-!
# The maximum of two smooth subsolutions with a common source majorant (packet P16, 2316-2322)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`.

For the smooth subsolutions `u^ε`, `v^ε` of `lem:regularization`, with the sources `S^u`, `S^v`,
the maximum `z^ε = u^ε ∨ v^ε` is a (Lipschitz) subsolution with the common source majorant
`max(S^u, S^v)`: `-z^ε_t + H(x,∇z^ε) ≤ max(S^u,S^v)` a.e. (2316), and
`∫∫ (z^ε φ_t + H(x,∇z^ε) φ) ≤ ∫∫ max(S^u,S^v) φ + ∫ u_T φ(T)` for every `φ ≥ 0` (2318-2322).

* `selGrad_ineq`: the pointwise inequality (2316).
* `memLp_selGrad`: the selected gradient is in `L^r`.
* `max_smooth_inequality`: the integrated inequality (2318-2322), with the tacit integration by
  parts
  `max_time_ibp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section MajorantLimit

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- **The maximum is a subsolution with the common majorant** (2316): at every point of the open
cylinder, `-selDt + H(x, selGrad) ≤ max(S^u, S^v)`. -/
theorem selGrad_ineq (u v : C1Cyl a b T) {Su Sv : SpaceTime (n + 1) → ℝ}
    (hu : ∀ z ∈ cylinder a b T, -(u.dt z) + H z.2 (u.grad z) ≤ Su z)
    (hv : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ Sv z) :
    ∀ z ∈ cylinder a b T, -(selDt u v z) + H z.2 (selGrad u v z) ≤ max (Su z) (Sv z) := by
  classical
  intro z hz
  by_cases hc : v.val z < u.val z
  · simp only [selDt, selGrad, hc, ite_true]
    exact (hu z hz).trans (le_max_left _ _)
  · simp only [selDt, selGrad, hc, ite_false]
    exact (hv z hz).trans (le_max_right _ _)

/-- The selected gradient is in `L^r(Q_T)` (it is bounded: the gradients of `C¹` pairs are
continuous on the compact closed cylinder). -/
theorem memLp_selGrad (u v : C1Cyl a b T) (r : ℝ) (i : Fin (n + 1)) :
    MemLp (fun z => selGrad u v z i) (ENNReal.ofReal r) (cylMeasure a b T) := by
  classical
  obtain ⟨Bu, hBu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := a) (b := b)) |>.exists_bound_of_continuousOn (u.continuousOn_grad_Icc i)
  obtain ⟨Bv, hBv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := a) (b := b)) |>.exists_bound_of_continuousOn (v.continuousOn_grad_Icc i)
  have hset : MeasurableSet {z : SpaceTime (n + 1) | v.val z < u.val z} :=
    measurableSet_lt v.measurable_val u.measurable_val
  have hm : AEStronglyMeasurable (fun z => selGrad u v z i) (cylMeasure a b T) := by
    have := ((u.aestronglyMeasurable_der_apply (0, Pi.single i 1)).indicator hset).add
      ((v.aestronglyMeasurable_der_apply (0, Pi.single i 1)).indicator hset.compl)
    refine this.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : v.val z < u.val z <;> simp [selGrad, C1Cyl.grad, hz, Set.indicator]
  refine MemLp.of_bound hm (max Bu Bv) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  have hz' : z ∈ Icc 0 T ×ˢ Icc a b := by
    rw [← closedCylinder_eq_Icc_gen]; exact cylinder_subset_closedCylinder a b T hz
  by_cases hc : v.val z < u.val z
  · simp only [selGrad, hc, ite_true]
    exact (hBu z hz').trans (le_max_left _ _)
  · simp only [selGrad, hc, ite_false]
    exact (hBv z hz').trans (le_max_right _ _)

/-- **The integrated inequality for the maximum of two smooth subsolutions** (2318-2322): for
`φ ≥ 0` of the class `C^{1,0}_c((0,T] × Ω̄)`,
`∫∫ (max(u,v) φ_t + H(x,selGrad) φ) ≤ ∫∫ max(S^u,S^v) φ + ∫ u_T φ(T)`. -/
theorem max_smooth_inequality (hp : Hypothesis a b T H Hp f m0 j uT q r C) {u v : C1Cyl a b T}
    (hut : u ∈ termSet a b T uT) (hvt : v ∈ termSet a b T uT) {Su Sv : SpaceTime (n + 1) → ℝ}
    (hSu : Continuous Su) (hSv : Continuous Sv)
    (hu : ∀ z ∈ cylinder a b T, -(u.dt z) + H z.2 (u.grad z) ≤ Su z)
    (hv : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ Sv z)
    (φ : TestTimeC1 (n + 1)) (hφ0 : ∀ z, 0 ≤ φ.toFun z) :
    (∫ z, max (u.val z) (v.val z) * φ.dt z ∂(cylMeasure a b T)) +
        (∫ z, H z.2 (selGrad u v z) * φ.toFun z ∂(cylMeasure a b T)) ≤
      (∫ z, max (Su z) (Sv z) * φ.toFun z ∂(cylMeasure a b T)) +
        ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  set μ := cylMeasure a b T with hμ
  have hibp := max_time_ibp hT hab u v φ.continuous φ.continuous_dt φ.hasDerivAt
  -- the traces
  obtain ⟨δ, hδ, hφδ⟩ := φ.vanishes_near_zero
  have hZ : (∫ x, max (u.val (0, x)) (v.val (0, x)) * φ.toFun (0, x) ∂(boxMeasure a b)) = 0 := by
    have : ∀ x, φ.toFun (0, x) = 0 := fun x => hφδ 0 hδ.le x
    simp [this]
  have hTop : (∫ x, max (u.val (T, x)) (v.val (T, x)) * φ.toFun (T, x) ∂(boxMeasure a b)) =
      ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    have hxc : x ∈ boxClosed a b := boxOpen_subset a b hx
    rw [hut x hxc, hvt x hxc, max_self]
  rw [hZ, hTop, sub_zero] at hibp
  -- the integrability
  have hDi := integrable_selDt_mul (a := a) (b := b) (T := T) u v φ.continuous
  have hHi : Integrable (fun z => H z.2 (selGrad u v z) * φ.toFun z) μ :=
    integrable_mul_toFun (H_integrable hp (memLp_selGrad u v r)) φ
  have hSi : Integrable (fun z => max (Su z) (Sv z) * φ.toFun z) μ := by
    have hc : ContinuousOn (fun z => max (Su z) (Sv z)) (Icc 0 T ×ˢ Icc a b) :=
      (hSu.max hSv).continuousOn
    exact integrable_mul_toFun
      (AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T hc) φ
  -- the pointwise inequality
  have hpt : ∀ᵐ z ∂μ, (H z.2 (selGrad u v z) * φ.toFun z - selDt u v z * φ.toFun z) ≤
      max (Su z) (Sv z) * φ.toFun z := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have := selGrad_ineq u v hu hv z hz
    have h2 := mul_le_mul_of_nonneg_right this (hφ0 z)
    nlinarith
  have hsub : Integrable (fun z => H z.2 (selGrad u v z) * φ.toFun z -
      selDt u v z * φ.toFun z) μ := hHi.sub hDi
  have hint := integral_mono_ae hsub hSi hpt
  rw [integral_sub hHi hDi] at hint
  linarith

end MajorantLimit

end GomesRicciardiChallenge
end
