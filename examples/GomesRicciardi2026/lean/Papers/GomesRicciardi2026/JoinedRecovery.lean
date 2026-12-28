/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxationDuality

/-!
# Joining the recovery sequence and its trace convergences (Part A)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`joined_recovery`: for a pair `d ∈ 𝒦`, the recovery sequence `(v_k, S_k)` of
`recovery_sequence`, in the form in which the dual inequality `cor:dual`
(`dual_inequality_finite_action_of_liminf`) and the relaxation theorem use it:

* `v_k ∈ termSet`, `-∂_t v_k + H(x,∇v_k) ≤ S_k` pointwise, `S_k ∈ L^{q'}` and
  `∫ |S_k - α|^{q'} → 0`;
* lateral: `∫∫ j v_k → ∫∫ j uLat`, unconditionally;
* initial: `∫ u₀ m₀ - δ ≤ ∫ v_k(0) m₀` eventually, for every `δ > 0` (the lower bound on the
  liminf, `initial_liminf`), conditional on `BoundaryHolder`.

The only extra hypothesis is `BoundaryHolder`, proved by `boundaryHolder`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

/-- `L^p` convergence to zero in the form `eLpNorm → 0` gives `∫ ‖F_n‖^p → 0` (`p ≥ 1`). -/
theorem tendsto_integral_norm_rpow_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {F : ℕ → α → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (h : Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ‖F n z‖ ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have key : ∀ n, ∫ z, ‖F n z‖ ^ p ∂μ =
      (eLpNorm (F n) (ENNReal.ofReal p) μ ^ p).toReal := by
    intro n
    have hn0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 ENNReal.ofReal_ne_top (hF n)
    rw [htr] at h1
    have h2 : eLpNorm (F n) (ENNReal.ofReal p) μ ^ p = ∫⁻ z, ‖F n z‖ₑ ^ p ∂μ := by
      rw [h1, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    rw [h2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      ((hF n).norm.aemeasurable.pow_const p).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  simp_rw [key]
  have h2 : Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal p) μ ^ p) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos hp0] at this
    exact this
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simpa [Function.comp_def] using this

section Joined

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The recovery sequence with the trace convergences** (paper 1743–1790): for `d ∈ 𝒦`,
a sequence of smooth pairs with the terminal datum, the differential inequality, the source
convergence in `L^{q'}`, the lateral convergence, and (from `BoundaryHolder`) the lower bound
on the liminf of the initial term. -/
theorem joined_recovery (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) :
    ∃ (v : ℕ → C1Cyl a b T) (S : ℕ → SpaceTime N → ℝ),
      (∀ k, v k ∈ termSet a b T uT) ∧
      (∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z) ∧
      (∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) ∧
      Tendsto (fun k => eLpNorm (fun z => S k z - d.α z) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ z, ‖S k z - d.α z‖ ^ conjExp q ∂(cylMeasure a b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
        (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i)
        (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0)) ∧
      Tendsto (fun k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b T)) atTop
        (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T))) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - δ ≤
        ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  obtain ⟨Cb, κ, hκ, hBH⟩ := hBH
  obtain ⟨v, S, ε, hε, lam, hvT, hSs, hvineq, hv1, hS1, hvr, hε0, hεab, hε1, hinit, hlam⟩ :=
    recovery_sequence hp hHe hHold hd
  have hSmem : ∀ n, MemLp (S n) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
    intro n
    have hc : IsCompact (closedCylinder a b T) := by
      rw [closedCylinder_eq_Icc_gen]; exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hSs n).continuous.continuousOn
    refine MemLp.of_bound (hSs n).continuous.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact hB z (cylinder_subset_closedCylinder a b T hz)
  have hq' : 1 ≤ conjExp q := (one_lt_conjExp hp.q_gt).le
  have hS2 : Tendsto (fun k => ∫ z, ‖S k z - d.α z‖ ^ conjExp q ∂(cylMeasure a b T)) atTop
      (𝓝 0) :=
    tendsto_integral_norm_rpow_of_eLpNorm hq'
      (fun n => ((hSmem n).sub hd.alpha_mem).aestronglyMeasurable) hS1
  have hjm : AEStronglyMeasurable j (lateralMeasure a b T) := by
    have h := hp.j_continuous.aestronglyMeasurable (μ := lateralMeasure a b T)
      (measurableSet_lateralSet a b T)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_lateralSet a b T (fun i => (hab i).le))] at h
  have hjtop : MemLp j ⊤ (lateralMeasure a b T) := by
    refine MemLp.of_bound hjm Cd ?_
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    obtain ⟨h1, h2⟩ := hpos.j_bounds z hz
    rw [Real.norm_of_nonneg (le_trans (by have := hpos.C_pos; positivity) h1)]
    exact h2
  have hg1 : ∀ i, Tendsto (fun n => eLpNorm (fun z => (v n).grad z i - d.g z i) 1
      (cylMeasure a b T)) atTop (𝓝 0) := by
    intro i
    refine tendsto_eLpNorm_one_of_rpow hp.r_gt.le (fun n => ?_) (hvr i)
    refine AEStronglyMeasurable.sub ?_ (hd.bv.integrable_g i).aestronglyMeasurable
    have hcont : ContinuousOn (fun z => (v n).grad z i) (cylinder a b T) :=
      ((v n).continuousOn_grad_Icc i).mono (fun z hz => by
        have := cylinder_subset_closedCylinder a b T hz
        rwa [closedCylinder_eq_Icc_gen] at this)
    exact hcont.aestronglyMeasurable (measurableSet_cylinder a b T)
  have hlat := tendsto_lateral_of_C1_gen hp.dim_pos hab hT hjtop hd.bv hv1 hg1
  exact ⟨v, S, hvT, hvineq, hSmem, hS1, hS2, hv1, hvr, hlat,
    fun δ hδ => initial_liminf hp hpos hHe hd hlam hκ (hBH d hd) hε hεab hε1 hε0 hinit δ hδ⟩

end Joined

end GomesRicciardiChallenge
end
