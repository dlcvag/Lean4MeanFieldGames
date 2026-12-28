/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceTime
import Papers.GomesRicciardi2026.PointwiseFinite
import Papers.GomesRicciardi2026.PointwiseDefects
import Papers.GomesRicciardi2026.RelaxationBulk

/-!
# The clipped source of the minimizing sequence (packet P9, paper 1855–1861)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. New definitions,
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28): `clipSrc`,
`relaxedDataSrc`.

For `v ∈ C¹(Q̄_T)` the paper sets `α := max{-v_t + H(x,∇v), f(t,x,0)}`; then
`F*(α) = F*(-v_t + H(x,∇v))` (`rem23`), so `𝓘(v) = 𝒦(v,α)`, and `(v,α) ∈ 𝒦`.

* `clipSrc f H v`: the source `α`;
* `clipSrc_memLp`: `α ∈ L^{q'}` (it is bounded);
* `clipSrc_ge_neg`: `α ≥ -C` on the cylinder;
* `integral_Fstar_clip`: `∫F*(α) = ∫F*(-v_t + H(x,∇v))`;
* `relaxedDataSrc`, `relaxedDataSrc_admissible`: the pair `(v, S) ∈ 𝒦` for every `S ∈ L^{q'}` with
  `-v_t + H(x,∇v) ≤ S` a.e. (the datum of `relaxedDataOfC1`, with the source replaced).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Clip

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

/-- The source `α = max{-v_t + H(x,∇v), f(t,x,0)}` of the minimizing sequence (1855). -/
def clipSrc (f : ℝ → Point (n + 1) → ℝ → ℝ) (H : Point (n + 1) → Point (n + 1) → ℝ)
    (v : C1Cyl a b T) : SpaceTime (n + 1) → ℝ :=
  fun z => max (-(v.dt z) + H z.2 (v.grad z)) (f z.1 z.2 0)

theorem le_clipSrc (v : C1Cyl a b T) (z : SpaceTime (n + 1)) :
    -(v.dt z) + H z.2 (v.grad z) ≤ clipSrc f H v z := le_max_left _ _

theorem clipSrc_ge_neg (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T)
    {z : SpaceTime (n + 1)} (hz : z ∈ cylinder a b T) : -C ≤ clipSrc f H v z := by
  have h := f_zero_abs_le hp (t := z.1) ⟨hz.1.1.le, hz.1.2.le⟩ hz.2
  exact (neg_le_of_abs_le h).trans (le_max_right _ _)

theorem clipSrc_aestronglyMeasurable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (v : C1Cyl a b T) : AEStronglyMeasurable (clipSrc f H v) (cylMeasure a b T) := by
  have hdt : AEStronglyMeasurable v.dt (cylMeasure a b T) :=
    (AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc).aestronglyMeasurable
  exact ((hdt.neg.add (v.aestronglyMeasurable_H_grad hp)).aemeasurable.max
    (f_zero_aemeasurable hp)).aestronglyMeasurable

/-- The clipped source is in `L^{q'}`: it is bounded. -/
theorem clipSrc_memLp (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T) :
    MemLp (clipSrc f H v) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
  obtain ⟨B, hB⟩ := v.H_grad_bound hp
  refine MemLp.of_bound (clipSrc_aestronglyMeasurable hp v) (‖v‖ + B + C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  have h1 := f_zero_abs_le hp (t := z.1) ⟨hz.1.1.le, hz.1.2.le⟩ hz.2
  have h2 := v.abs_dt_le z
  have h3 := hB z hz
  rw [Real.norm_eq_abs]
  unfold clipSrc
  rw [abs_le]
  constructor
  · have := le_max_right (-(v.dt z) + H z.2 (v.grad z)) (f z.1 z.2 0)
    have := neg_abs_le (f z.1 z.2 0)
    have := abs_nonneg (v.dt z)
    have := abs_nonneg (H z.2 (v.grad z))
    nlinarith [abs_nonneg (f z.1 z.2 0), le_max_right (-(v.dt z) + H z.2 (v.grad z))
      (f z.1 z.2 0)]
  · refine max_le ?_ ?_
    · have := le_abs_self (-(v.dt z)); rw [abs_neg] at this
      have := le_abs_self (H z.2 (v.grad z))
      have := abs_nonneg (f z.1 z.2 0)
      have := (abs_nonneg (v.dt z))
      linarith [hp.C_pos]
    · have := le_abs_self (f z.1 z.2 0)
      have := abs_nonneg (v.dt z)
      have := norm_nonneg v
      have := abs_nonneg (H z.2 (v.grad z))
      linarith [hp.C_pos]

/-- `∫F*(α) = ∫F*(-v_t + H(x,∇v))` (`rem23`, 1855–1858). -/
theorem integral_Fstar_clip (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T) :
    ∫ z, Fstar f z.1 z.2 (clipSrc f H v z) ∂(cylMeasure a b T) =
      ∫ z, Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z)) ∂(cylMeasure a b T) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  exact Fstar_max_eq hp ⟨hz.1.1.le, hz.1.2.le⟩ hz.2 _

/-- The datum `(v, S)` of `relaxedDataOfC1`, with the source replaced by `S`. -/
def relaxedDataSrc (H : Point (n + 1) → Point (n + 1) → ℝ) (v : C1Cyl a b T)
    (S : SpaceTime (n + 1) → ℝ) : RelaxedData (n + 1) :=
  { relaxedDataOfC1 H v with α := S }

/-- **`(v, S) ∈ 𝒦`** for `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and every `S ∈ L^{q'}` with
`-v_t + H(x,∇v) ≤ S` a.e. -/
theorem relaxedDataSrc_admissible (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (v : C1Cyl a b T) (hv : v ∈ termSet a b T uT) {S : SpaceTime (n + 1) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hAS : ∀ᵐ z ∂(cylMeasure a b T), -(v.dt z) + H z.2 (v.grad z) ≤ S z) :
    (relaxedDataSrc H v S).IsAdmissible a b T H uT q r := by
  have h := v.relaxedAdmissible hp hv
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (conjExp q) :=
    ENNReal.one_le_ofReal.mpr (one_lt_conjExp hp.q_gt).le
  refine ⟨h.bv, hS, h.grad_mem, ?_, h.terminal⟩
  intro φ hφ0
  obtain ⟨hI, hle⟩ := h.hj φ hφ0
  refine ⟨hI, hle.trans ?_⟩
  obtain ⟨Cφ, hCφ⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn φ.continuous.continuousOn
  have hbd : ∀ᵐ z ∂(cylMeasure a b T), ‖φ.toFun z‖ ≤ Cφ := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact hCφ z (AnalysisBase.BoundedVariation.boxBV_cylinder_subset_Icc a b T hz)
  have hI1 : Integrable (fun z => S z * φ.toFun z) (cylMeasure a b T) :=
    (hS.integrable hq1).mul_bdd φ.continuous.aestronglyMeasurable hbd
  have hI0 : Integrable (fun z => (relaxedDataOfC1 H v).α z * φ.toFun z) (cylMeasure a b T) :=
    (h.alpha_mem.integrable hq1).mul_bdd φ.continuous.aestronglyMeasurable hbd
  have hmono : (∫ z, (relaxedDataOfC1 H v).α z * φ.toFun z ∂(cylMeasure a b T)) ≤
      ∫ z, S z * φ.toFun z ∂(cylMeasure a b T) := by
    refine integral_mono_ae hI0 hI1 ?_
    filter_upwards [hAS] with z hz
    exact mul_le_mul_of_nonneg_right hz (hφ0 z)
  have : (∫ z, (relaxedDataSrc H v S).α z * φ.toFun z ∂(cylMeasure a b T)) =
      ∫ z, S z * φ.toFun z ∂(cylMeasure a b T) := rfl
  change _ ≤ (∫ z, (relaxedDataSrc H v S).α z * φ.toFun z ∂(cylMeasure a b T)) + _
  rw [this]
  linarith

end Clip

end GomesRicciardiChallenge
end
