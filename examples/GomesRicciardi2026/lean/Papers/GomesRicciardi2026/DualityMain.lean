/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLipschitzExt

/-!
# `dualityA` with the Lipschitz gap closed (paper 1124–1265)

Record: `docs/proposals/GR-DUALITY-3.md`. Under `Hypothesis` and `HypothesisPositive`
the data `m₀`, `j` are integrable (`m₀ ≤ Cd` on `Ω`, `j ≤ Cd` on the lateral set), so the
condition `LipschitzExtension` of `DualityAssemble` holds (`lipschitzExtension_of_data`, from
`lipschitz_equation_of_c1`), and `dualityA_conditional` depends only on the finite-action
competitor (`gap:properness`), which `exists_competitor` (`DualityCompetitor.lean`) supplies.

* `integrable_m0`, `integrable_j`;
* `lipschitzExtension_of_data`: `LipschitzExtension a b T m0 j`;
* `dualityA_of_competitor`: `dualityA`, with the competitor as the only remaining hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

section Data

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)

include hp hpos

/-- `m₀` is integrable on the box (it is continuous and bounded by `Cd` there). -/
theorem integrable_m0 : Integrable m0 (boxMeasure a b) := by
  have hmeas : AEStronglyMeasurable m0 (boxMeasure a b) :=
    hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
  refine Integrable.of_bound hmeas Cd ?_
  filter_upwards [ae_boxOpen a b] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.m0_nonneg x hx)]
  exact (hpos.m0_bounds x hx).2

/-- `j` is integrable on the lateral boundary (it is continuous and bounded by `Cd` there). -/
theorem integrable_j : Integrable j (lateralMeasure a b T) := by
  have hab : ∀ i, a i ≤ b i := fun i => (hp.box_nondeg i).le
  have hmeas : AEStronglyMeasurable j (lateralMeasure a b T) := by
    have h := ContinuousOn.aestronglyMeasurable (μ := lateralMeasure a b T)
      hp.j_continuous (measurableSet_lateralSet a b T)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_lateralSet a b T hab)] at h
  refine Integrable.of_bound hmeas Cd ?_
  filter_upwards [ae_lateralSet a b T hab] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.j_nonneg z hz)]
  exact (hpos.j_bounds z hz).2

/-- **The condition `LipschitzExtension` holds for the data** under `Hypothesis` and
`HypothesisPositive` (it uses `m₀ ≤ Cd` and `j ≤ Cd`, only for integrability). -/
theorem lipschitzExtension_of_data : LipschitzExtension a b T m0 j :=
  fun _ _ hm hw hc ξ =>
    lipschitz_equation_of_c1 hp.time_pos hp.box_nondeg (integrable_m0 hp hpos)
      (integrable_j hp hpos) hm hw hc ξ

/-- **`dualityA`, with the Lipschitz gap closed.** The only remaining hypothesis is a
finite-action competitor `hcomp` (`gap:properness`). -/
theorem dualityA_of_competitor
    (hcomp : ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      Measurable m ∧ Measurable w ∧ Integrable m (cylMeasure a b T) ∧
      (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) ∧
      (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) ∧
      (∀ ξ ∈ topVanish a b T,
        (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0) ∧
      actionM a b T f H m0 j uT m w < ⊤) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      IsAdmissible a b T m0 j m w ∧ actionM a b T f H m0 j uT m w < ⊤ ∧
      (∀ m' w', IsAdmissible a b T m0 j m' w' →
        actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w') ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) :=
  dualityA_conditional hp hpos (lipschitzExtension_of_data hp hpos) hcomp

end Data

end GomesRicciardiChallenge
end
