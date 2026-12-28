/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthLimit
import Papers.GomesUcer2026.StrongDecomp

/-!
# `FourBounds` and `FifthBound` in the Lebesgue-decomposition form of the paper

The proof of `weak.is.strong` (`main.tex` 2610-2860) uses `u_t^s ≥ 0`, `(u_t^{ac})⁻ ∈ L^β'` and
`(-u_t^{ac} + H(·,Du,0))⁺ ∈ L^β'`; the bounds proved for `weak_exists` are stated through Jordan
parts (`FourBounds`, `FifthBound`). Here the translation, from `decomp_of_negPart` and
`decomp_of_posPart_add`.

* `singularPart_nonneg_of_fourBounds`, `negPart_acDensity_memLp`;
* `singularPart_nonneg_of_fifthBound`, `posPart_acDensity_memLp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Bridge

variable {d : ℕ} {T α β : ℝ}

theorem one_le_ofReal_bp (hβ : 1 < β) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (bp_gt_one hβ).le

/-- `FourBounds` gives `(τ^{ac})⁻ ∈ L^β'`. The paper's `u_t^s ≥ 0` is not taken from here: it is
derived from the variational inequality, as in the paper, by `mu_improved_singular`. -/
theorem acPart_of_fourBounds (hβ : 1 < β) {m : Q d → ℝ} {g : Q d → E d}
    {τ : SignedMeasure (Q d)} (h : FourBounds T α β m g τ) :
    MemLp (fun z => max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) := by
  obtain ⟨-, -, ⟨n, hn0, hn, hneg⟩, -⟩ := h
  obtain ⟨-, h2⟩ := decomp_of_negPart τ (hn.integrable (one_le_ofReal_bp hβ)) hn0 hneg
  refine hn.mono ?_ ?_
  · exact ((SignedMeasure.measurable_rnDeriv τ _).neg.max measurable_const).aestronglyMeasurable
  · filter_upwards [h2, hn0] with z hz hz0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg hz0]
    exact max_le hz hz0

/-- `FifthBound` gives `τ^s ≥ 0` and `(-τ^{ac} + H(·,Du,0))⁺ ∈ L^β'`. -/
theorem acPart_of_fifthBound (hβ : 1 < β) {H : Q d → E d → ℝ≥0 → ℝ} {g : Q d → E d}
    {τ : SignedMeasure (Q d)} (h : FifthBound T β H g τ) :
    (∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A) ∧
      MemLp (fun z => max (-(τ.rnDeriv (cylinderMeasure d T) z) + H z (g z) 0) 0)
        (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  obtain ⟨hH, h', hh0, hh, hpos⟩ := h
  have hh : MemLp h' (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := hh
  obtain ⟨h1, h2⟩ := decomp_of_posPart_add τ hH (hh.integrable (one_le_ofReal_bp hβ)) hh0 hpos
  refine ⟨h1, hh.mono ?_ ?_⟩
  · exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((SignedMeasure.measurable_rnDeriv τ _).neg.aestronglyMeasurable.add hH.aestronglyMeasurable)
  · filter_upwards [h2, hh0] with z hz hz0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg hz0]
    exact max_le hz hz0

end Bridge

end

end Papers.GomesUcer2026
