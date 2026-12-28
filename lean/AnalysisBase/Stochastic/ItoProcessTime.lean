/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegralTime
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# The Itô process `t B_t` (Øksendal, Example 4.1.4)

Øksendal's Example 4.1.4 applies the Itô formula to `g(t, x) = t x` and finds
`d(t B_t) = B_t dt + t dB_t`, that is, `t B_t = ∫_0^t B_s ds + ∫_0^t s dB_s`. Here `t B_t` is shown
to be the Itô process (`IsItoProcess`) with `u = B` and `v = t`, from the identity
`∫_0^t s dB_s = t B_t − ∫_0^t B_s ds` (`itoIntegral_time`), which is proved from the definition of
the integral, and the agreement of the integral (3.3.1) with that of Definition 3.1.6 on `V(0, t)`.

## Main results

* `AnalysisBase.Stochastic.ae_lintegral_enorm_brownian_lt_top`: almost surely,
  `∫_0^t |B_s| ds < ∞` for every `t`.
* `AnalysisBase.Stochastic.isItoProcess_time_mul_brownian`: `d(t B_t) = B_t dt + t dB_t`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- For a jointly measurable real Brownian motion for `ℱ`, almost surely `∫_0^t |B_s| ds < ∞` for
every `t ≥ 0`: condition (4.1.5) of Øksendal's Definition 4.1.1 for the drift `u = B`. -/
lemma ae_lintegral_enorm_brownian_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, ‖B s ω‖ₑ ∂(timeVolume 0 t) < ∞ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫⁻ s, ‖B s ω‖ₑ ∂(timeVolume 0 n) < ∞ := fun n ↦ by
    have hint : Integrable (Function.uncurry B) ((timeVolume 0 n).prod P) :=
      (memLp_uncurry_of_isFilteredPreBrownianReal hB hBm n).integrable one_le_two
    filter_upwards [hint.prod_left_ae] with ω hω
    exact hω.2
  filter_upwards [ae_all_iff.2 hn] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  calc ∫⁻ s, ‖B s ω‖ₑ ∂(timeVolume 0 t)
      ≤ ∫⁻ s, ‖B s ω‖ₑ ∂(timeVolume 0 n) := by
        rw [timeVolume_eq_restrict le_rfl hn]
        exact setLIntegral_le_lintegral _ _
    _ < ∞ := hω n

/-- **`d(t B_t) = B_t dt + t dB_t`** (Øksendal, Example 4.1.4): for a real Brownian motion `B` for
`ℱ`, jointly measurable in `(t, ω)`, the process `t B_t` is an Itô process with `u = B` and
`v = t`. -/
theorem isItoProcess_time_mul_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) :
    IsItoProcess (fun t ω ↦ (t : ℝ) * B t ω) B (fun s _ ↦ (s : ℝ)) B ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hvm : Measurable (Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) := by
    change Measurable fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)
    exact measurable_fst.coe_nnreal_real
  have hva : Adapted ℱ fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) := fun _ ↦ measurable_const
  have hvL : ∀ T : ℝ≥0, MemLp (Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) 2
      ((timeVolume 0 T).prod P) := fun T ↦ (memLp_coe_time T).comp_fst P
  refine
    { mem_itoClassW := fun T ↦ mem_itoClassW_of_memLp hvm hva (hvL T)
      measurable_drift := hBm
      adapted_drift := hB.adapted
      ae_lintegral_drift_lt_top := ae_lintegral_enorm_brownian_lt_top hB hBm
      ae_eq := fun t ↦ ?_ }
  filter_upwards [itoIntegralW_ae_eq_itoIntegral hB (zero_le : (0 : ℝ≥0) ≤ t) hvm hva (hvL t),
    itoIntegral_time hB hBm t] with ω hW hI
  simp only [hW, hI, NNReal.coe_zero, zero_mul, zero_add]
  ring

end AnalysisBase.Stochastic
