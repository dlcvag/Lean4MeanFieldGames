/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Lp.SetIntegralSq

/-!
# The Cauchy–Schwarz inequality for a finite measure

For a finite measure `μ` and a square integrable function `g`, the square of the integral is at
most `μ(univ)` times the integral of the square. The real case is TauCeti's inequality for a set
integral, through the interface `AnalysisBase.Lp.Upstream`, over the whole space; the case of a
function with values in a normed space follows from it applied to `‖g‖`.

Øksendal's Theorem 5.2.1 uses it for the drift term. The file
`AnalysisBase/Stochastic/ItoIntegralTime.lean` has a private copy of the real case, which a later
cleanup can replace with the theorem here.

## Main results

* `AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul`: `(∫ g)² ≤ μ(univ) ∫ g²` for real `g`.
* `AnalysisBase.Lp.norm_integral_sq_le_measureReal_univ_mul`:
  `‖∫ g‖² ≤ μ(univ) ∫ ‖g‖²` for `g ∈ L²` with values in a normed space.
-/

open MeasureTheory

namespace AnalysisBase.Lp

/-- **The Cauchy–Schwarz inequality for a finite measure**: `(∫ g)² ≤ μ(univ) ∫ g²` for a real
function `g` with integrable square. -/
theorem sq_integral_le_measureReal_univ_mul {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, g x ^ 2 ∂μ := by
  have hg1 : Integrable g μ := ((memLp_two_iff_integrable_sq hgm).2 hg).integrable one_le_two
  simpa using Upstream.sq_setIntegral_le_measureReal_mul_setIntegral_sq g Set.univ
    (measure_ne_top μ _) hg1.integrableOn hg.integrableOn

/-- **The same for a function with values in a normed space**: `‖∫ g‖² ≤ μ(univ) ∫ ‖g‖²` for
`g ∈ L²(μ)`. -/
theorem norm_integral_sq_le_measureReal_univ_mul {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → E} (hg : MemLp g 2 μ) :
    ‖∫ x, g x ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hn : MemLp (fun x ↦ ‖g x‖) 2 μ := hg.norm
  have hsq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).1 hn
  calc ‖∫ x, g x ∂μ‖ ^ 2 ≤ (∫ x, ‖g x‖ ∂μ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ ≤ μ.real Set.univ * ∫ x, ‖g x‖ ^ 2 ∂μ :=
        sq_integral_le_measureReal_univ_mul hn.aestronglyMeasurable hsq

end AnalysisBase.Lp
