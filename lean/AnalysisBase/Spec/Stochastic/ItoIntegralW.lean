/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Specification: the Itô integral on the class `W(S, T)`

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Section 3.3, weakens condition (iii) of
Definition 3.1.4, `E[∫_S^T f² dt] < ∞`, to (iii)', `P(∫_S^T f² dt < ∞) = 1`, and calls
`W_H(S, T)` the class of processes that satisfy (i), (ii)' and (iii)' (Definition 3.3.2). For
`f ∈ W_H(S, T)` there are step functions `f_n` with `∫_S^T (f_n - f)² dt → 0` in probability, the
integrals `∫_S^T f_n dB` then converge in probability, and the limit depends only on `f`: it is
the Itô integral of `f` (3.3.1). These definitions follow that construction:

* `itoClassW ℱ P S T` is the set of processes `f : ℝ≥0 → Ω → ℝ` that are jointly measurable
  (condition (i)), adapted to `ℱ` (condition (ii)' b)), and have `∫_S^T f² dt < ∞` for `P`-almost
  every `ω` (condition (iii)'). As for `itoClass`, the filtration `ℱ` is a parameter, and the
  theorems assume that `B` is a Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`), which gives
  condition (ii)' a);
* `itoIntegralW B ℱ P S T f` is a limit in probability of the integrals `elementaryIntegral` of
  elementary processes `φ_n` with `∫_S^T (φ_n - f)² dt → 0` in probability, chosen when such a
  sequence and limit exist, and `0` otherwise. That they exist for `f ∈ W(S, T)`, and that all such
  limits agree almost surely, are theorems, so the integral is defined up to a null set, as
  Øksendal's is.

The integrals `∫_S^T (·)² dt` are lower Lebesgue integrals of `ENNReal.ofReal` of squares against
`timeVolume S T`, so that no junk value of a Bochner integral enters the definitions.

## Main definitions

* `AnalysisBase.Stochastic.itoClassW`: the class `W(S, T)` of Definition 3.3.2.
* `AnalysisBase.Stochastic.itoIntegralW`: the Itô integral (3.3.1) of a process of `W(S, T)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Øksendal's class **`W(S, T)`** (Definition 3.3.2), for the filtration `ℱ`: the processes
`f(t, ω)` that are jointly measurable (condition (i) of Definition 3.1.4), adapted to `ℱ`
(condition (ii)' b)), and satisfy `∫_S^T f(t, ω)² dt < ∞` for `P`-almost every `ω`
(condition (iii)'). -/
def itoClassW (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) : Set (ℝ≥0 → Ω → ℝ) :=
  {f | Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
    ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞}

open scoped Classical in
/-- The **Itô integral** `∫_S^T f(t, ω) dB_t(ω)` of a process `f` of the class `W(S, T)`
(Øksendal (3.3.1)): a limit in probability of the integrals `∫_S^T φ_n dB` of elementary processes
`φ_n` with `∫_S^T (φ_n - f)² dt → 0` in probability, chosen when such a sequence and limit exist,
and `0` otherwise. For a Brownian motion `B` for `ℱ` and `f ∈ W(S, T)` they exist, and all such
limits agree almost surely. -/
noncomputable def itoIntegralW (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (S T : ℝ≥0) (f : ℝ≥0 → Ω → ℝ) : Ω → ℝ :=
  if h : ∃ X : Ω → ℝ, ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ),
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0)) ∧
      TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X
  then h.choose else 0

end AnalysisBase.Stochastic
