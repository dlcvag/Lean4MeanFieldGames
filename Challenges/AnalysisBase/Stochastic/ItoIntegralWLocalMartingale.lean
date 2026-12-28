/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Challenge: the Itô integral on `W` is a local martingale

Target statements for `AnalysisBase.Stochastic.ItoIntegralWLocalMartingale`, from Øksendal,
*Stochastic Differential Equations*, Section 3.3, p. 35, after (3.3.1), for a process `f` of the
class `W_H = ⋂_{T > 0} W_H(0, T)` (Definition 3.3.2): "As before there exists a t-continuous
version of this integral. [...] Note, however, that this integral is not in general a martingale.
[...] It is, however, a local martingale. See Karatzas and Shreve (1991), p. 146. See also
Exercise 7.12."

Exercise 7.12 defines: an `N_t`-adapted process `Z(t)` is a local martingale for `{N_t}` if there
is an increasing sequence of `N_t`-stopping times `τ_k` with `τ_k → ∞` almost surely and
`Z(t ∧ τ_k)` an `N_t`-martingale for every `k`. The second target states this definition as
written; the third states it with Mathlib's `ProbabilityTheory.Locally`, whose localizing
sequences are increasing and tend to `∞` almost surely, and which stops `1_{τ_k > 0} Z` rather
than `Z`.

The Brownian motion has almost surely continuous paths (the book's convention from p. 15 on, as
in `ItoIntegralWContinuousVersion`), and in the second and third targets `ℱ 0` contains every
measurable `P`-null set (the book's Definition 3.1.2, as in Corollary 3.2.6,
`martingale_itoIntegral`), so that a measurable version of the integral is adapted. The version
`M` has each `M t` measurable and every path continuous: the book's "t-continuous version",
which the first target provides.

* `AnalysisBase.Stochastic.exists_continuous_itoIntegralW`
* `AnalysisBase.Stochastic.localMartingale_itoIntegralW`
* `AnalysisBase.Stochastic.locally_martingale_itoIntegralW`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral on `W` has a continuous version on `[0, ∞)`** (Øksendal, Section 3.3,
p. 35). For a real Brownian motion `B` for `ℱ` with almost surely continuous paths and `f` in
`W(0, T)` for every `T`, there is a process `M` with each `M t` measurable and every path
continuous, such that `M t = ∫_0^t f dB` almost surely for every `t ≥ 0`. -/
theorem exists_continuous_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (M t)) ∧ (∀ ω, Continuous fun t ↦ M t ω) ∧
      ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f := by
  sorry

/-- **The Itô integral on `W` is a local martingale** (Øksendal, Section 3.3, p. 35, with the
definition of Exercise 7.12). For a real Brownian motion `B` for `ℱ` with almost surely continuous
paths, a filtration whose `ℱ 0` contains the null sets, `f` in `W(0, T)` for every `T`, and a
version `M` of `t ↦ ∫_0^t f dB` with measurable values and continuous paths, `M` is adapted and
there are stopping times `τ_k`, increasing in `k`, with `τ_k → ∞` almost surely and
`t ↦ M_{t ∧ τ_k}` a martingale for every `k`. -/
theorem localMartingale_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) :
    Adapted ℱ M ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ k, IsStoppingTime ℱ (τ k)) ∧
      (∀ ω, Monotone fun k ↦ τ k ω) ∧ (∀ᵐ ω ∂P, Tendsto (fun k ↦ τ k ω) atTop (𝓝 ⊤)) ∧
      ∀ k, Martingale (stoppedProcess M (τ k)) ℱ P := by
  sorry

/-- **The Itô integral on `W` is a local martingale**, with Mathlib's definition
`ProbabilityTheory.Locally` (Øksendal, Section 3.3, p. 35): under the hypotheses of
`localMartingale_itoIntegralW`, `M` is locally a martingale for `ℱ`. -/
theorem locally_martingale_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ T, f ∈ itoClassW ℱ P 0 T)
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegralW B ℱ P 0 t f) :
    Locally (fun X ↦ Martingale X ℱ P) ℱ M P := by
  sorry

end AnalysisBase.Stochastic
