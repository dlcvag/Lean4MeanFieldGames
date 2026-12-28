/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Measure and Integration Complements from Friedman

Independent challenge statements for `AnalysisBase.Lp.MeasureComplements`.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **Continuity of a measure on a convergent sequence of sets**
(Friedman, Corollary 1.2.3, p. 7). -/
theorem tendsto_measure_of_liminf_eq_limsup
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ℕ → Set α} (hE : ∀ n, MeasurableSet (E n))
    (hlim : liminf E atTop = limsup E atTop)
    (hfin : μ (⋃ n, E n) < ∞) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 (μ (limsup E atTop))) := by
  sorry

/-- **Completeness with respect to convergence in measure**
(Friedman, Corollary 2.4.4, p. 39). -/
theorem exists_tendstoInMeasure_of_cauchyInMeasure
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n))
    (hcauchy : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun p : ℕ × ℕ => μ {x | ε ≤ |f p.1 x - f p.2 x|}) atTop (𝓝 0)) :
    ∃ g : α → ℝ, Measurable g ∧ TendstoInMeasure μ f atTop g := by
  sorry

/-- **Equivalence of Bochner integrability and Friedman's simple-function definitions**
(Friedman, Definition 2.6.1 and Theorem 2.6.1, p. 42). -/
theorem integrable_tfae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    List.TFAE
      [Integrable f μ,
       ∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
         Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
         ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x)),
       ∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
         Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
         TendstoInMeasure μ (fun n x => s n x) atTop f] := by
  sorry

/-- **Equivalence of Friedman's two simple-function definitions of integrability**
(Friedman, Theorem 2.6.1, p. 42). -/
theorem exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    (∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
      Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x))) ↔
    (∃ s : ℕ → SimpleFunc α ℝ, (∀ n, Integrable (s n) μ) ∧
      Tendsto (fun p : ℕ × ℕ => ∫ x, |s p.1 x - s p.2 x| ∂μ) atTop (𝓝 0) ∧
      TendstoInMeasure μ (fun n x => s n x) atTop f) := by
  sorry

/-- **Set integrals vanish along a sequence of measurable sets converging to a null set**
(Friedman, Corollary 2.8.5, p. 53). -/
theorem tendsto_setIntegral_zero_of_liminf_eq_limsup_of_measure_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : α → F} (hf : Integrable f μ)
    {E : ℕ → Set α} (hE : ∀ n, MeasurableSet (E n))
    {s : Set α} (hliminf : liminf E atTop = s) (hlimsup : limsup E atTop = s)
    (hs : μ s = 0) :
    Tendsto (fun n => ∫ x in E n, f x ∂μ) atTop (𝓝 0) := by
  sorry

/-- **$\varepsilon$-$\delta$ characterization of absolute continuity for measures**
(Friedman, Theorem 2.12.2, p. 68, total-variation measure form). -/
theorem exists_delta_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hfin : ∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞)
    (hac : ν ≪ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E, MeasurableSet E → μ E < ENNReal.ofReal δ → ν E < ENNReal.ofReal ε := by
  sorry

/-- **$\varepsilon$-$\delta$ characterization of absolute continuity for finite signed measures**
(Friedman, Theorem 2.12.2, p. 68, specialized to Mathlib's `SignedMeasure α`). -/
theorem exists_delta_totalVariation_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] (μ ν : SignedMeasure α)
    (hac : ∀ E, MeasurableSet E → μ.totalVariation E = 0 → ν E = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E, MeasurableSet E →
        μ.totalVariation E < ENNReal.ofReal δ →
        ν.totalVariation E < ENNReal.ofReal ε := by
  sorry

end AnalysisBase.Lp
