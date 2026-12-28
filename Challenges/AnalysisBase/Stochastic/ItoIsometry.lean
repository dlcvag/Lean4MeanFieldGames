/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the Itô isometry (Øksendal, Lemma 3.1.5)

Target statements for Øksendal, *Stochastic Differential Equations*, Section 3.1, for a real
Brownian motion `B` for a filtration `ℱ`: the classes of the generators of the elementary processes
and their integrals are the expected functions; the Itô isometry for elementary processes,
Lemma 3.1.5, as an equality of `L²` norms and in the book's form (3.1.11); and its consequences for
the extension of Definition 3.1.6, which agrees with the elementary integral and is an isometry on
the closure of the elementary processes.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The class in `L²(dt ⊗ P)` of a generator is its process `e(ω) 1_{[a, b)}(t)`, for a finite
`P`. -/
theorem ElementaryGen.toLp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S T : ℝ≥0} (g : ElementaryGen ℱ S T) (P : Measure Ω) [IsFiniteMeasure P] :
    g.toLp P =ᵐ[(timeVolume S T).prod P] Function.uncurry g.process := by
  sorry

/-- The integral of a generator is `e (B_b - B_a)` (Øksendal (3.1.10)), for a Brownian motion for
`ℱ`. -/
theorem ElementaryGen.integral_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (g : ElementaryGen ℱ S T) :
    g.integral B P =ᵐ[P] fun ω ↦ g.e ω * (B g.b ω - B g.a ω) := by
  sorry

/-- **The Itô isometry for elementary processes** (Øksendal, Lemma 3.1.5): the `L²(P)` norm of the
integral of an elementary process is the `L²(dt ⊗ P)` norm of the process. -/
theorem norm_elementaryIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    ‖elementaryIntegral B ℱ P S T φ‖ = ‖elementaryEmbedding ℱ P S T φ‖ := by
  sorry

/-- **The Itô isometry for elementary processes**, in Øksendal's form (3.1.11): for the elementary
process `φ = ∑ c_g e_g 1_{[a_g, b_g)}`,
`E[(∑ c_g e_g (B_{b_g} - B_{a_g}))²] = E[∫_S^T φ(t)² dt]`. -/
theorem integral_sq_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    ∫ ω, (φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω))) ^ 2 ∂P =
      ∫ ω, ∫ t, (φ.sum fun g c ↦ c * g.process t ω) ^ 2 ∂(timeVolume S T) ∂P := by
  sorry

/-- The Itô integral of Definition 3.1.6 extends the elementary integral: at the class of an
elementary process it is the integral (3.1.10). -/
theorem itoIntegralCLM_elementaryEmbedding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegralCLM B ℱ P S T ⟨elementaryEmbedding ℱ P S T φ,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)⟩ =
      elementaryIntegral B ℱ P S T φ := by
  sorry

/-- The Itô integral of an elementary process, as a process (Øksendal (3.1.10) and
Definition 3.1.6): `∫_S^T φ dB = ∑ c_g e_g (B_{b_g} - B_{a_g})` almost surely, for
`φ = ∑ c_g e_g 1_{[a_g, b_g)}`. -/
theorem itoIntegral_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegral B ℱ P S T (fun t ω ↦ φ.sum fun g c ↦ c * g.process t ω) =ᵐ[P]
      fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) := by
  sorry

/-- **The Itô isometry on the closure of the elementary processes** (Øksendal, Definition 3.1.6;
Corollary 3.1.7 for the classes in that closure): the `L²(P)` norm of the integral of a class is its
`L²(dt ⊗ P)` norm. -/
theorem norm_itoIntegralCLM {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    (F : elementaryClosure ℱ P S T) :
    ‖itoIntegralCLM B ℱ P S T F‖ = ‖(F : Lp ℝ 2 ((timeVolume S T).prod P))‖ := by
  sorry

end AnalysisBase.Stochastic
