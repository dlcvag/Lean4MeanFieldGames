/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Reflexive
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Weak sequential compactness in `Lᵖ` of Euclidean-valued functions

On a finite measure space and for `1 < p < ∞`, every bounded sequence in
`Lᵖ(μ; ℝᵈ)` has a subsequence converging weakly: against every element of the dual. The proof
splits `Lᵖ(μ; ℝᵈ)` into its `d` scalar coordinates, which form the reflexive product
`(Lᵖ(μ))ᵈ`, and applies the Eberlein–Šmulian form of sequential compactness.

* `AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp_vector`: the compactness statement.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `d` scalar coordinates of a Euclidean-valued `Lᵖ` class. -/
def coordCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    Lp (EuclideanSpace ℝ (Fin d)) p μ →L[ℝ] (Fin d → Lp ℝ p μ) :=
  ContinuousLinearMap.pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ

/-- Reassembly of a Euclidean-valued class from its scalar coordinates. -/
def assembleCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    (Fin d → Lp ℝ p μ) →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) p μ :=
  ∑ i : Fin d, (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)).compLpL p μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Lp ℝ p μ) i)

theorem assemble_coord (g : Lp (EuclideanSpace ℝ (Fin d)) p μ) :
    assembleCLM d p μ (coordCLM d p μ g) = g := by
  refine Lp.ext ?_
  simp only [assembleCLM, coordCLM, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply]
  have h1 := Lp.coeFn_finsetSum (μ := μ) Finset.univ (fun i : Fin d =>
    (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)).compLpL p μ)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ g))
  have h2 : ∀ i : Fin d, ∀ᵐ a ∂μ,
      (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single i (1 : ℝ)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)).compLpL p μ)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ g) a =
      ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ g a) • EuclideanSpace.single i (1 : ℝ) :=
    fun i => by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (((ContinuousLinearMap.id ℝ ℝ).smulRight
          (EuclideanSpace.single i (1 : ℝ)) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ g)] with a ha
      simpa using ha
  have h3 : ∀ i : Fin d, ∀ᵐ a ∂μ,
      ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ g a) = g a i :=
    fun i => ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [h1, ae_all_iff.2 h2, ae_all_iff.2 h3] with a ha1 ha2 ha3
  rw [ha1]
  ext j
  simp [Finset.sum_apply, ha2, ha3, Pi.single_apply]

/-- **Weak sequential compactness in `Lᵖ(μ; ℝᵈ)`.** -/
theorem exists_subseq_weakly_tendsto_lp_vector [IsFiniteMeasure μ] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {g : ℕ → Lp (EuclideanSpace ℝ (Fin d)) p μ} (hg : Bornology.IsBounded (Set.range g)) :
    ∃ (h : Lp (EuclideanSpace ℝ (Fin d)) p μ) (k : ℕ → ℕ), StrictMono k ∧
      ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ),
        Tendsto (fun n => ℓ (g (k n))) atTop (𝓝 (ℓ h)) := by
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin d → Lp ℝ p μ)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_pi fun _ => reflexive_lp hp hp_top
  have hbdd : Bornology.IsBounded (Set.range fun n => coordCLM d p μ (g n)) := by
    rw [show (Set.range fun n => coordCLM d p μ (g n)) = coordCLM d p μ '' Set.range g from
      (Set.range_comp _ _)]
    exact (coordCLM d p μ).lipschitzWith.isBounded_image hg
  obtain ⟨x, k, hk, hx⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hrefl hbdd
  refine ⟨assembleCLM d p μ x, k, hk, fun ℓ => ?_⟩
  have := hx (ℓ.comp (assembleCLM d p μ))
  simpa [assemble_coord] using this

end

end AnalysisBase.Lp
