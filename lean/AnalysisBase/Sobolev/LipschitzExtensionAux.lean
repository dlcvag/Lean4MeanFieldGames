/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Auxiliary results for the extension operator on Lipschitz domains

General helpers used to build the extension operator `W^{1,p}(Ω) → W^{1,p}(ℝ^(n+1))` of a bounded
Lipschitz domain (Evans, *Partial Differential Equations*, §5.4, Theorem 1):

* `affineIsometryEquiv_eq`, `contDiff_affineIsometryEquiv`, `measurePreserving_affineIsometryEquiv`:
  an affine isometry equivalence of Euclidean spaces is smooth and preserves Lebesgue measure.
* `exists_bound_of_contDiff_hasCompactSupport`: a smooth compactly supported function has bounded
  value and gradient.
* `exists_smooth_one_on`: a smooth compactly supported function equal to `1` on a closed set inside
  a bounded open set `W`, supported in `W`.
* `ae_of_ae_restrict_top`: almost everywhere on the whole space.
* `exists_extensionL_of_pieces`: finitely many bounded pieces with a partition of unity on `Ω`
  glue to an extension operator.
-/

open MeasureTheory TopologicalSpace Filter Module Metric Set
open scoped ContDiff ENNReal Topology Gradient Manifold

namespace AnalysisBase.Sobolev

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An affine isometry equivalence is its linear part plus a translation. -/
theorem affineIsometryEquiv_eq (e : E ≃ᵃⁱ[ℝ] F) :
    (e : E → F) = fun y => e.linearIsometryEquiv y + e 0 := by
  funext y
  have := e.map_vadd (0 : E) y
  simpa using this

/-- An affine isometry equivalence of Euclidean spaces is smooth. -/
theorem contDiff_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) {k : WithTop ℕ∞} :
    ContDiff ℝ k (e : E → F) := by
  rw [affineIsometryEquiv_eq e]
  exact (e.linearIsometryEquiv.contDiff).add contDiff_const

/-- An affine isometry equivalence is locally Lipschitz on every set. -/
theorem locallyLipschitzOn_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) (s : Set E) :
    LocallyLipschitzOn s (e : E → F) := fun _ _ =>
  ⟨1, Set.univ, Filter.univ_mem, lipschitzOnWith_univ.2 e.toIsometryEquiv.isometry.lipschitzWith⟩

/-- The derivative of an affine isometry equivalence has norm at most `1`. -/
theorem norm_fderiv_affineIsometryEquiv_le (e : E ≃ᵃⁱ[ℝ] F) (x : E) :
    ‖fderiv ℝ (e : E → F) x‖ ≤ 1 := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) e.toIsometryEquiv.isometry.lipschitzWith
  simpa using this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- An affine isometry equivalence of Euclidean spaces preserves Lebesgue measure. -/
theorem measurePreserving_affineIsometryEquiv (e : E ≃ᵃⁱ[ℝ] F) :
    MeasurePreserving e (volume : Measure E) (volume : Measure F) := by
  have h : (e : E → F) = (fun y => y + e 0) ∘ e.linearIsometryEquiv := by
    funext y
    exact congrFun (affineIsometryEquiv_eq e) y
  rw [h]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

end Affine

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth compactly supported function has bounded value and gradient. -/
theorem exists_bound_of_contDiff_hasCompactSupport {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |f x| ≤ M) ∧ ∀ x, ‖∇ f x‖ ≤ M := by
  obtain ⟨C₁, hC₁⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C₂, hC₂⟩ := hcont.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  refine ⟨max C₁ C₂, ?_, fun x => ?_, fun x => ?_⟩
  · exact le_max_of_le_left ((norm_nonneg _).trans (hC₁ 0))
  · have h := hC₁ x
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by simp [gradient]
    rw [this]
    exact (hC₂ x).trans (le_max_right _ _)

/-- A smooth function with compact support, equal to `1` on a closed set `K` contained in a
bounded open set `W`, and supported in `W`. -/
theorem exists_smooth_one_on {K W : Set E} (hK : IsClosed K) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hKW : K ⊆ W) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ W ∧ ∀ y ∈ K, η y = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Unit) 𝓘(ℝ, E) hK
    (fun _ => W) (fun _ => hW) (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨(), hKW hy⟩)
  refine ⟨f (), contMDiff_iff_contDiff.1 (f ()).contMDiff, ?_, hf (), ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hWb.subset (hf ()))
  · intro y hy
    have := f.sum_eq_one hy
    rw [finsum_eq_sum_of_fintype] at this
    simpa using this

end Bounds

section Glue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost everywhere with respect to the restriction to the whole space. -/
theorem ae_of_ae_restrict_top {P : E → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (((⊤ : Opens E)) : Set E)), P y) :
    ∀ᵐ y ∂(volume : Measure E), P y := by
  simpa using h

/-- Gluing: finitely many continuous linear pieces `T i`, whose values on `Ω` are `ψ i` times the
value, with `∑ ψ i = 1` on `Ω`, and vanishing a.e. outside `V`, sum to an extension operator. -/
theorem exists_extensionL_of_pieces {ι : Type*} [Fintype ι] {Ω : Opens E} {V : Set E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ι → W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens E) p) (ψ : ι → E → ℝ)
    (hsum : ∀ y ∈ (Ω : Set E), ∑ i, ψ i y = 1)
    (hval : ∀ i u, (TauCeti.W1p.value (T i u) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun y => ψ i y * (TauCeti.W1p.value u : E → ℝ) y)
    (hvan : ∀ i u, ∀ᵐ y ∂(volume : Measure E), y ∉ V → TauCeti.W1p.value (T i u) y = 0) :
    ∃ ext : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens E) p, ∀ u : W1p volume Ω p,
      w1p_restrictL (le_top : Ω ≤ ⊤) (ext u) = u ∧
        ∀ᵐ y ∂(volume : Measure E), y ∉ V → TauCeti.W1p.value (ext u) y = 0 := by
  refine ⟨∑ i, T i, fun u => ?_⟩
  have hsumapp : (∑ i, T i) u = ∑ i, T i u := by simp
  have h2 : (TauCeti.W1p.value ((∑ i, T i) u) : E → ℝ)
      =ᵐ[volume.restrict (((⊤ : Opens E)) : Set E)] fun y => ∑ i, TauCeti.W1p.value (T i u) y := by
    rw [hsumapp]
    exact TauCeti.W1p.value_finsetSum_ae Finset.univ (fun i => T i u)
  refine ⟨?_, ?_⟩
  · apply TauCeti.W1p.ext_value
    apply Lp.ext
    have h1 := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤) ((∑ i, T i) u)
    have h2' := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) h2
    have hall : ∀ᵐ y ∂(volume.restrict (Ω : Set E)),
        ∀ i, TauCeti.W1p.value (T i u) y = ψ i y * TauCeti.W1p.value u y :=
      ae_all_iff.2 fun i => hval i u
    filter_upwards [h1, h2', hall, ae_restrict_mem Ω.isOpen.measurableSet] with y e1 e2 e3 hy
    rw [e1, e2]
    simp only [e3, ← Finset.sum_mul, hsum y hy, one_mul]
  · have hall : ∀ᵐ y ∂(volume : Measure E), ∀ i, y ∉ V → TauCeti.W1p.value (T i u) y = 0 :=
      ae_all_iff.2 fun i => hvan i u
    filter_upwards [ae_of_ae_restrict_top h2, hall] with y e2 e3 hy
    rw [e2]
    exact Finset.sum_eq_zero fun i _ => e3 i hy

end Glue

end AnalysisBase.Sobolev
