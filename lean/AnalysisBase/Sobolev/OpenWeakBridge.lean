/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakSobolev
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# The library's weak derivative and TauCeti's

On an open set `Ω` of a finite-dimensional real inner product space with an additive Haar
measure, the library's `AnalysisBase.Sobolev.OpenWeak.HasWeakDerivOn` (integrals over `Ω`,
unbundled test functions) is equivalent to `TauCeti.HasWeakFDerivOn` (integrals over the space,
bundled test functions `𝓓(Ω, ℝ)`).

* `hasWeakDerivOn_iff_hasWeakFDerivOn`: the equivalence.
* `memW1pOn_of_w1p`, `exists_w1p_of_memW1pOn`: `MemW1pOn μ Ω p u g` holds exactly when `(u, g)`
  is represented by an element of `TauCeti.W1p`, the gradient `G` being such that
  `g x = ⟪G x, ·⟫`.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- For a test function of `Ω`, the integral over the space of `∂_vφ · u` is the integral over `Ω`
of `u ∂_vφ`. -/
private theorem integral_lineDeriv_smul_eq {φ : E → ℝ} (hφ : IsTestOn (Ω : Set E) φ) (v : E) :
    ∫ x, lineDeriv ℝ φ x v • u x ∂μ = ∫ x in (Ω : Set E), u x * fderiv ℝ φ x v ∂μ := by
  have h1 : ∀ x, lineDeriv ℝ φ x v • u x = u x * fderiv ℝ φ x v := fun x => by
    rw [((hφ.1.differentiable (by simp)) x).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
  simp_rw [h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  simp [IsTestOn.fderiv_apply_eq_zero this]

private theorem integral_smul_eq {φ : E → ℝ} (hφ : IsTestOn (Ω : Set E) φ) (w : E → ℝ) :
    ∫ x, φ x • w x ∂μ = ∫ x in (Ω : Set E), w x * φ x ∂μ := by
  simp_rw [smul_eq_mul, mul_comm (φ _)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  simp [image_eq_zero_of_notMem_tsupport this]

/-- **The library's weak derivative is TauCeti's.** -/
theorem hasWeakDerivOn_iff_hasWeakFDerivOn :
    HasWeakDerivOn μ (Ω : Set E) u g ↔ TauCeti.HasWeakFDerivOn μ Ω u g := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  simp_rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  constructor
  · intro h v
    refine ⟨inferInstance, h.1,
      (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1, fun φ => ?_⟩
    have hφ : IsTestOn (Ω : Set E) (φ : E → ℝ) :=
      ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
    rw [integral_lineDeriv_smul_eq hφ, integral_smul_eq hφ]
    exact h.2.2 _ hφ v
  · intro h
    refine ⟨(h 0).2.1, ?_, fun φ hφ v => ?_⟩
    · exact (TauCeti.hasWeakFDerivOn_iff.2 h).locallyIntegrableOn_deriv
    · have := (h v).2.2.2 ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
      change ∫ x, lineDeriv ℝ φ x v • u x ∂μ = -∫ x, φ x • g x v ∂μ at this
      rw [integral_lineDeriv_smul_eq hφ, integral_smul_eq hφ] at this
      exact this

variable {p : ENNReal} [Fact (1 ≤ p)]

/-- An element of `W^{1,p}(Ω)` is a `MemW1pOn` pair: its value and the functional `⟪∇u, ·⟫`. -/
theorem memW1pOn_of_w1p (w : AnalysisBase.Sobolev.W1p μ Ω p) :
    MemW1pOn μ (Ω : Set E) p (TauCeti.W1p.value w : E → ℝ)
      (fun x => innerSL ℝ (TauCeti.W1p.gradient w x)) :=
  ⟨Lp.memLp _, (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient w)),
    hasWeakDerivOn_iff_hasWeakFDerivOn.2 (TauCeti.W1p.hasWeakFDerivOn w)⟩

/-- A pair `(u, g)` with `MemW1pOn` is represented by an element of `W^{1,p}(Ω)`: the value is
`u` and the gradient `G` satisfies `g x = ⟪G x, ·⟫`, both almost everywhere on `Ω`. -/
theorem exists_w1p_of_memW1pOn (h : MemW1pOn μ (Ω : Set E) p u g) :
    ∃ w : AnalysisBase.Sobolev.W1p μ Ω p, (TauCeti.W1p.value w : E → ℝ) =ᵐ[μ.restrict Ω] u ∧
      (fun x => innerSL ℝ (TauCeti.W1p.gradient w x)) =ᵐ[μ.restrict Ω] g := by
  obtain ⟨hu, hg, hw⟩ := h
  let T := InnerProductSpace.toDual ℝ E
  let G : E → E := fun x => T.symm (g x)
  have hGg : ∀ x, innerSL ℝ (G x) = g x := fun x => by
    ext v
    rw [innerSL_apply_apply]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
  have hG : MemLp G p (μ.restrict Ω) := by
    have : LipschitzWith 1 (fun f : StrongDual ℝ E => T.symm f) := by
      simpa using T.symm.isometry.lipschitzWith
    exact this.comp_memLp (by simp) hg
  have hweak : TauCeti.HasWeakFDerivOn μ Ω (⇑(hu.toLp u) : E → ℝ) (fun x => innerSL ℝ (hG.toLp G x))
      := by
    have h1 := hasWeakDerivOn_iff_hasWeakFDerivOn.1 hw
    refine (h1.congr_ae (MemLp.coeFn_toLp hu).symm).congr_ae_deriv ?_
    filter_upwards [MemLp.coeFn_toLp hG] with x hx
    rw [hx, hGg]
  refine ⟨TauCeti.W1p.mk (hu.toLp u) (hG.toLp G) hweak, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    exact MemLp.coeFn_toLp hu
  · rw [TauCeti.W1p.gradient_mk]
    filter_upwards [MemLp.coeFn_toLp hG] with x hx
    rw [hx, hGg]

end AnalysisBase.Sobolev.OpenWeak
