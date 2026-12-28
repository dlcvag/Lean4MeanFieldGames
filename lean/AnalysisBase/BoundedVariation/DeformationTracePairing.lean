/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceCutoffPairing
import AnalysisBase.BoundedVariation.DeformationFunctional

/-! # Linearity and vanishing of the Green pairing

The pairing `Bᵢⱼ(Φ) = strainPairing Ω u ε i j Φ` of a field `u` with symmetric gradient `ε` on
`Ω` is additive in the smooth compactly supported test `Φ` (`strainPairing_add`,
`strainPairing_finsetSum`), vanishes if `tsupport Φ ⊆ Ω` (this is the definition of `ε`), and
vanishes if `Φ = 0` on `Ω` (`strainPairing_eq_zero_of_eqOn_zero`): only the part of `Φ` near
the boundary is seen by the trace.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {Ω : Set (E d)} {u : E d → E d} {ε : Fin d → Fin d → SignedMeasure (E d)}

theorem strainPairing_eq_bdPairing_add (i j : Fin d) (Φ : E d → ℝ) :
    strainPairing Ω u ε i j Φ = bdPairing Ω u i j Φ + ∫ᵛ x, Φ x ∂• ε i j := rfl

/-- The pairing is additive in the test function. -/
theorem strainPairing_add (hε : HasBDDerivative Ω u ε) {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin d) :
    strainPairing Ω u ε i j (fun y => f y + g y) =
      strainPairing Ω u ε i j f + strainPairing Ω u ε i j g := by
  have := isFiniteMeasure_variation_signed (ε i j)
  have hIf : (ε i j).Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hIg : (ε i j).Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  rw [strainPairing_eq_bdPairing_add, strainPairing_eq_bdPairing_add,
    strainPairing_eq_bdPairing_add, bdPairing_add hε.1 hf hfc hg hgc i j]
  have h := VectorMeasure.integral_add (μ := ε i j) (B := ContinuousLinearMap.lsmul ℝ ℝ) hIf hIg
  simp only [Pi.add_apply] at h
  rw [show (∫ᵛ x, (f x + g x) ∂• ε i j) = _ from h]
  ring

/-- The pairing is additive over finite sums of test functions. -/
theorem strainPairing_finsetSum (hε : HasBDDerivative Ω u ε) {ι : Type*} (s : Finset ι)
    {F : ι → E d → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) (hFc : ∀ k, HasCompactSupport (F k))
    (i j : Fin d) :
    (ContDiff ℝ ∞ fun x => ∑ k ∈ s, F k x) ∧ (HasCompactSupport fun x => ∑ k ∈ s, F k x) ∧
      strainPairing Ω u ε i j (fun x => ∑ k ∈ s, F k x) =
        ∑ k ∈ s, strainPairing Ω u ε i j (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : HasCompactSupport (fun _ : E d => (0 : ℝ)) :=
      HasCompactSupport.intro isCompact_empty fun _ _ => rfl
    refine ⟨contDiff_const, by simpa using hz, ?_⟩
    simp only [Finset.sum_empty]
    have := strainPairing_add hε (contDiff_const (c := (0 : ℝ))) hz
      (contDiff_const (c := (0 : ℝ))) hz i j
    simp only [add_zero] at this
    linarith
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.sum_insert ha]
      exact (hF a).add h1
    · simp only [Finset.sum_insert ha]
      exact (hFc a).add h2
    · simp only [Finset.sum_insert ha]
      rw [strainPairing_add hε (hF a) (hFc a) h1 h2 i j, h3]

/-- The pairing with a test supported in `Ω` is zero: this is the definition of `ε`. -/
theorem strainPairing_eq_zero_of_tsupport_subset (hε : HasBDDerivative Ω u ε) {Φ : E d → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (hΦΩ : tsupport Φ ⊆ Ω) (i j : Fin d) :
    strainPairing Ω u ε i j Φ = 0 := by
  have h := (hε.2.2.2.2 ⟨Φ, hΦ, hΦc, hΦΩ⟩ i j).2
  unfold strainPairing
  simp only at h
  linarith

/-- The pairing with a test vanishing on `Ω` is zero. -/
theorem strainPairing_eq_zero_of_eqOn_zero (hΩ : IsOpen Ω) (hε : HasBDDerivative Ω u ε)
    {Ψ : E d → ℝ} (h0 : ∀ x ∈ Ω, Ψ x = 0) (i j : Fin d) :
    strainPairing Ω u ε i j Ψ = 0 := by
  have hder : ∀ k : Fin d, ∀ x ∈ Ω, coordDeriv Ψ k x = 0 := fun k x hx => by
    have hev : Ψ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) h0
    unfold coordDeriv
    rw [hev.fderiv_eq]
    simp
  have h1 : (∫ x in Ω, (u x i * coordDeriv Ψ j x + u x j * coordDeriv Ψ i x) / 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [hder j x hx, hder i x hx]
  have h2 : (∫ᵛ x, Ψ x ∂• ε i j) = 0 := by
    have hae : Ψ =ᵐ[(ε i j).variation] fun _ => (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) (hε.2.2.2.1 i j)
      by_contra hxΩ
      exact hx (h0 x (not_not.1 hxΩ))
    rw [VectorMeasure.integral_congr_ae hae]
    simp
  unfold strainPairing
  rw [h1, h2]
  simp

end

end AnalysisBase.BoundedVariation
