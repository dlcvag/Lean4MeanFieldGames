/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceMain

/-! # Linearity of the trace

Sums and multiples of fields with a symmetric gradient have one (`HasBDDerivative.add`,
`HasBDDerivative.smul`), the Gauss–Green pairing is linear in `(u, ε)`, and so the boundary
trace is linear (`IsBoundaryTrace.add`, `IsBoundaryTrace.smul`). By uniqueness the trace operator
is linear almost everywhere (`bdTrace_add`, `bdTrace_smul`, `bdTrace_sub`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Algebra

variable {d : ℕ} {Ω : Set (E d)} {u v : E d → E d} {ε ε' : Fin d → Fin d → SignedMeasure (E d)}

/-- Sums of fields with a symmetric gradient have one. -/
theorem HasBDDerivative.add (h : HasBDDerivative Ω u ε) (h' : HasBDDerivative Ω v ε') :
    HasBDDerivative Ω (fun x => u x + v x) (fun i j => ε i j + ε' i j) := by
  refine ⟨h.1.add h'.1, fun i j => by simp only [h.2.1 i j, h'.2.1 i j], fun i j => ?_,
    fun i j => ?_, fun φ i j => ?_⟩
  · have := isFiniteMeasure_variation_signed (ε i j + ε' i j)
    exact measure_lt_top _ _
  · refine le_antisymm ?_ bot_le
    refine (Measure.le_iff'.1 VectorMeasure.variation_add_le Ωᶜ).trans ?_
    rw [Measure.add_apply, h.2.2.2.1 i j, h'.2.2.2.1 i j]
    simp
  · obtain ⟨hI1, hE1⟩ := h.2.2.2.2 φ i j
    obtain ⟨hI2, hE2⟩ := h'.2.2.2.2 φ i j
    refine ⟨hI1.add_vectorMeasure hI2, ?_⟩
    have hφ1 : ContDiff ℝ 1 φ.val := φ.smooth.of_le (by simp)
    have i1 := integrable_bdPairing_term h.1 hφ1 φ.compact i j
    have i2 := integrable_bdPairing_term h'.1 hφ1 φ.compact i j
    have e : (∫ x in Ω, ((u x + v x) i * coordDeriv φ.val j x +
        (u x + v x) j * coordDeriv φ.val i x) / 2) =
        (∫ x in Ω, (u x i * coordDeriv φ.val j x + u x j * coordDeriv φ.val i x) / 2) +
          ∫ x in Ω, (v x i * coordDeriv φ.val j x + v x j * coordDeriv φ.val i x) / 2 := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [PiLp.add_apply]
      ring
    rw [VectorMeasure.integral_add_vectorMeasure hI1 hI2]
    rw [e, hE1, hE2]
    ring

/-- Multiples of fields with a symmetric gradient have one. -/
theorem HasBDDerivative.smul (c : ℝ) (h : HasBDDerivative Ω u ε) :
    HasBDDerivative Ω (fun x => c • u x) (fun i j => c • ε i j) := by
  refine ⟨h.1.smul c, fun i j => by simp only [h.2.1 i j], fun i j => ?_, fun i j => ?_,
    fun φ i j => ?_⟩
  · have := isFiniteMeasure_variation_signed (c • ε i j)
    exact measure_lt_top _ _
  · rw [VectorMeasure.variation_smul, Measure.smul_apply, h.2.2.2.1 i j]
    simp
  · obtain ⟨hI1, hE1⟩ := h.2.2.2.2 φ i j
    refine ⟨hI1.smul_vectorMeasure c, ?_⟩
    rw [VectorMeasure.integral_smul_vectorMeasure]
    have e : (∫ x in Ω, ((c • u x) i * coordDeriv φ.val j x +
        (c • u x) j * coordDeriv φ.val i x) / 2) =
        c * ∫ x in Ω, (u x i * coordDeriv φ.val j x + u x j * coordDeriv φ.val i x) / 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e, hE1]
    simp only [smul_eq_mul]
    ring

/-- The pairing is additive in the field. -/
theorem strainPairing_fields_add (h : HasBDDerivative Ω u ε) (h' : HasBDDerivative Ω v ε')
    {Φ : E d → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (i j : Fin d) :
    strainPairing Ω (fun x => u x + v x) (fun i j => ε i j + ε' i j) i j Φ =
      strainPairing Ω u ε i j Φ + strainPairing Ω v ε' i j Φ := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  have i1 := integrable_bdPairing_term h.1 hΦ1 hΦc i j
  have i2 := integrable_bdPairing_term h'.1 hΦ1 hΦc i j
  have hI1 : (ε i j).Integrable Φ := by
    have := isFiniteMeasure_variation_signed (ε i j)
    exact hΦ.continuous.integrable_of_hasCompactSupport hΦc
  have hI2 : (ε' i j).Integrable Φ := by
    have := isFiniteMeasure_variation_signed (ε' i j)
    exact hΦ.continuous.integrable_of_hasCompactSupport hΦc
  unfold strainPairing
  have e : (∫ x in Ω, ((u x + v x) i * coordDeriv Φ j x +
      (u x + v x) j * coordDeriv Φ i x) / 2) =
      (∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) +
        ∫ x in Ω, (v x i * coordDeriv Φ j x + v x j * coordDeriv Φ i x) / 2 := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.add_apply]
    ring
  rw [e, VectorMeasure.integral_add_vectorMeasure hI1 hI2]
  ring

/-- The pairing is homogeneous in the field. -/
theorem strainPairing_fields_smul (c : ℝ) {Φ : E d → ℝ} (i j : Fin d) :
    strainPairing Ω (fun x => c • u x) (fun i j => c • ε i j) i j Φ =
      c * strainPairing Ω u ε i j Φ := by
  unfold strainPairing
  have e : (∫ x in Ω, ((c • u x) i * coordDeriv Φ j x +
      (c • u x) j * coordDeriv Φ i x) / 2) =
      c * ∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e, VectorMeasure.integral_smul_vectorMeasure]
  simp only [smul_eq_mul]
  ring

end Algebra

section Trace

variable {n : ℕ} {Ω : Set (E (n + 1))} {u v : E (n + 1) → E (n + 1)}
  {ε ε' : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}
  {Γ Γ' : E (n + 1) → E (n + 1)}

/-- The sum of boundary traces is a boundary trace of the sum. -/
theorem IsBoundaryTrace.add (h : HasBDDerivative Ω u ε) (h' : HasBDDerivative Ω v ε')
    (hΓ : IsBoundaryTrace Ω u ε Γ) (hΓ' : IsBoundaryTrace Ω v ε' Γ') :
    IsBoundaryTrace Ω (fun x => u x + v x) (fun i j => ε i j + ε' i j) (fun x => Γ x + Γ' x) := by
  refine ⟨hΓ.1.add hΓ'.1, hΓ.2.1.add hΓ'.2.1, fun {ν} hν Φ hΦ hΦc i j => ?_⟩
  obtain ⟨BΦ, hBΦ⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
  have hBΦ' : ∀ x, ‖Φ x‖ ≤ BΦ := fun x => by simpa using hBΦ x
  have i1 := integrable_boundary_pairing hΓ.1 hΓ.2.1 hν.1 hν.2.1 hΦ.continuous hBΦ' i j
  have i2 := integrable_boundary_pairing hΓ'.1 hΓ'.2.1 hν.1 hν.2.1 hΦ.continuous hBΦ' i j
  rw [strainPairing_fields_add h h' hΦ hΦc i j, hΓ.2.2 hν hΦ hΦc i j, hΓ'.2.2 hν hΦ hΦc i j,
    ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.add_apply]
  ring

/-- Multiples of boundary traces are boundary traces of multiples. -/
theorem IsBoundaryTrace.smul (c : ℝ) (hΓ : IsBoundaryTrace Ω u ε Γ) :
    IsBoundaryTrace Ω (fun x => c • u x) (fun i j => c • ε i j) (fun x => c • Γ x) := by
  refine ⟨hΓ.1.const_smul c, hΓ.2.1.smul c, fun {ν} hν Φ hΦ hΦc i j => ?_⟩
  rw [strainPairing_fields_smul, hΓ.2.2 hν hΦ hΦc i j, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

variable (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)

include hΩ hb hL in
/-- **The trace is additive** almost everywhere. -/
theorem bdTrace_add (hu : MemBD Ω u) (hv : MemBD Ω v) :
    bdTrace Ω (fun x => u x + v x) =ᵐ[Sobolev.boundaryMeasure Ω]
      fun x => bdTrace Ω u x + bdTrace Ω v x := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  obtain ⟨ε', hε'⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hv
  exact IsBoundaryTrace.ae_eq hΩ hb hL (bdTrace_spec hΩ hb hL (hε.add hε'))
    (IsBoundaryTrace.add hε hε' (bdTrace_spec hΩ hb hL hε) (bdTrace_spec hΩ hb hL hε'))

include hΩ hb hL in
/-- **The trace is homogeneous** almost everywhere. -/
theorem bdTrace_smul (c : ℝ) (hu : MemBD Ω u) :
    bdTrace Ω (fun x => c • u x) =ᵐ[Sobolev.boundaryMeasure Ω] fun x => c • bdTrace Ω u x := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  exact IsBoundaryTrace.ae_eq hΩ hb hL (bdTrace_spec hΩ hb hL (hε.smul c))
    ((bdTrace_spec hΩ hb hL hε).smul c)

include hΩ hb hL in
/-- **The trace is compatible with differences** almost everywhere. -/
theorem bdTrace_sub (hu : MemBD Ω u) (hv : MemBD Ω v) :
    bdTrace Ω (fun x => u x - v x) =ᵐ[Sobolev.boundaryMeasure Ω]
      fun x => bdTrace Ω u x - bdTrace Ω v x := by
  obtain ⟨ε', hε'⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hv
  have hneg : MemBD Ω (fun x => (-1 : ℝ) • v x) := memBD_of_hasBDDerivative (hε'.smul (-1))
  have h1 := bdTrace_add hΩ hb hL hu hneg
  have h2 := bdTrace_smul hΩ hb hL (-1) hv
  have e : (fun x => u x - v x) = fun x => u x + (-1 : ℝ) • v x := by
    funext x; simp [sub_eq_add_neg]
  rw [e]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  simp [sub_eq_add_neg]

end Trace

end

end AnalysisBase.BoundedVariation
