/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceBdTrace
import AnalysisBase.BoundedVariation.DeformationTraceC1Approx

/-! # The Gauss–Green formula for `C¹` test functions

The Gauss–Green formula of `IsBoundaryTrace` is stated for smooth tests. Both sides are
continuous for the `C¹` norm of the test (the left side because `u` is integrable and `ε` finite,
the right side because the trace is integrable), so the formula extends to every `C¹` function
with compact support by mollification (`exists_smooth_approx_C1`).

* `IsBoundaryTrace.green_C1`: the formula for `C¹` tests.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

theorem eq_zero_of_forall_abs_le {x A : ℝ} (hA : 0 ≤ A) (h : ∀ δ : ℝ, 0 < δ → |x| ≤ δ * A) :
    x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.2 hx
  have := h (|x| / (2 * (A + 1))) (by positivity)
  have h2 : |x| / (2 * (A + 1)) * A < |x| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The Gauss–Green formula for `C¹` tests.** -/
theorem IsBoundaryTrace.green_C1 {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} {Γ : E (n + 1) → E (n + 1)}
    (hε : HasBDDerivative Ω u ε) (h : IsBoundaryTrace Ω u ε Γ)
    {ν : E (n + 1) → E (n + 1)} (hν : IsOuterUnitNormal Ω ν) {Φ : E (n + 1) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦc : HasCompactSupport Φ) (i j : Fin (n + 1)) :
    strainPairing Ω u ε i j Φ =
      ∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω := by
  have hfin := Sobolev.isFiniteMeasure_boundaryMeasure hΩ hb hL
  set σ := Sobolev.boundaryMeasure Ω with hσ
  have hεfin := isFiniteMeasure_variation_signed (ε i j)
  set A₁ : ℝ := (∫ x in Ω, ‖u x‖) + ((ε i j).variation univ).toReal with hA₁
  set A₂ : ℝ := ∫ x, ‖Γ x‖ ∂σ with hA₂
  have hA₁0 : 0 ≤ A₁ := add_nonneg (setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _)
    ENNReal.toReal_nonneg
  have hA₂0 : 0 ≤ A₂ := integral_nonneg fun _ => norm_nonneg _
  have key : ∀ δ : ℝ, 0 < δ → |strainPairing Ω u ε i j Φ - ∫ x, Φ x * ((Γ x i * ν x j +
      Γ x j * ν x i) / 2) ∂σ| ≤ δ * (A₁ + A₂) := by
    intro δ hδ
    obtain ⟨Ψ, hΨ, hΨc, hΨ0, hΨ1⟩ := exists_smooth_approx_C1 hΦ hΦc hδ
    have hΨ1' : ContDiff ℝ 1 Ψ := hΨ.of_le (by simp)
    have hgreen := h.2.2 hν hΨ hΨc i j
    -- the left side
    have hLd : |strainPairing Ω u ε i j Φ - strainPairing Ω u ε i j Ψ| ≤ δ * A₁ := by
      unfold strainPairing
      have i1 := integrable_bdPairing_term hε.1 hΦ hΦc i j
      have i2 := integrable_bdPairing_term hε.1 hΨ1' hΨc i j
      have hIΦ : (ε i j).Integrable Φ := hΦ.continuous.integrable_of_hasCompactSupport hΦc
      have hIΨ : (ε i j).Integrable Ψ := hΨ.continuous.integrable_of_hasCompactSupport hΨc
      have e1 : (∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) -
          (∫ x in Ω, (u x i * coordDeriv Ψ j x + u x j * coordDeriv Ψ i x) / 2) =
          ∫ x in Ω, ((u x i * (coordDeriv Φ j x - coordDeriv Ψ j x) +
            u x j * (coordDeriv Φ i x - coordDeriv Ψ i x)) / 2) := by
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        ring
      have b1 : |∫ x in Ω, ((u x i * (coordDeriv Φ j x - coordDeriv Ψ j x) +
            u x j * (coordDeriv Φ i x - coordDeriv Ψ i x)) / 2)| ≤ δ * ∫ x in Ω, ‖u x‖ := by
        rw [← Real.norm_eq_abs]
        have := norm_integral_le_of_norm_le (μ := volume.restrict Ω)
          (f := fun x => (u x i * (coordDeriv Φ j x - coordDeriv Ψ j x) +
            u x j * (coordDeriv Φ i x - coordDeriv Ψ i x)) / 2)
          (g := fun x => δ * ‖u x‖) (hε.1.norm.const_mul δ) (ae_of_all _ fun x => ?_)
        · rwa [integral_const_mul] at this
        · have hui : |u x i| ≤ ‖u x‖ := by simpa using PiLp.norm_apply_le (u x) i
          have huj : |u x j| ≤ ‖u x‖ := by simpa using PiLp.norm_apply_le (u x) j
          have hd1 : |coordDeriv Φ j x - coordDeriv Ψ j x| ≤ δ := by
            rw [abs_sub_comm]; exact hΨ1 j x
          have hd2 : |coordDeriv Φ i x - coordDeriv Ψ i x| ≤ δ := by
            rw [abs_sub_comm]; exact hΨ1 i x
          rw [Real.norm_eq_abs, abs_div, abs_two, div_le_iff₀ two_pos]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          nlinarith [mul_le_mul hui hd1 (abs_nonneg _) (norm_nonneg _),
            mul_le_mul huj hd2 (abs_nonneg _) (norm_nonneg _)]
      have e2 : (∫ᵛ x, Φ x ∂• ε i j) - (∫ᵛ x, Ψ x ∂• ε i j) =
          ∫ᵛ x, (Φ x - Ψ x) ∂• ε i j := by
        have := VectorMeasure.integral_sub (μ := ε i j) (B := ContinuousLinearMap.lsmul ℝ ℝ)
          hIΦ hIΨ
        exact this.symm
      have b2 : |∫ᵛ x, (Φ x - Ψ x) ∂• ε i j| ≤ δ * ((ε i j).variation univ).toReal := by
        rw [← Real.norm_eq_abs]
        have := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ε i j)
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
          (f := fun x => Φ x - Ψ x) (C := δ)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_sub_comm]; exact hΨ0 x)
        refine this.trans ?_
        have hB1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_lsmul_le
        calc δ * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
              (VectorMeasure.variation (ε i j)).real univ ≤
              δ * 1 * (VectorMeasure.variation (ε i j)).real univ := by
              gcongr
          _ = δ * ((ε i j).variation univ).toReal := by simp [Measure.real]
      calc |(∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) +
            (∫ᵛ x, Φ x ∂• ε i j) - ((∫ x in Ω, (u x i * coordDeriv Ψ j x +
            u x j * coordDeriv Ψ i x) / 2) + ∫ᵛ x, Ψ x ∂• ε i j)|
          = |((∫ x in Ω, (u x i * coordDeriv Φ j x + u x j * coordDeriv Φ i x) / 2) -
              (∫ x in Ω, (u x i * coordDeriv Ψ j x + u x j * coordDeriv Ψ i x) / 2)) +
            ((∫ᵛ x, Φ x ∂• ε i j) - ∫ᵛ x, Ψ x ∂• ε i j)| := by ring_nf
        _ ≤ δ * A₁ := by
            rw [e1, e2]
            refine (abs_add_le _ _).trans ?_
            rw [hA₁, mul_add]
            exact add_le_add b1 b2
    -- the right side
    obtain ⟨BΦ, hBΦ⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
    obtain ⟨BΨ, hBΨ⟩ := hΨ.continuous.norm.bounded_above_of_compact_support hΨc.norm
    have hBΦ' : ∀ x, ‖Φ x‖ ≤ BΦ := fun x => by simpa using hBΦ x
    have hBΨ' : ∀ x, ‖Ψ x‖ ≤ BΨ := fun x => by simpa using hBΨ x
    have j1 := integrable_boundary_pairing h.1 h.2.1 hν.1 hν.2.1 hΦ.continuous hBΦ' i j
    have j2 := integrable_boundary_pairing h.1 h.2.1 hν.1 hν.2.1 hΨ.continuous hBΨ' i j
    have hRd : |(∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ) -
        ∫ x, Ψ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ| ≤ δ * A₂ := by
      rw [← integral_sub j1 j2, ← Real.norm_eq_abs]
      have := norm_integral_le_of_norm_le (μ := σ)
        (f := fun x => Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) -
          Ψ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2))
        (g := fun x => δ * ‖Γ x‖) (h.2.1.norm.const_mul δ) ?_
      · rwa [integral_const_mul] at this
      · filter_upwards [hν.2.1] with x hx
        have hgi : |Γ x i| ≤ ‖Γ x‖ := by simpa using PiLp.norm_apply_le (Γ x) i
        have hgj : |Γ x j| ≤ ‖Γ x‖ := by simpa using PiLp.norm_apply_le (Γ x) j
        have hνi : |ν x i| ≤ 1 := by simpa [hx] using PiLp.norm_apply_le (ν x) i
        have hνj : |ν x j| ≤ 1 := by simpa [hx] using PiLp.norm_apply_le (ν x) j
        have h1 : |(Γ x i * ν x j + Γ x j * ν x i) / 2| ≤ ‖Γ x‖ := by
          rw [abs_div, abs_two, div_le_iff₀ two_pos]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          nlinarith [mul_le_mul hgi hνj (abs_nonneg _) (norm_nonneg _),
            mul_le_mul hgj hνi (abs_nonneg _) (norm_nonneg _)]
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
        exact mul_le_mul (hΨ0 x) h1 (abs_nonneg _) hδ.le
    have hgreen' : strainPairing Ω u ε i j Ψ =
        ∫ x, Ψ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ := hgreen
    calc |strainPairing Ω u ε i j Φ - ∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ|
        = |(strainPairing Ω u ε i j Φ - strainPairing Ω u ε i j Ψ) -
            ((∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ) -
              ∫ x, Ψ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2) ∂σ)| := by
          rw [hgreen']; ring_nf
      _ ≤ δ * A₁ + δ * A₂ := (abs_sub _ _).trans (add_le_add hLd hRd)
      _ = δ * (A₁ + A₂) := by ring
  have := eq_zero_of_forall_abs_le (add_nonneg hA₁0 hA₂0) key
  linarith

end

end AnalysisBase.BoundedVariation
