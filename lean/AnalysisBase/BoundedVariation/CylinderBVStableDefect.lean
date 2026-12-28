/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderEndpointDefect
import AnalysisBase.BoundedVariation.CylinderCompactness

/-!
# Endpoint defects with varying terminal traces

`endpoint_defect_limit_var` is `endpoint_defect_limit` (`CylinderEndpointDefect`) for a sequence
whose averaged terminal traces `bn n` are not all equal but converge in `L¹` to `β`. The limit
functional is `endpointDefect T σ A β b a₀`. The proof is that of `endpoint_defect_limit`: the case
of a `C¹` test by the two time Green formulas, then uniform approximation.

No new definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section LimitVar

variable {d : ℕ} {T : ℝ}

/-- **Endpoint defects in the weak limit, with varying terminal traces.** The terminal traces
`bn n` of `u n` converge in `L¹` to `β`. -/
theorem endpoint_defect_limit_var
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d))) (a : ℕ → UnitAddTorus (Fin d) → ℝ)
    (bn : ℕ → UnitAddTorus (Fin d) → ℝ) (β : UnitAddTorus (Fin d) → ℝ)
    (v : ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) (a₀ b : UnitAddTorus (Fin d) → ℝ)
    (A : SignedMeasure (UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n))
    (htr : ∀ n, HasTimeTraces T (u n) (a n) (bn n))
    (hv : HasAnisotropicBV T v h σ) (hvtr : HasTimeTraces T v a₀ b)
    (hL1 : Tendsto (fun n => ∫ z, |u n z - v z| ∂cylinderMeasure d T) atTop (𝓝 0))
    (hA : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * a n x ∂torusMeasure d) atTop (𝓝 (∫ᵛ x, ψ x ∂•A)))
    (hβ : Integrable β (torusMeasure d))
    (hbL1 : Tendsto (fun n => ∫ x, |bn n x - β x| ∂torusMeasure d) atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ n, ((τ n).variation univ).toReal +
      (∫ x, |a n x| ∂torusMeasure d) ≤ C)
    (ρ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (hρ : ContinuousOn ρ (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))) :
    (∀ n, (τ n).Integrable ρ) ∧ σ.Integrable ρ ∧ A.Integrable (fun x => ρ (0, x)) ∧
      Tendsto (fun n => ∫ᵛ z, ρ z ∂•τ n) atTop
        (𝓝 ((∫ᵛ z, ρ z ∂•σ) + (∫ x, ρ (T, x) * (β x - b x) ∂torusMeasure d) +
          (∫ x, ρ (0, x) * a₀ x ∂torusMeasure d) - ∫ᵛ x, ρ (0, x) ∂•A)) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨hT, huv, -, hσ, hσtime, -⟩ := hv
  have hdata : ∀ n, Integrable (u n) (cylinderMeasure d T) ∧
      (τ n).variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0 ∧
      TimeIdentity d T (u n) (τ n) := fun n => by
    obtain ⟨-, h2, -, h3, h4, -⟩ := hBV n
    exact ⟨h2, h3, h4⟩
  have hbTint := hβ
  have hvtr2 := hvtr
  obtain ⟨-, -, ha₀, hb, -, -⟩ := hvtr2
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hAint : A.Integrable (fun x => ρ (0, x)) := by
    obtain ⟨M, hM⟩ := exists_bound_face hρ h00
    exact integrable_of_bounded_signed A (continuous_face hρ h00).measurable.aestronglyMeasurable
      (M := M) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  refine ⟨fun n => signed_integrable_continuousOn (hdata n).2.1 hρ,
    signed_integrable_continuousOn hσ hρ, hAint, ?_⟩
  -- the case of a test function
  have hC1 : ∀ φ : C1PeriodicTest d, Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•τ n) atTop
      (𝓝 (endpointDefect T σ A β b a₀ φ.toCylinder)) := by
    intro φ
    have hgn := fun n => time_green hT (hdata n).1 (hdata n).2.1 (hdata n).2.2 (htr n) φ
    obtain ⟨-, hvφt, hbvφ, ha₀φ, hgv⟩ := time_green hT huv hσ hσtime hvtr φ
    obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
    have h1 : Tendsto (fun n => ∫ z, u n z * φ.timeDeriv z ∂cylinderMeasure d T) atTop
        (𝓝 (∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hL1.const_mul C')
      show ‖(∫ z, u n z * φ.timeDeriv z ∂cylinderMeasure d T) -
        ∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T‖ ≤
        C' * ∫ z, |u n z - v z| ∂cylinderMeasure d T
      rw [← integral_sub (hgn n).2.1 hvφt, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (((hdata n).1.sub huv).abs.const_mul C')
        ?_
      filter_upwards [hC'] with z hz
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at hz
      calc |u n z - v z| * |φ.timeDeriv z| ≤ |u n z - v z| * C' :=
            mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        _ = C' * |u n z - v z| := mul_comm _ _
    have h2 : Tendsto (fun n => ∫ x, a n x * φ.toCylinder (0, x) ∂torusMeasure d) atTop
        (𝓝 (∫ᵛ x, φ.toCylinder (0, x) ∂•A)) := by
      have hcont : Continuous (fun x : UnitAddTorus (Fin d) => φ.toCylinder (0, x)) :=
        (continuous_toCylinder φ).comp (continuous_const.prodMk continuous_id)
      have := hA ⟨fun x => φ.toCylinder (0, x), hcont⟩
      simpa [mul_comm] using this
    have hbTφ : Integrable (fun x => β x * φ.toCylinder (T, x)) (torusMeasure d) := by
      obtain ⟨M, hM⟩ := exists_bound_face (ρ := φ.toCylinder) (continuous_toCylinder φ).continuousOn
        (t := T) ⟨hT.le, le_rfl⟩
      exact hβ.mul_bdd (continuous_face (continuous_toCylinder φ).continuousOn
        ⟨hT.le, le_rfl⟩).measurable.aestronglyMeasurable (c := M)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
    have h3 : Tendsto (fun n => ∫ x, bn n x * φ.toCylinder (T, x) ∂torusMeasure d) atTop
        (𝓝 (∫ x, β x * φ.toCylinder (T, x) ∂torusMeasure d)) := by
      obtain ⟨M, hM⟩ := exists_bound_face (ρ := φ.toCylinder) (continuous_toCylinder φ).continuousOn
        (t := T) ⟨hT.le, le_rfl⟩
      exact tendsto_integral_mul_of_L1 (fun n => (htr n).2.2.2.1) hβ
        (continuous_face (continuous_toCylinder φ).continuousOn
          ⟨hT.le, le_rfl⟩).measurable.aestronglyMeasurable (M := M)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x) hbL1
    have hlim := (h3.sub h2).sub h1
    have heq : endpointDefect T σ A β b a₀ φ.toCylinder =
        (∫ x, β x * φ.toCylinder (T, x) ∂torusMeasure d) -
          (∫ᵛ x, φ.toCylinder (0, x) ∂•A) -
          (∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T) := by
      unfold endpointDefect
      have e1 : (∫ x, φ.toCylinder (T, x) * (β x - b x) ∂torusMeasure d) =
          (∫ x, β x * φ.toCylinder (T, x) ∂torusMeasure d) -
            ∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d := by
        rw [← integral_sub hbTφ hbvφ]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      have e2 : (∫ x, φ.toCylinder (0, x) * a₀ x ∂torusMeasure d) =
          ∫ x, a₀ x * φ.toCylinder (0, x) ∂torusMeasure d := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      rw [e1, e2]
      linarith [hgv]
    rw [heq]
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    have := (hgn n).2.2.2.2
    simp only
    linarith
  -- uniform approximation
  rw [Metric.tendsto_atTop]
  intro η hη
  set Λ : ℝ := (σ.variation univ).toReal + (∫ x, |β x - b x| ∂torusMeasure d) +
    (∫ x, |a₀ x| ∂torusMeasure d) + (A.variation univ).toReal with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have h1 : 0 ≤ ∫ x, |β x - b x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have h2 : 0 ≤ ∫ x, |a₀ x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have := ENNReal.toReal_nonneg (a := σ.variation univ)
    have := ENNReal.toReal_nonneg (a := A.variation univ)
    linarith
  set K : ℝ := max C 0 + Λ + 1 with hK
  have hK0 : 0 < K := by have := le_max_right C 0; linarith
  set η' : ℝ := η / (3 * K) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'K : ∀ X : ℝ, 0 ≤ X → X ≤ K → η' * X ≤ η / 3 := by
    intro X hX0 hXK
    calc η' * X ≤ η' * K := mul_le_mul_of_nonneg_left hXK hη'0.le
      _ = η / 3 := by rw [hη']; field_simp
  obtain ⟨φ, hφ⟩ := AnalysisBase.Sobolev.CylinderPositivity.exists_c1Test_uniform_approx hρ hη'0
  have hφc : ContinuousOn φ.toCylinder (Icc 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    (continuous_toCylinder φ).continuousOn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hC1 φ) (η / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := abs_integral_sub_le (hdata n).2.1 hρ hφc hφ
  have e3 := endpointDefect_sub_le hT (σ := σ) (A := A) (bT := β) (b := b) (a₀ := a₀) hσ hbTint
    hb ha₀ hρ hφc hφ
  have e2 := hN n hn
  rw [Real.dist_eq] at e2 ⊢
  have hτC : ((τ n).variation univ).toReal ≤ K := by
    have := hC n
    have h1 : 0 ≤ ∫ x, |a n x| ∂torusMeasure d := integral_nonneg fun x => abs_nonneg _
    have := le_max_left C 0
    linarith
  have hτ0 : 0 ≤ ((τ n).variation univ).toReal := ENNReal.toReal_nonneg
  have b1 := hη'K _ hτ0 hτC
  have b3 := hη'K Λ hΛ0 (by linarith [le_max_right C 0])
  have t1 : |(∫ᵛ z, φ.toCylinder z ∂•τ n) - ∫ᵛ z, ρ z ∂•τ n| ≤ η / 3 := e1.trans b1
  have t3 : |endpointDefect T σ A β b a₀ φ.toCylinder - endpointDefect T σ A β b a₀ ρ| ≤ η / 3 :=
    e3.trans b3
  obtain ⟨t1a, t1b⟩ := abs_le.mp t1
  obtain ⟨t3a, t3b⟩ := abs_le.mp t3
  obtain ⟨e2a, e2b⟩ := abs_lt.mp e2
  change |(∫ᵛ z, ρ z ∂•τ n) - endpointDefect T σ A β b a₀ ρ| < η
  rw [abs_lt]
  constructor <;> linarith

end LimitVar

end

end AnalysisBase.BoundedVariation
