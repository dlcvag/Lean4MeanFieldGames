/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LimitFour
import Papers.GomesUcer2026.LimitVanish
import AnalysisBase.Lp.CaratheodoryComposition
import AnalysisBase.Monotone.PowerMap

/-!
# The Hamiltonian along bounded data (`main.tex` 2085-2090, "by `eq:assH.lower.simple` and
`res:H.upper.simple`")

For momenta and densities bounded by `K`, the composition `z ↦ H(z, p z, m z)` is measurable
(Caratheodory composition for the joint measurability of `Data`), lies in `L^{β′}`, and
`z ↦ D_pH(z, p z, m z)` lies in `L^{α′}`. These are the two integrability statements the paper uses
to pass to the limit in the first two integrals of `variational-ineq-epsi`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Bounds

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- Every parameter section of `H` is measurable. -/
theorem aesm_H_section (v : E d × ℝ≥0) :
    AEStronglyMeasurable (fun z => D.H z v.1 v.2) (cylinderMeasure d T) :=
  AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density
    (H := fun z (v : E d × ℝ≥0) => D.H z v.1 v.2) D.measurable_H
    (by filter_upwards [D.continuous_HG] with z hz; exact hz.1) v

/-- Caratheodory composition for `H`. -/
theorem aesm_H_comp {p : Q d → E d} {m : Q d → ℝ≥0}
    (hp : AEStronglyMeasurable p (cylinderMeasure d T))
    (hm : AEStronglyMeasurable m (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z => D.H z (p z) (m z)) (cylinderMeasure d T) :=
  AnalysisBase.Lp.aestronglyMeasurable_nemytskii
    (H := fun z (v : E d × ℝ≥0) => D.H z v.1 v.2) (aesm_H_section D)
    (by filter_upwards [D.continuous_HG] with z hz; exact hz.1)
    (u := fun z => (p z, m z)) (hp.prodMk hm)

/-- Caratheodory composition for `G`. -/
theorem aesm_G_comp {p : Q d → E d} {m : Q d → ℝ≥0}
    (hp : AEStronglyMeasurable p (cylinderMeasure d T))
    (hm : AEStronglyMeasurable m (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z => D.G z (p z) (m z)) (cylinderMeasure d T) := by
  have hG : ∀ (q : E d) (n : ℝ≥0), AEStronglyMeasurable (fun z => D.G z q n)
      (cylinderMeasure d T) :=
    AnalysisBase.Lp.aestronglyMeasurable_gradient_sections
      (fun q n => aesm_H_section D (q, n)) D.gradient_H
  exact AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean
    (F := fun z (v : E d × ℝ≥0) => D.G z v.1 v.2) (fun v => hG v.1 v.2)
    (by filter_upwards [D.continuous_HG] with z hz; exact hz.2)
    (u := fun z => (p z, m z)) (hp.prodMk hm)

/-- Two-sided growth bound for `H`, the paper's `eq:assH.lower.simple` and
`res:H.upper.simple`. -/
theorem H_abs_le : ∃ C' : ℝ, 0 < C' ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0),
    |D.H z p m| ≤ C' * (‖p‖ ^ α + (m : ℝ) ^ (β - 1) + D.V z) := by
  obtain ⟨C₁, hC₁, hup⟩ := upper_from_gradient (F := E d) D.hα D.hC
  refine ⟨max C₁ D.C, lt_max_of_lt_left hC₁, ?_⟩
  filter_upwards [D.continuous_HG, D.gradient_H, D.growth, D.potential_one]
    with z hcont hgrad hgrowth hV1 p m
  have hMnn : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  have hV0 : 0 ≤ D.V z := by linarith
  have hup' := hup (fun q => D.H z q m) (fun q => D.G z q m) ((m : ℝ) ^ (β - 1)) (D.V z)
    hMnn hV0 (fun q => hgrad q m) (hcont.2.comp (continuous_id.prodMk continuous_const))
    (fun q => by
      have h := (hgrowth q m).2.1
      have e : ((m : ℝ) ^ (β - 1)) ^ ((α - 1) / α) = (m : ℝ) ^ ((α - 1) / α * (β - 1)) := by
        rw [← Real.rpow_mul (NNReal.coe_nonneg m), mul_comm]
      rw [e]
      exact h)
    (hgrowth 0 m).1 p
  have hlow := (hgrowth p m).2.2
  have hn0 : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hk1 : C₁ ≤ max C₁ D.C := le_max_left _ _
  have hk2 : D.C ≤ max C₁ D.C := le_max_right _ _
  have hdivM : 0 ≤ (m : ℝ) ^ (β - 1) / C₁ := div_nonneg hMnn hC₁.le
  have hdivN : 0 ≤ ‖p‖ ^ α / D.C := div_nonneg hn0 D.hC.le
  have hs : 0 ≤ ‖p‖ ^ α + (m : ℝ) ^ (β - 1) + D.V z := by linarith
  have e1 := mul_le_mul_of_nonneg_right hk1 hs
  have e2 := mul_le_mul_of_nonneg_right hk2 hs
  have e3 : D.C * (‖p‖ ^ α + (m : ℝ) ^ (β - 1) + D.V z) ≥
      D.C * ((m : ℝ) ^ (β - 1) + D.V z) := by nlinarith [D.hC]
  have e4 : C₁ * (‖p‖ ^ α + (m : ℝ) ^ (β - 1) + D.V z) ≥ C₁ * (‖p‖ ^ α + D.V z) := by
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Bound on `D_pH`, the paper's `eq:assH.DpH.upper.simple`. -/
theorem G_le_of_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ C'' : ℝ, 0 < C'' ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0), ‖p‖ ≤ K →
      (m : ℝ) ≤ K → ‖D.G z p m‖ ≤ C'' * (1 + D.V z ^ ((α - 1) / α)) := by
  have hα1 := D.hα
  have hβ1 := D.hβ
  have hθ : 0 ≤ (α - 1) / α := div_nonneg (by linarith) (by linarith)
  refine ⟨D.C * (K ^ (α - 1) + K ^ ((α - 1) / α * (β - 1)) + 1), ?_, ?_⟩
  · have := D.hC
    have h1 : 0 < K ^ (α - 1) + K ^ ((α - 1) / α * (β - 1)) + 1 := by
      have := Real.rpow_nonneg hK (α - 1)
      have := Real.rpow_nonneg hK ((α - 1) / α * (β - 1))
      linarith
    positivity
  filter_upwards [D.growth, D.potential_one] with z hgrowth hV1 p m hp hm
  have h := (hgrowth p m).2.1
  have hVp : 0 ≤ D.V z ^ ((α - 1) / α) := Real.rpow_nonneg (by linarith) _
  have e1 : ‖p‖ ^ (α - 1) ≤ K ^ (α - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) hp (by linarith)
  have hθβ : 0 ≤ (α - 1) / α * (β - 1) := mul_nonneg hθ (by linarith)
  have e2 : (m : ℝ) ^ ((α - 1) / α * (β - 1)) ≤ K ^ ((α - 1) / α * (β - 1)) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg m) hm hθβ
  have hk1 := Real.rpow_nonneg hK (α - 1)
  have hk2 := Real.rpow_nonneg hK ((α - 1) / α * (β - 1))
  have hC := D.hC
  calc ‖D.G z p m‖ ≤ D.C * (‖p‖ ^ (α - 1) + (m : ℝ) ^ ((α - 1) / α * (β - 1)) +
        D.V z ^ ((α - 1) / α)) := h
    _ ≤ D.C * ((K ^ (α - 1) + K ^ ((α - 1) / α * (β - 1)) + 1) *
        (1 + D.V z ^ ((α - 1) / α))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        nlinarith
    _ = D.C * (K ^ (α - 1) + K ^ ((α - 1) / α * (β - 1)) + 1) *
        (1 + D.V z ^ ((α - 1) / α)) := by ring

/-- `H` along data bounded by `K` lies in `L^{β′}`. -/
theorem memLp_H_comp {p : Q d → E d} {m : Q d → ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hp : AEStronglyMeasurable p (cylinderMeasure d T))
    (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hpK : ∀ᵐ z ∂cylinderMeasure d T, ‖p z‖ ≤ K)
    (hmK : ∀ᵐ z ∂cylinderMeasure d T, (m z : ℝ) ≤ K) :
    MemLp (fun z => D.H z (p z) (m z)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hb : MemLp (fun z => C' * (K ^ α + K ^ (β - 1)) + C' * D.V z)
      (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (memLp_const _).add (D.potential.const_mul C')
  refine MemLp.mono' hb (aesm_H_comp D hp hm) ?_
  filter_upwards [hH, hpK, hmK] with z hz h1 h2
  rw [Real.norm_eq_abs]
  refine (hz (p z) (m z)).trans ?_
  have e1 : ‖p z‖ ^ α ≤ K ^ α := Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
  have e2 : (m z : ℝ) ^ (β - 1) ≤ K ^ (β - 1) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) h2 (by linarith)
  nlinarith

/-- `D_pH` along data bounded by `K` lies in `L^{α′}`. -/
theorem memLp_G_comp {p : Q d → E d} {m : Q d → ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hp : AEStronglyMeasurable p (cylinderMeasure d T))
    (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hpK : ∀ᵐ z ∂cylinderMeasure d T, ‖p z‖ ≤ K)
    (hmK : ∀ᵐ z ∂cylinderMeasure d T, (m z : ℝ) ≤ K) :
    MemLp (fun z => D.G z (p z) (m z)) (ENNReal.ofReal α.conjExponent)
      (cylinderMeasure d T) := by
  obtain ⟨C'', hC'', hG⟩ := G_le_of_bound D hK
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  set θ : ℝ := (α - 1) / α with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) hα0
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one hα0]; linarith
  have hVm : MemLp (fun z => D.V z ^ θ) (ENNReal.ofReal α.conjExponent) (cylinderMeasure d T) := by
    have h := D.potential.norm_rpow_div (ENNReal.ofReal θ)
    rw [ENNReal.toReal_ofReal hθ0.le] at h
    have h2 : MemLp (fun z => D.V z ^ θ) (ENNReal.ofReal (bp β) / ENNReal.ofReal θ)
        (cylinderMeasure d T) := by
      refine h.ae_eq ?_
      filter_upwards [D.potential_one] with z hz
      rw [Real.norm_of_nonneg (by linarith)]
    refine h2.mono_exponent ?_
    rw [← ENNReal.ofReal_div_of_pos hθ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : bp β / θ = bp β * (α / (α - 1)) := by
      rw [hθdef]; field_simp
    rw [e]
    have : α.conjExponent = α / (α - 1) := rfl
    rw [this]
    exact le_mul_of_one_le_left (div_nonneg hα0.le (by linarith)) (bp_gt_one D.hβ).le
  have hb : MemLp (fun z => C'' + C'' * D.V z ^ θ) (ENNReal.ofReal α.conjExponent)
      (cylinderMeasure d T) := (memLp_const _).add (hVm.const_mul C'')
  refine MemLp.mono' hb (aesm_G_comp D hp hm) ?_
  filter_upwards [hG, hpK, hmK] with z hz h1 h2
  refine (hz (p z) (m z) h1 h2).trans (le_of_eq ?_)
  ring

end Bounds

end

end Papers.GomesUcer2026
