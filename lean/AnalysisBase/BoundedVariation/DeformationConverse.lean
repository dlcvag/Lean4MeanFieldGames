/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationBasic

/-! # A representing family of measures bounds the total deformation

If the symmetric gradient of `u` on `Ω` is represented by a symmetric family `ε` of finite signed
measures, then `|ε(u)|(Ω) ≤ ∑ᵢⱼ |εᵢⱼ|(ℝ^d)`: a symmetric unit tensor field pairs with `u` as
`-∑ᵢⱼ ∫ Φᵢⱼ dεᵢⱼ`, and `|Φᵢⱼ| ≤ 1`.

* `deformationVariation_le_mass`: the bound.
* `memBD_of_hasBDDerivative`: a field with a representing family has bounded deformation.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A symmetrized sum of integrals equals the sum itself. -/
private theorem sum_sym_half (A : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, (A i j + A j i) / 2 = ∑ i, ∑ j, A i j := by
  have hc : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hc]
  ring

/-- **The total deformation is at most the mass of a representing family.** -/
theorem deformationVariation_le_mass {Ω : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (h : HasBDDerivative Ω u ε) :
    deformationVariation Ω u ≤ ∑ i, ∑ j, (ε i j).variation univ := by
  obtain ⟨hint, -, hfin, -, htest⟩ := h
  apply iSup_le
  intro Φ
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => (hfin i j).ne)]
  simp_rw [ENNReal.toReal_sum (fun j _ => (hfin _ j).ne)]
  rw [integral_pairing_eq_sum hint Φ]
  let A : Fin d → Fin d → ℝ := fun i j => ∫ x in Ω, u x i * coordDeriv (Φ.val i j) j x
  have hB (i j : Fin d) : (∫ x in Ω, (u x i * coordDeriv (Φ.test i j).val j x +
      u x j * coordDeriv (Φ.test i j).val i x) / 2) = (A i j + A j i) / 2 := by
    have e : coordDeriv (Φ.test i j).val i = coordDeriv (Φ.val j i) i := by
      change coordDeriv (Φ.val i j) i = _
      rw [Φ.symm i j]
    have e1 : coordDeriv (Φ.test i j).val j = coordDeriv (Φ.val i j) j := rfl
    rw [e, e1, integral_div, integral_add (integrable_pairing_term hint Φ i j)
      (integrable_pairing_term hint Φ j i)]
  have hsum : ∑ i, ∑ j, A i j = ∑ i, ∑ j, (A i j + A j i) / 2 := (sum_sym_half A).symm
  change ∑ i, ∑ j, A i j ≤ _
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 := (htest (Φ.test i j) i j).2
  have h2 : ‖∫ᵛ x, (Φ.test i j).val x ∂• ε i j‖ ≤ ((ε i j).variation univ).toReal := by
    let : IsFiniteMeasure (ε i j).variation := ⟨hfin i j⟩
    have := VectorMeasure.norm_integral_le_of_norm_le_const
      (μ := ε i j) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (f := (Φ.test i j).val) (C := 1)
      (Eventually.of_forall fun x => by
        change ‖Φ.val i j x‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact Φ.abs_le_one i j x)
    refine this.trans ?_
    have hB1 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    simpa only [one_mul, Measure.real] using mul_le_mul_of_nonneg_right hB1 ENNReal.toReal_nonneg
  rw [← hB i j, h1]
  calc
    -(∫ᵛ x, (Φ.test i j).val x ∂• ε i j) ≤ ‖∫ᵛ x, (Φ.test i j).val x ∂• ε i j‖ :=
      (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ ((ε i j).variation univ).toReal := h2

/-- A field with a representing family of finite signed measures has bounded deformation. -/
theorem memBD_of_hasBDDerivative {Ω : Set (E d)} {u : E d → E d}
    {ε : Fin d → Fin d → SignedMeasure (E d)} (h : HasBDDerivative Ω u ε) : MemBD Ω u :=
  ⟨h.1, (deformationVariation_le_mass h).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => h.2.2.1 i j)⟩

end AnalysisBase.BoundedVariation
