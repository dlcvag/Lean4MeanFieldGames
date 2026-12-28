/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.ForwardStep
import AnalysisBase.Monotone.VariationalInequality

/-!
# The Browder–Minty theorem, strict monotonicity, and strong monotonicity

This module proves three fundamental results for nonlinear monotone operators:

* `AnalysisBase.Monotone.browder_minty_surjective`: the Browder–Minty surjectivity theorem for a
  monotone, hemicontinuous, coercive operator from a reflexive real normed space to its continuous
  dual (`StrongDual ℝ X`), proved by applying `exists_strong_vi` on `Set.univ` to shifted operators
  `v ↦ A v - f`.
* `AnalysisBase.Monotone.strictly_monotone_injective`: a strictly monotone operator
  `A : X → StrongDual ℝ X` is injective.
* `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz`: a strongly monotone, Lipschitz
  operator `A : H → H` on a real Hilbert space is bijective and has a Lipschitz two-sided inverse
  with constant `c⁻¹`.
-/

open Filter NormedSpace Set
open scoped RealInnerProductSpace NNReal Topology

namespace AnalysisBase.Monotone

/-- **Browder–Minty surjectivity theorem.** On a reflexive real normed space `X`, an operator
`A : X → StrongDual ℝ X` that is monotone, hemicontinuous, and coercive on `Set.univ` is
surjective. -/
theorem browder_minty_surjective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : X → StrongDual ℝ X}
    (hmono : IsMonotoneOperator Set.univ A)
    (hhemi : IsHemicontinuousOperator Set.univ A)
    (hcoer : IsCoerciveOperator Set.univ A) :
    Function.Surjective A := by
  intro f
  let B : X → StrongDual ℝ X := fun v => A v - f
  have hB_mono : IsMonotoneOperator Set.univ B := by
    intro v₁ hv₁ v₂ hv₂
    have hsub : B v₁ - B v₂ = A v₁ - A v₂ := sub_sub_sub_cancel_right (A v₁) (A v₂) f
    rw [hsub]
    exact hmono hv₁ hv₂
  have hB_coer : IsCoerciveOperator Set.univ B := by
    obtain ⟨v₀, hv₀, htend⟩ := hcoer
    refine ⟨v₀, hv₀, ?_⟩
    have hfun : (fun v : X => (B v - B v₀) (v - v₀) / ‖v‖) =
        (fun v : X => (A v - A v₀) (v - v₀) / ‖v‖) := by
      ext v
      rw [sub_sub_sub_cancel_right (A v) (A v₀) f]
    rwa [hfun]
  have hB_hemi : IsHemicontinuousOperator Set.univ B := by
    intro u hu v hv w
    have hcont : ContinuousOn (fun t : ℝ => A ((1 - t) • u + t • v) w) (Icc 0 1) :=
      hhemi hu hv w
    exact hcont.sub continuousOn_const
  obtain ⟨u, -, hu_vi⟩ :=
    exists_strong_vi hX convex_univ isClosed_univ hB_mono hB_coer hB_hemi
  refine ⟨u, ?_⟩
  rw [← sub_eq_zero]
  ext w
  have h1 : 0 ≤ (A u - f) w := by
    have h := hu_vi (u + w) (mem_univ _)
    simpa [B] using h
  have h2 : 0 ≤ (A u - f) (-w) := by
    have h := hu_vi (u - w) (mem_univ _)
    have hsub : u - w - u = -w := by abel
    simpa [B, hsub] using h
  rw [map_neg] at h2
  simp only [zero_apply]
  linarith

/-- **Strict monotonicity implies injectivity.** If `A : X → StrongDual ℝ X` satisfies
`0 < (A u - A v) (u - v)` for all `u ≠ v`, then `A` is injective. -/
theorem strictly_monotone_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → StrongDual ℝ X}
    (hstrict : ∀ u v : X, u ≠ v → 0 < (A u - A v) (u - v)) :
    Function.Injective A := by
  intro u v huv
  by_contra hne
  have hpos := hstrict u v hne
  simp [huv] at hpos

/-- **Strong monotonicity on a Hilbert space.** A strongly monotone, Lipschitz operator `A : H → H`
on a complete real inner product space is a bijection whose inverse is Lipschitz with constant
`c⁻¹`. -/
theorem strongly_monotone_inverse_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → H} {c L : ℝ≥0}
    (hc : 0 < c) (hstrong : ∀ u v : H, (c : ℝ) * ‖u - v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫)
    (hlip : LipschitzWith L A) :
    Function.Bijective A ∧
      ∃ B : H → H, Function.LeftInverse B A ∧ Function.RightInverse B A ∧
        LipschitzWith c⁻¹ B := by
  have hc_real : (0 : ℝ) < c := hc
  have hlower : ∀ u v : H, (c : ℝ) * ‖u - v‖ ≤ ‖A u - A v‖ := by
    intro u v
    rcases eq_or_lt_of_le (norm_nonneg (u - v)) with hzero | hpos
    · rw [← hzero, mul_zero]
      exact norm_nonneg _
    · have hmul : ((c : ℝ) * ‖u - v‖) * ‖u - v‖ ≤ ‖A u - A v‖ * ‖u - v‖ := by
        calc
          ((c : ℝ) * ‖u - v‖) * ‖u - v‖ = (c : ℝ) * ‖u - v‖ ^ 2 := by ring
          _ ≤ ⟪A u - A v, u - v⟫ := hstrong u v
          _ ≤ ‖A u - A v‖ * ‖u - v‖ := real_inner_le_norm _ _
      exact le_of_mul_le_mul_right hmul hpos
  have hinj : Function.Injective A := by
    intro u v huv
    have h0 : (c : ℝ) * ‖u - v‖ ≤ 0 := by
      have := hlower u v
      simpa [huv] using this
    have hnorm0 : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hc_real
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hsurj : Function.Surjective A := by
    intro f
    have hA_norm : ∀ u v : H, ‖A u - A v‖ ≤ (L : ℝ) * ‖u - v‖ := fun u v => by
      simpa [dist_eq_norm] using hlip.dist_le_mul u v
    let ρ : ℝ := (c : ℝ) / ((L : ℝ) ^ 2 + (c : ℝ) ^ 2)
    have hρ_pos : 0 < ρ := div_pos hc_real (by positivity)
    let k : ℝ≥0 := ⟨Real.sqrt ((L : ℝ) ^ 2 / ((L : ℝ) ^ 2 + (c : ℝ) ^ 2)), Real.sqrt_nonneg _⟩
    have hk_lt_one_nnreal : k < 1 := sqrt_div_lt_one hc_real
    let T : H → H := fun u => u - ρ • (A u - f)
    have hT_contract : ContractingWith k T := by
      refine ⟨hk_lt_one_nnreal, lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : T u₁ - T u₂ = (u₁ - u₂) - ρ • (A u₁ - A u₂) := by
        dsimp [T]
        module
      rw [hdiff]
      exact norm_sub_smul_le_sqrt hc_real L.2 (by rw [real_inner_comm]; exact hstrong u₁ u₂)
        (hA_norm u₁ u₂)
    let u₀ : H := hT_contract.fixedPoint T
    have hu₀_fixed : T u₀ = u₀ := hT_contract.fixedPoint_isFixedPt
    refine ⟨u₀, ?_⟩
    have hsmul : ρ • (A u₀ - f) = 0 := by
      have hsub : u₀ - T u₀ = 0 := sub_eq_zero.mpr hu₀_fixed.symm
      simpa [T] using hsub
    rcases smul_eq_zero.mp hsmul with hρ0 | hsub0
    · linarith
    · exact sub_eq_zero.mp hsub0
  have hbij : Function.Bijective A := ⟨hinj, hsurj⟩
  let e : H ≃ H := Equiv.ofBijective A hbij
  refine ⟨hbij, e.symm, e.left_inv, e.right_inv, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv]
  have hlow := hlower (e.symm x) (e.symm y)
  have hx : A (e.symm x) = x := e.right_inv x
  have hy : A (e.symm y) = y := e.right_inv y
  rw [hx, hy] at hlow
  exact (le_inv_mul_iff₀ hc_real).mpr hlow

end AnalysisBase.Monotone
