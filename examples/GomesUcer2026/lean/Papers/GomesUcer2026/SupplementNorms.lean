/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BasicSetup
import Papers.GomesUcer2026.Spec.Supplementary

/-!
# The growth assumptions with the Euclidean norm

Assumptions 2–6 of the paper use the Euclidean norm of the momentum, and normalize `V ≥ 1`,
`∫ V^β' ≤ C` and `R ≥ 1` by adding constants. The statements of the main theorems use the maximum
norm and have the normalizations built in. Here the paper's forms are shown to imply those forms,
for the potential `V + 1`, the function `R + 1`, the same exponents, and the constant
`C (d+1)^α + ∫ (V+1)^β' + 1`, one constant for all the assumptions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.GomesUcer2026

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

theorem norm_le_euclNorm (q : Point d) : ‖q‖ ≤ euclNorm q := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun i => q i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem euclNorm_nonneg (q : Point d) : 0 ≤ euclNorm q := Real.sqrt_nonneg _

theorem euclNorm_le_mul_norm (q : Point d) : euclNorm q ≤ ((d : ℝ) + 1) * ‖q‖ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∑ i, q i ^ 2 ≤ ∑ _i : Fin d, ‖q‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (q i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith [sq_nonneg ‖q‖, mul_nonneg hd (sq_nonneg ‖q‖), mul_nonneg (mul_nonneg hd hd)
    (sq_nonneg ‖q‖)]

/-- One factor `(d+1)^α` serves every power up to `α`. -/
theorem euclNorm_rpow_le (q : Point d) {a α : ℝ} (ha : 0 ≤ a) (hα : a ≤ α) :
    euclNorm q ^ a ≤ ((d : ℝ) + 1) ^ α * ‖q‖ ^ a := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc euclNorm q ^ a ≤ (((d : ℝ) + 1) * ‖q‖) ^ a :=
        Real.rpow_le_rpow (euclNorm_nonneg q) (euclNorm_le_mul_norm q) ha
    _ = ((d : ℝ) + 1) ^ a * ‖q‖ ^ a := Real.mul_rpow (by positivity) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 hα)
        (Real.rpow_nonneg (norm_nonneg _) _)

/-- Enlarging the base and the constant in a power `x^(1-1/C)`: if `0 ≤ x ≤ K y` with `y ≥ 1`,
`K ≥ 1` and `1 ≤ C' ≥ C > 0`, then `x^(1-1/C) ≤ K y^(1-1/C')`, provided `C ≥ 1` or `x ≥ 1`. -/
theorem rpow_deficit_le {x y K C C' : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hK : 1 ≤ K)
    (hxy : x ≤ K * y) (hC0 : 0 < C) (hCC : C ≤ C') (hC' : 1 ≤ C') (hC : 1 ≤ C ∨ 1 ≤ x) :
    x ^ (1 - 1 / C) ≤ K * y ^ (1 - 1 / C') := by
  have h3 : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC0 hCC
  have h4 : 1 / C' ≤ 1 := (div_le_one (by linarith)).2 hC'
  have hy0 : 0 ≤ y := by linarith
  rcases le_total 1 C with h | h
  · have h1 : 1 / C ≤ 1 := (div_le_one hC0).2 h
    have h2 : 0 ≤ 1 / C := by positivity
    calc x ^ (1 - 1 / C) ≤ (K * y) ^ (1 - 1 / C) := Real.rpow_le_rpow hx hxy (by linarith)
      _ = K ^ (1 - 1 / C) * y ^ (1 - 1 / C) := Real.mul_rpow (by linarith) hy0
      _ ≤ K ^ (1 : ℝ) * y ^ (1 - 1 / C') :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) (Real.rpow_nonneg hy0 _)
            (Real.rpow_nonneg (by linarith) _)
      _ = _ := by rw [Real.rpow_one]
  · have h1 : 1 ≤ 1 / C := (one_le_div hC0).2 h
    have h5 : x ^ (1 - 1 / C) ≤ 1 := by
      rcases hC with hC | hC
      · rw [le_antisymm h hC]
        simp
      · exact Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    have h6 : 1 ≤ y ^ (1 - 1 / C') := Real.one_le_rpow hy (by linarith)
    exact h5.trans (one_le_mul_of_one_le_of_one_le hK h6)

theorem euclNorm_zero : euclNorm (0 : Point d) = 0 := by
  simp [euclNorm]

/-- **Assumption 2 forces `C ≥ 1`**, unless the cylinder is null: at `p = 0` its bounds give
`(1/C - C) m^(β-1) ≤ 2 C V` for every `m ≥ 0`. -/
theorem one_le_or_measure_eq_zero {T : ℝ} {H : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {C α β : ℝ} {V : STField d}
    (h : EuclideanPowerGrowth T H DpH C α β V) : 1 ≤ C ∨ cylMeasure T d = 0 := by
  by_contra hcon
  obtain ⟨hC1, hμ⟩ := not_or.1 hcon
  have hC := h.C_pos
  have hα := h.one_lt_α
  have hβ : 0 < β - 1 := by linarith [h.one_lt_β]
  have : NeBot (ae (cylMeasure T d)) := ae_neBot.2 hμ
  obtain ⟨z, hu, hl, hV⟩ := (h.upper.and (h.lower.and h.V_nonneg)).exists
  have hδ : 0 < 1 / C - C := by
    have : 1 < 1 / C := (one_lt_div hC).2 (not_le.1 hC1)
    linarith [not_le.1 hC1]
  set s : ℝ := (2 * (C * V z) + 1) / (1 / C - C) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith [mul_nonneg hC.le hV]) hδ.le
  have hr : 0 ≤ s ^ (β - 1)⁻¹ := Real.rpow_nonneg hs0 _
  have hpow : (s ^ (β - 1)⁻¹) ^ (β - 1) = s := Real.rpow_inv_rpow hs0 hβ.ne'
  have h1 := hu _ hr
  have h2 := hl 0 _ hr
  rw [hpow] at h1
  rw [hpow, euclNorm_zero, Real.zero_rpow (by linarith), mul_zero] at h2
  have h3 : (1 / C - C) * s = 2 * (C * V z) + 1 := mul_div_cancel₀ _ hδ.ne'
  linarith

theorem isFiniteMeasure_cylMeasure (T : ℝ) (d : ℕ) : IsFiniteMeasure (cylMeasure T d) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Cylinder.cylinder, Measure.volume_eq_prod,
    Measure.prod_prod, UnitCube, volume_pi_pi]
  simp

/-- **Assumptions 2–6 with the Euclidean norm imply the normalized forms with the maximum norm.** -/
theorem exists_powerGrowth_of_euclidean_aux (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (C α β : ℝ) (V : STField d)
    (h : EuclideanPowerGrowth T H DpH C α β V) :
    ∃ hpow : HypothesisPowerGrowth T H DpH,
      C ≤ hpow.C ∧ hpow.α = α ∧ hpow.β = β ∧ (hpow.V = fun z => V z + 1) ∧
      (EuclideanNoDensityHighOrder T H C α β V → HypothesisNoDensityHighOrder T H hpow) ∧
      (EuclideanNoTimeSpaceHighOrder T H C α β V → HypothesisNoTimeSpaceHighOrder T H hpow) ∧
      (EuclideanHighestOrderFree T H C α V →
        Nonempty (HypothesisHighestOrderFree T H hpow)) ∧
      (EuclideanJointHighOrderFree T H C α β V → HypothesisJointHighOrderFree T H hpow) := by
  have hC := h.C_pos
  have hα := h.one_lt_α
  have hβ := h.one_lt_β
  have hfin := isFiniteMeasure_cylMeasure T d
  have hC1 : 1 ≤ C ∨ ∀ᵐ z ∂cylMeasure T d, 1 ≤ V z :=
    (one_le_or_measure_eq_zero h).imp_right fun h0 => by simp [h0]
  set K : ℝ := ((d : ℝ) + 1) ^ α with hK
  have hK1 : 1 ≤ K :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by linarith)
  set I : ℝ := ∫ z, (V z + 1) ^ betaConj β ∂cylMeasure T d with hI
  have hI0 : 0 ≤ I := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.V_nonneg] with z hz
    exact Real.rpow_nonneg (by linarith) _
  set C' : ℝ := C * K + I + 1 with hC'
  have hCK : C ≤ C * K := le_mul_of_one_le_right hC.le hK1
  have hCK0 : 0 ≤ C * K := hC.le.trans hCK
  have hKC : C * K ≤ C' := by linarith
  have hC1' : 1 ≤ C' := by linarith
  have hCC : C ≤ C' := hCK.trans hKC
  have hC'0 : 0 < C' := hC.trans_le hCC
  have hinv : 1 / C' ≤ 1 / C := one_div_le_one_div_of_le hC hCC
  have he0 : 0 ≤ α * (β - 1) / β := by
    have : 0 ≤ β - 1 := by linarith
    positivity
  have he1 : α * (β - 1) / β ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  let hpow : HypothesisPowerGrowth T H DpH :=
    { C := C'
      α := α
      β := β
      V := fun z => V z + 1
      hC := hC'0
      hα := hα
      hβ := hβ
      V_memLp := h.V_memLp.add (memLp_const 1)
      V_ge_one := by
        filter_upwards [h.V_nonneg] with z hz
        linarith
      V_integral_le := by
        change I ≤ C'
        linarith
      H_zero_momentum_upper := by
        filter_upwards [h.upper, h.V_nonneg] with z hz hV m hm
        have hr : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
        have h1 := mul_le_mul_of_nonneg_right hinv hr
        have h2 : C * V z ≤ C' * (V z + 1) :=
          mul_le_mul hCC (by linarith) hV hC'0.le
        rw [neg_div, div_eq_mul_one_div, mul_comm (m ^ (β - 1))]
        linarith [hz m hm]
      DpH_upper := by
        filter_upwards [h.gradient_upper, h.V_nonneg] with z hz hV p m hm
        have hp := euclNorm_rpow_le p (a := α - 1) (α := α) (by linarith) (by linarith)
        have hr : 0 ≤ m ^ ((α - 1) / α * (β - 1)) := Real.rpow_nonneg hm _
        have hv : V z ^ ((α - 1) / α) ≤ (V z + 1) ^ ((α - 1) / α) :=
          Real.rpow_le_rpow hV (by linarith) (div_nonneg (by linarith) (by linarith))
        have hv0 : 0 ≤ (V z + 1) ^ ((α - 1) / α) := Real.rpow_nonneg (by linarith) _
        have hs : 0 ≤ ‖p‖ ^ (α - 1) := Real.rpow_nonneg (norm_nonneg _) _
        calc ‖DpH z p m‖ ≤ _ := (norm_le_euclNorm _).trans (hz p m hm)
          _ ≤ C * (K * (‖p‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) +
                (V z + 1) ^ ((α - 1) / α))) := by
              refine mul_le_mul_of_nonneg_left ?_ hC.le
              have h1 := le_mul_of_one_le_left hr hK1
              have h2 := le_mul_of_one_le_left hv0 hK1
              linarith
          _ = C * K * (‖p‖ ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) +
                (V z + 1) ^ ((α - 1) / α)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hKC (by positivity)
      H_lower := by
        filter_upwards [h.lower, h.V_nonneg] with z hz hV p m hm
        have hr : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
        have h1 : ‖p‖ ^ α ≤ euclNorm p ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclNorm p) (by linarith)
        have h2 : 1 / C' * ‖p‖ ^ α ≤ 1 / C * euclNorm p ^ α :=
          mul_le_mul hinv h1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        have h3 : C * (m ^ (β - 1) + V z) ≤ C' * (m ^ (β - 1) + (V z + 1)) :=
          mul_le_mul hCC (by linarith) (by linarith) hC'0.le
        rw [ge_iff_le, div_eq_mul_one_div, mul_comm (‖p‖ ^ α)]
        linarith [hz p m hm] }
  have hone : (1 ≤ C ∨ ∀ᵐ z ∂cylMeasure T d, 1 ≤ V z) →
      ∀ᵐ z ∂cylMeasure T d, 1 ≤ C ∨ 1 ≤ V z := by
    rintro (h1 | h1)
    · exact Eventually.of_forall fun _ => Or.inl h1
    · exact h1.mono fun _ => Or.inr
  refine ⟨hpow, hCC, rfl, rfl, rfl, fun ⟨h3⟩ => ⟨?_⟩, fun ⟨h4⟩ => ⟨?_⟩, ?_, ?_⟩
  · filter_upwards [h3, h.V_nonneg] with z hz hV p m hm
    have hp := euclNorm_rpow_le p he0 he1
    have hs : 0 ≤ ‖p‖ ^ (α * (β - 1) / β) := Real.rpow_nonneg (norm_nonneg _) _
    have hr : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
    calc |H z p m - H z p 0| ≤ _ := hz p m hm
      _ ≤ C * (K * (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          have h1 := le_mul_of_one_le_left hr hK1
          have h2 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z + 1) hK1
          linarith
      _ = C * K * (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKC (by linarith)
  · filter_upwards [h4, h.V_nonneg] with z hz hV
    filter_upwards [hz, h.V_nonneg] with z' hz' hV' p
    have hp := euclNorm_rpow_le p he0 he1
    have hs : 0 ≤ ‖p‖ ^ (α * (β - 1) / β) := Real.rpow_nonneg (norm_nonneg _) _
    calc |H z p 0 - H z' p 0| ≤ _ := hz' p
      _ ≤ C * (K * (‖p‖ ^ (α * (β - 1) / β) + (V z + 1) + (V z' + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          have h1 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z + 1) hK1
          have h2 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z' + 1) hK1
          linarith
      _ = C * K * (‖p‖ ^ (α * (β - 1) / β) + (V z + 1) + (V z' + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKC (by linarith)
  · rintro ⟨R, hR, hR0, hb⟩
    refine ⟨⟨fun m => R m + 1, fun a ha b hb' hab => by linarith [hR ha hb' hab],
      fun m hm => by linarith [hR0 m hm], ?_⟩⟩
    filter_upwards [hb, h.V_nonneg, hone hC1] with z hz hV hz1
    filter_upwards [hz, h.V_nonneg] with z' hz' hV' p m hm
    have hp := euclNorm_rpow_le p (a := α) (α := α) (by linarith) le_rfl
    have hs : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hs' : 0 ≤ euclNorm p ^ α := Real.rpow_nonneg (euclNorm_nonneg _) _
    have hRm := hR0 m hm
    have key : (euclNorm p ^ α + V z + V z') ^ (1 - 1 / C) ≤
        K * (‖p‖ ^ α + (V z + 1) + (V z' + 1)) ^ (1 - 1 / C') := by
      refine rpow_deficit_le (by linarith) (by linarith) hK1 ?_ hC hCC hC1'
        (hz1.imp_right fun _ => by linarith)
      have h1 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z + 1) hK1
      have h2 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z' + 1) hK1
      linarith
    have hq : 0 ≤ (‖p‖ ^ α + (V z + 1) + (V z' + 1)) ^ (1 - 1 / C') :=
      Real.rpow_nonneg (by linarith) _
    calc |H z p m - H z' p 0| ≤ _ := hz' p m hm
      _ ≤ C * R m * (K * (‖p‖ ^ α + (V z + 1) + (V z' + 1)) ^ (1 - 1 / C')) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg hC.le hRm)
      _ = C * K * R m * (‖p‖ ^ α + (V z + 1) + (V z' + 1)) ^ (1 - 1 / C') := by ring
      _ ≤ C' * (R m + 1) * (‖p‖ ^ α + (V z + 1) + (V z' + 1)) ^ (1 - 1 / C') :=
          mul_le_mul_of_nonneg_right (mul_le_mul hKC (by linarith) hRm hC'0.le) hq
  · rintro ⟨hb⟩
    refine ⟨?_⟩
    filter_upwards [hb, h.V_nonneg, hone hC1] with z hz hV hz1
    filter_upwards [hz, h.V_nonneg] with zb hzb hVb
    filter_upwards [hzb, h.V_nonneg] with zt hzt hVt p m hm
    have hp := euclNorm_rpow_le p he0 he1
    have hs : 0 ≤ ‖p‖ ^ (α * (β - 1) / β) := Real.rpow_nonneg (norm_nonneg _) _
    have hs' : 0 ≤ euclNorm p ^ (α * (β - 1) / β) := Real.rpow_nonneg (euclNorm_nonneg _) _
    have hr : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
    have key : (euclNorm p ^ (α * (β - 1) / β) + m ^ (β - 1) + V z + V zb + V zt) ^ (1 - 1 / C) ≤
        K * (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1) + (V zb + 1) + (V zt + 1)) ^
          (1 - 1 / C') := by
      refine rpow_deficit_le (by linarith) (by linarith) hK1 ?_ hC hCC hC1'
        (hz1.imp_right fun _ => by linarith)
      have h0 := le_mul_of_one_le_left hr hK1
      have h1 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V z + 1) hK1
      have h2 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V zb + 1) hK1
      have h3 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ V zt + 1) hK1
      linarith
    have hq : 0 ≤ (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1) + (V zb + 1) +
        (V zt + 1)) ^ (1 - 1 / C') := Real.rpow_nonneg (by linarith) _
    calc |H z p m - H zb p 0 - H zt (0 : Point d) m| ≤ _ := hzt p m hm
      _ ≤ C * (K * (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1) + (V zb + 1) +
            (V zt + 1)) ^ (1 - 1 / C')) := mul_le_mul_of_nonneg_left key hC.le
      _ = C * K * (‖p‖ ^ (α * (β - 1) / β) + m ^ (β - 1) + (V z + 1) + (V zb + 1) +
            (V zt + 1)) ^ (1 - 1 / C') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKC hq

end Papers.GomesUcer2026
