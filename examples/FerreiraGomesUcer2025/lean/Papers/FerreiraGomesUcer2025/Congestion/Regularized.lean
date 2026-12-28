/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.CoerciveCriteria
import Papers.FerreiraGomesUcer2025.Congestion.Operator
import Papers.FerreiraGomesUcer2025.SimplePower.Regularized

/-!
# Value regularization and the weak congestion variational inequality

The existing Sobolev regularizer acts only on the value function. The congestion
growth estimates give a density coercivity bound with base point `(1, 0)`.
The weak variational inequality returns a point of the closure of the congestion
domain, and therefore of the closed nonnegative-density constraint.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Monotone AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- Absorbing the base-point terms leaves a positive density power on positive densities. -/
theorem coercivity_integrand_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      m ^ (hcong.β + 1) / C₁ - C₁ ≤
        (dotProduct (J x p m) p - m * H x p m) +
          H x p m + m * H x 0 1 - H x 0 1 - dotProduct (DpH x 0 1) p := by
  obtain ⟨hL, hlower⟩ := hamiltonian_hierarchy hcong
  let L : ℝ := max
    (hcong.C / (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ)))
    (hcong.C + 1 / hcong.C)
  change 0 < L at hL
  have hC := hcong.hC
  obtain ⟨D₁, hD₁, hlin⟩ := absorb_lower_power (p := 1) (q := hcong.β + 1)
    (a := 1 / (4 * hcong.C)) (C := 3 * hcong.C) (by norm_num)
    (by linarith [hcong.hβ]) (by positivity) (by positivity)
  obtain ⟨D₂, hD₂, hden⟩ := absorb_lower_power (p := hcong.β) (q := hcong.β + 1)
    (a := 1 / (4 * hcong.C)) (C := L) hcong.hβ.le
    (by linarith) (by positivity) hL.le
  obtain ⟨D₃, hD₃, hmom⟩ := absorb_lower_power (p := 1) (q := hcong.α)
    (a := 1 / L) (C := 2 * (d : ℝ) * hcong.C) (by norm_num)
    hcong.hα (by positivity) (by positivity)
  let C₁ := max (2 * hcong.C) (D₁ + D₂ + D₃ + L + 2 * hcong.C)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [flux_lagrangian_lower hmon hcong, hlower, base_point_bounds hcong]
    with x hlag hlow hbase
  intro p m hm
  have hdot : |dotProduct (DpH x 0 1) p| ≤ 2 * (d : ℝ) * hcong.C * ‖p‖ :=
    (SimplePower.abs_dotProduct_le _ _).trans (by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbase.2 (Nat.cast_nonneg d)) (norm_nonneg p)
      nlinarith)
  have hlin' := hlin m hm.le
  have hmom' := hmom ‖p‖ (norm_nonneg p)
  rw [Real.rpow_one] at hlin' hmom'
  have hden' := hden m hm.le
  have hmult := mul_le_mul_of_nonneg_left (abs_le.mp hbase.1).1 hm.le
  have hlag' := hlag p m hm.le
  have hlow' := hlow p m hm
  change ‖p‖ ^ hcong.α / L - L * (m ^ hcong.β + 1) ≤ H x p m at hlow'
  have hcoeff : m ^ (hcong.β + 1) / C₁ ≤ m ^ (hcong.β + 1) / (2 * hcong.C) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hm.le _) (by positivity)
      (le_max_left _ _)
  have hconstant : D₁ + D₂ + D₃ + L + 2 * hcong.C ≤ C₁ := le_max_right _ _
  have hsplit : m ^ (hcong.β + 1) / (2 * hcong.C) =
      m ^ (hcong.β + 1) / hcong.C -
        2 * (1 / (4 * hcong.C) * m ^ (hcong.β + 1)) := by ring
  have hmompow : 1 / L * ‖p‖ ^ hcong.α = ‖p‖ ^ hcong.α / L := by ring
  nlinarith [(abs_le.mp hbase.1).2, (abs_le.mp hdot).2]

section Regularization
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The same value-only Sobolev regularizer, indexed by the congestion exponents. -/
noncomputable abbrev valueRegularizer (hcong : HypothesisCongestionGrowth H DpH J) :
    X hcong → StrongDual ℝ (X hcong) :=
  SimplePower.valueRegularizer (spaceData hcong)

/-- The unregularized difference at `(1, 0)` controls the density norm. -/
theorem Ac_sub_base_lower (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    let w₀ : X hcong :=
      (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w ∈ Kc hcong,
      ‖w.1‖ ^ betaBar hcong.β / C₁ - C₁ ≤
        (Ac hmon hcong hV w - Ac hmon hcong hV w₀) (w - w₀) := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  obtain ⟨C₁, hC₁, hpoint⟩ := coercivity_integrand_lower hmon hcong
  refine ⟨C₁, hC₁, ?_⟩
  intro w hw
  obtain ⟨hf, heq⟩ := Ac_sub_base hmon hcong hV hw
  rw [heq]
  have hwK := Kc_subset_K hcong hw
  have hI := SimplePower.integrable_densityRep_rpow (spaceData hcong) hwK
  have hlow : Integrable (fun x => densityRep hcong w x ^ betaBar hcong.β / C₁ - C₁)
      (cubeMeasure d) := (hI.div_const C₁).sub (integrable_const C₁)
  calc
    ‖w.1‖ ^ betaBar hcong.β / C₁ - C₁ =
        ∫ x, densityRep hcong w x ^ betaBar hcong.β / C₁ - C₁ ∂cubeMeasure d := by
      rw [integral_sub (hI.div_const C₁) (integrable_const C₁), integral_div,
        SimplePower.integral_densityRep_rpow (spaceData hcong) hwK]
      rw [integral_const, Measure.real, SimplePower.cubeMeasure_univ,
        ENNReal.toReal_one, one_smul]
    _ ≤ _ := integral_mono_ae hlow hf (by
      filter_upwards [hpoint, densityRep_pos hcong hw] with x hx hmx
      exact hx (gradientRep hcong w x) (densityRep hcong w x) hmx)

/-- The congestion operator regularized only in its value-function component. -/
noncomputable def regularizedOperator (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (ε : ℝ) :
    X hcong → StrongDual ℝ (X hcong) :=
  Ac hmon hcong hV + ε • valueRegularizer hcong

/-- Nonnegative value regularization preserves monotonicity on the congestion domain. -/
theorem isMonotoneOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneOperator (Kc hcong) (regularizedOperator hmon hcong hV ε) :=
  (isMonotoneOperator_Ac hmon hcong hV).add
    (((SimplePower.isMonotoneOperator_valueRegularizer (spaceData hcong)).mono
      (Kc_subset_K hcong)).smul hε)

/-- The regularized difference controls both component energies with one fixed constant. -/
theorem regularizedOperator_lower (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    let w₀ : X hcong :=
      (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ Kc hcong,
      ‖w.1‖ ^ betaBar hcong.β / C₁ + ε * ‖w.2‖ ^ gammaBar hcong.α hcong.β - C₁ ≤
        (regularizedOperator hmon hcong hV ε w -
          regularizedOperator hmon hcong hV ε w₀) (w - w₀) := by
  let w₀ : X hcong :=
    (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
  obtain ⟨C₁, hC₁, hbound⟩ := Ac_sub_base_lower hmon hcong hV
  refine ⟨C₁, hC₁, ?_⟩
  intro ε hε w hw
  have hreg := mul_le_mul_of_nonneg_left
    (SimplePower.norm_snd_rpow_le_valueRegularizer_self (spaceData hcong) w) hε
  have hpair :
      (regularizedOperator hmon hcong hV ε w -
        regularizedOperator hmon hcong hV ε w₀) (w - w₀) =
      (Ac hmon hcong hV w - Ac hmon hcong hV w₀) (w - w₀) +
        ε * valueRegularizer hcong w w := by
    have hr := SimplePower.valueRegularizer_sub_base (spaceData hcong) w
      (show w₀.2 = 0 from rfl)
    change valueRegularizer hcong w (w - w₀) - valueRegularizer hcong w₀ (w - w₀) =
      valueRegularizer hcong w w at hr
    change (Ac hmon hcong hV w (w - w₀) + ε * valueRegularizer hcong w (w - w₀)) -
      (Ac hmon hcong hV w₀ (w - w₀) + ε * valueRegularizer hcong w₀ (w - w₀)) =
      (Ac hmon hcong hV w (w - w₀) - Ac hmon hcong hV w₀ (w - w₀)) +
        ε * valueRegularizer hcong w w
    rw [← hr]
    ring
  rw [hpair]
  linarith [hbound w hw]

/-- Every positive value regularization is coercive on the congestion domain. -/
theorem isCoerciveOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 < ε) :
    IsCoerciveOperator (Kc hcong) (regularizedOperator hmon hcong hV ε) := by
  obtain ⟨C₁, hC₁, hbound⟩ := regularizedOperator_lower hmon hcong hV
  apply isCoerciveOperator_of_product_power_lower_bound (C := C₁)
    (basePoint_mem_Kc hcong) (SimplePower.betaBar_gt_one hcong.hβ)
    (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (one_div_pos.mpr hC₁) hε
  intro w hw
  simpa only [one_div_mul_eq_div] using hbound ε hε.le w hw

/-- A positive regularization admits a weak variational solution in the closed constraint. -/
theorem exists_regularized_weak_vi (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hcong, ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV ε v (v - w) := by
  obtain ⟨w, hw, hvi⟩ := exists_weak_vi (SimplePower.reflexive_X (spaceData hcong))
    (convex_Kc hcong) (isMonotoneOperator_regularized hmon hcong hV hε.le)
    (isCoerciveOperator_regularized hmon hcong hV hε)
  exact ⟨w, closure_Kc_subset_K hcong hw, hvi⟩

/-- Reciprocal positive parameters give a sequence of weak variational solutions. -/
theorem exists_regularized_weak_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    ∃ w : ℕ → X hcong, ∀ n, w n ∈ K hcong ∧ ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV (1 / ((n : ℝ) + 1)) v (v - w n) := by
  have hex (n : ℕ) := exists_regularized_weak_vi hmon hcong hV
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose w hw hvi using hex
  exact ⟨w, fun n => ⟨hw n, hvi n⟩⟩

end Regularization

end Papers.FerreiraGomesUcer2025.Congestion
