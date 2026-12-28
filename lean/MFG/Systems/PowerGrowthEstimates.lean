/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowth
/-!
# Pointwise estimates under power growth and Lasry–Lions monotonicity

The momentum space has the supremum norm. The resulting dimension factor occurs in the
dot-product estimate, and hence in the Hamiltonian growth constant `(3 d + 1) C`.

* `hamiltonian_upper`, `hamiltonian_abs`, `flux_growth`: growth of `H` and of the flux `m • DpH`.
* `zero_momentum_coercivity`, `momentum_coercivity`: rearrangements of the coercivity bounds.
* `hamiltonian_antitone`, `momentum_derivative_monotone`: Lasry–Lions monotonicity gives
  monotonicity of `DpH` at each density, and antitonicity of `H` in the density.
* `hamiltonian_convex`, `hamiltonian_supporting`: convexity in the momentum, and the supporting
  hyperplane inequality with slope `DpH`.
-/

open MeasureTheory Filter Set

namespace MFG.Systems.PowerGrowth

/-- The dot product is controlled by the supremum norms and the dimension. -/
theorem abs_dotProduct_le {d : ℕ} (q p : Point d) :
    |dotProduct q p| ≤ (d : ℝ) * ‖q‖ * ‖p‖ := by
  calc
    |dotProduct q p| ≤ ∑ i, |q i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖q‖ * ‖p‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm q i) (norm_le_pi_norm p i)
        (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖q‖ * ‖p‖ := by simp [mul_assoc]

private lemma cross_power_le {α β a m : ℝ} (hα : 1 < α) (ha : 0 ≤ a)
    (hm : 0 < m) : m ^ (β - β / α) * a ≤ a ^ α + m ^ β := by
  have hc := Real.HolderConjugate.conjExponent hα
  have h := Real.young_inequality_of_nonneg ha
    (Real.rpow_nonneg hm.le (β - β / α)) hc
  have he : (β - β / α) * Real.conjExponent α = β := by
    unfold Real.conjExponent
    field_simp
  rw [← Real.rpow_mul hm.le, he] at h
  have h₁ : a ^ α / α ≤ a ^ α :=
    div_le_self (Real.rpow_nonneg ha _) hα.le
  have h₂ : m ^ β / Real.conjExponent α ≤ m ^ β :=
    div_le_self (Real.rpow_nonneg hm.le _) (by
      unfold Real.conjExponent
      apply (le_div_iff₀ (by linarith : 0 < α - 1)).mpr
      linarith)
  nlinarith

private lemma self_le_power_add_one {α a : ℝ} (hα : 1 < α) (ha : 0 ≤ a) :
    a ≤ a ^ α + 1 := by
  by_cases h : a ≤ 1
  · linarith [Real.rpow_nonneg ha α]
  · have := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hα.le
    rw [Real.rpow_one] at this
    linarith

/-- The simple-power assumptions give an explicit upper Hamiltonian bound. -/
theorem hamiltonian_upper {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
  filter_upwards [hreg.hasFDerivAt_H_p, hpow.DpH_upper,
    hpow.H_zero_momentum_upper] with x hder hD hzero
  intro p m hm
  have hα0 : 0 < hpow.α := lt_trans zero_lt_one hpow.hα
  have hα1 : 0 ≤ hpow.α - 1 := sub_nonneg.mpr hpow.hα.le
  have hsegment : |H x p m - H x 0 m| ≤
      (d : ℝ) * (hpow.C * (‖p‖ ^ (hpow.α - 1) +
        m ^ (hpow.β - hpow.β / hpow.α) + 1)) * ‖p‖ := by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => H x (t • p) m)
          (dotProduct (DpH x (t • p) m) p) (Icc (0 : ℝ) 1) t := by
      intro t _
      have ht := (hder (t • p) m hm).comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const p)
      simpa [Function.comp_def, dotFunctional, dotProduct] using
        ht.hasDerivWithinAt
    have hb : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖dotProduct (DpH x (t • p) m) p‖ ≤
          (d : ℝ) * (hpow.C * (‖p‖ ^ (hpow.α - 1) +
            m ^ (hpow.β - hpow.β / hpow.α) + 1)) * ‖p‖ := by
      intro t ht
      have htp : ‖t • p‖ ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      have hD' : ‖DpH x (t • p) m‖ ≤
          hpow.C * (‖p‖ ^ (hpow.α - 1) +
            m ^ (hpow.β - hpow.β / hpow.α) + 1) := by
        apply (hD (t • p) m hm).trans
        apply mul_le_mul_of_nonneg_left _ hpow.hC.le
        gcongr
      exact (abs_dotProduct_le (DpH x (t • p) m) p).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg d)) (norm_nonneg _))
    simpa only [one_smul, zero_smul, Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  have hpower : ‖p‖ ^ (hpow.α - 1) * ‖p‖ = ‖p‖ ^ hpow.α := by
    have := Real.rpow_add_one' (norm_nonneg p) (by linarith :
      hpow.α - 1 + 1 ≠ 0)
    simpa only [sub_add_cancel] using this.symm
  have hcross := cross_power_le hpow.hα (norm_nonneg p) hm (β := hpow.β)
  have hlin := self_le_power_add_one hpow.hα (norm_nonneg p)
  have hprod : (‖p‖ ^ (hpow.α - 1) +
      m ^ (hpow.β - hpow.β / hpow.α) + 1) * ‖p‖ ≤
        3 * ‖p‖ ^ hpow.α + m ^ hpow.β + 1 := by
    nlinarith
  have hzero' : H x 0 m ≤ hpow.C := by
    have h := hzero m hm
    rw [neg_div] at h
    have := div_nonneg (Real.rpow_nonneg hm.le hpow.β) hpow.hC.le
    linarith
  have hmain := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (Nat.cast_nonneg d) hpow.hC.le)
  have hsub := le_abs_self (H x p m - H x 0 m)
  have hp0 := Real.rpow_nonneg (norm_nonneg p) hpow.α
  have hm0 := Real.rpow_nonneg hm.le hpow.β
  have hbound : (d : ℝ) * hpow.C *
      (3 * ‖p‖ ^ hpow.α + m ^ hpow.β + 1) + hpow.C ≤
      ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
    nlinarith [mul_nonneg hpow.hC.le hp0, mul_nonneg hpow.hC.le hm0,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hpow.hC.le) hm0,
      mul_nonneg (Nat.cast_nonneg d) hpow.hC.le]
  nlinarith

/-- The lower and upper Hamiltonian estimates give absolute polynomial growth. -/
theorem hamiltonian_abs {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      |H x p m| ≤ ((3 * (d : ℝ) + 1) * hpow.C) *
        (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
  filter_upwards [hamiltonian_upper hreg hpow, hpow.H_lower] with x hupper hlower
  intro p m hm
  apply abs_le.mpr
  constructor
  · have h := hlower p m hm
    have hp0 := Real.rpow_nonneg (norm_nonneg p) hpow.α
    have hm0 := Real.rpow_nonneg hm.le hpow.β
    have hdiv := div_nonneg hp0 hpow.hC.le
    have hmajor : hpow.C * (m ^ hpow.β + 1) ≤
        ((3 * (d : ℝ) + 1) * hpow.C) * (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
      calc
        _ ≤ hpow.C * (‖p‖ ^ hpow.α + m ^ hpow.β + 1) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hpow.hC.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpow.hC.le]
    linarith
  · exact hupper p m hm

/-- Multiplying the drift estimate by a positive density gives flux growth. -/
theorem flux_growth {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖m • DpH x p m‖ ≤ hpow.C * (m * ‖p‖ ^ (hpow.α - 1) +
        m ^ (hpow.β - hpow.β / hpow.α + 1) + m) := by
  filter_upwards [hpow.DpH_upper] with x hD
  intro p m hm
  rw [norm_smul, Real.norm_of_nonneg hm.le, Real.rpow_add_one hm.ne']
  have := mul_le_mul_of_nonneg_left (hD p m hm) hm.le
  nlinarith

/-- The zero-momentum bound controls the density coercivity integrand. -/
theorem zero_momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤ -H x 0 m * m := by
  filter_upwards [hpow.H_zero_momentum_upper] with x hzero
  intro m hm
  rw [Real.rpow_add_one hm.ne']
  have h := mul_le_mul_of_nonneg_right (hzero m hm) hm.le
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith

/-- A convenient rearrangement of the momentum coercivity assumption. -/
theorem momentum_coercivity {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖p‖ ^ hpow.α / hpow.C ≤ H x p m + hpow.C * (m ^ hpow.β + 1) := by
  filter_upwards [hpow.H_lower] with x hlower
  intro p m hm
  linarith [hlower p m hm]

/-- The Hamiltonian is antitone in the positive density, uniformly in momentum. -/
theorem hamiltonian_antitone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, AntitoneOn (H x p) (Ioi 0) := by
  filter_upwards [hmon.monotone] with x hx
  intro p m₁ hm₁ m₂ hm₂ hle
  rcases hle.eq_or_lt with heq | hlt
  · exact le_of_eq (congrArg (H x p) heq.symm)
  · have h := hx p m₁ p m₂ hm₁ hm₂
    simp only [sub_self, dotProduct_zero, add_zero] at h
    nlinarith

/-- At a fixed positive density the actual momentum derivative is monotone. -/
theorem momentum_derivative_monotone {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      0 ≤ dotProduct (DpH x p m - DpH x q m) (p - q) := by
  filter_upwards [hmon.monotone] with x hx
  intro p q m hm
  have h := hx p m q m hm hm
  rw [sub_self, mul_zero, zero_add, ← smul_sub, smul_dotProduct, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hm

private lemma convexOn_line {d : ℕ} {f : Point d → ℝ} {g : Point d → Point d}
    (hf : ∀ p, HasFDerivAt f (dotFunctional (g p)) p)
    (hg : ∀ p q, 0 ≤ dotProduct (g p - g q) (p - q)) (p v : Point d) :
    ConvexOn ℝ univ (fun t : ℝ => f (p + t • v)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (p + t • v))
      (dotProduct (g (p + t • v)) v) t := by
    intro t
    have h := (hf (p + t • v)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add p)
    simpa [Function.comp_def, dotFunctional, dotProduct] using h
  apply Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt)
  intro s t hst
  rw [(hd s).deriv, (hd t).deriv]
  rcases hst.eq_or_lt with heq | hlt
  · simp [heq]
  · have h := hg (p + t • v) (p + s • v)
    have heq : p + t • v - (p + s • v) = (t - s) • v := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, dotProduct_smul, smul_eq_mul, sub_dotProduct] at h
    have := nonneg_of_mul_nonneg_right h (sub_pos.mpr hlt)
    linarith

/-- At every positive density the Hamiltonian is convex in momentum. -/
theorem hamiltonian_convex {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      ConvexOn ℝ univ (fun p => H x p m) := by
  filter_upwards [hmon.hasFDerivAt_H_p, momentum_derivative_monotone hmon]
    with x hder hmono
  intro m hm
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  have hc := convexOn_line (fun p => hder p m hm) (fun p q => hmono p q m hm) p (q - p)
  have h := hc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have heq : p + b • (q - p) = a • p + b • q := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hh := congrArg (fun z : ℝ => z * p i) hab
    nlinarith [hh]
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero,
    one_smul, add_sub_cancel, heq] using h

/-- The actual momentum derivative defines a supporting hyperplane. -/
theorem hamiltonian_supporting {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p q m, 0 < m →
      H x p m + dotProduct (DpH x p m) (q - p) ≤ H x q m := by
  filter_upwards [hmon.hasFDerivAt_H_p, momentum_derivative_monotone hmon]
    with x hder hmono
  intro p q m hm
  have hc := convexOn_line (fun p => hder p m hm) (fun p q => hmono p q m hm) p (q - p)
  have hd : HasDerivAt (fun t : ℝ => H x (p + t • (q - p)) m)
      (dotProduct (DpH x p m) (q - p)) 0 := by
    have h := (hder (p + (0 : ℝ) • (q - p)) m hm).comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p)
    simpa [Function.comp_def, dotFunctional, dotProduct] using h
  have h := hc.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hd
  simp only [slope, vsub_eq_sub, sub_zero, inv_one, one_smul, zero_smul, add_zero,
    add_sub_cancel] at h
  linarith

end MFG.Systems.PowerGrowth
