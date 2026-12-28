/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Spec.Definitions
import Papers.FerreiraGomesUcer2025.SimplePower.Convexity
import Papers.FerreiraGomesUcer2025.SimplePower.Growth

/-!
# Pointwise consequences of congestion growth

The supporting-hyperplane inequality bounds the Hamiltonian from above by its
zero-momentum value plus its momentum derivative paired with the momentum. All
estimates hold on a full-measure set independent of momentum and positive density.
The dimension factors arise from the supremum norm on the momentum space.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- The congestion momentum exponent is strictly superlinear. -/
theorem momentumExponent_gt_one {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) : 1 < α * (1 + τ / β) := by
  have hratio : 0 ≤ τ / β := div_nonneg hτ hβ.le
  nlinarith

/-- The density powers in the conjugate Young inequality combine to exactly `β`. -/
theorem congestion_young_exponent {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) :
    τ / (α * (1 + τ / β) - 1) +
      (β - β / α) * (α * (1 + τ / β) / (α * (1 + τ / β) - 1)) = β := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hκ : α * (1 + τ / β) - 1 ≠ 0 :=
    (sub_pos.mpr (momentumExponent_gt_one hα hβ hτ)).ne'
  rw [← mul_div_assoc, ← add_div]
  apply (div_eq_iff hκ).2
  field_simp [hβ.ne', hα0]
  ring

/-- An inverse-density term and a small density power dominate the constant one. -/
theorem reciprocal_young {β θ m : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hm : 0 < m) :
    1 ≤ 1 / (θ ^ (1 / β) * m) + θ * m ^ β := by
  have hz : 0 < θ ^ (1 / β) * m := mul_pos (Real.rpow_pos_of_pos hθ _) hm
  have he : (θ ^ (1 / β) * m) ^ β = θ * m ^ β := by
    rw [Real.mul_rpow (Real.rpow_nonneg hθ.le _) hm.le,
      ← Real.rpow_mul hθ.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  by_cases h : 1 ≤ θ ^ (1 / β) * m
  · have hb := Real.one_le_rpow h hβ.le
    rw [he] at hb
    exact hb.trans (le_add_of_nonneg_left (by positivity))
  · have hb : 1 ≤ 1 / (θ ^ (1 / β) * m) :=
      (le_div_iff₀ hz).mpr (by linarith)
    exact hb.trans (le_add_of_nonneg_right (by positivity))

/-- Weighted arithmetic-geometric mean removes the congestion denominator. -/
theorem congestion_hierarchy_inequality {α β τ a m : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hm : 0 < m) :
    (2 : ℝ) ^ (-β / (β + τ)) * a ^ α ≤
      a ^ (α * (1 + τ / β)) / (m ^ τ + 1) + (m ^ β + 1) := by
  let q : ℝ := β / (β + τ)
  let s : ℝ := τ / (β + τ)
  let r : ℝ := τ / β
  let A : ℝ := a ^ (α * (1 + τ / β)) / (m ^ τ + 1)
  let B : ℝ := m ^ β + 1
  have hbt : 0 < β + τ := add_pos_of_pos_of_nonneg hβ hτ
  have hq : 0 ≤ q := (div_pos hβ hbt).le
  have hs : 0 ≤ s := div_nonneg hτ hbt.le
  have hr : 0 ≤ r := div_nonneg hτ hβ.le
  have hqs : q + s = 1 := by dsimp [q, s]; field_simp
  have hq1 : q ≤ 1 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [Real.rpow_nonneg hm.le β]
  have hdenpos : 0 < m ^ τ + 1 := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmr : (m ^ β) ^ r = m ^ τ := by
    rw [← Real.rpow_mul hm.le]
    congr 1
    dsimp [r]
    field_simp
  have hden : m ^ τ + 1 ≤ 2 * B ^ r := by
    have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg hm.le β)
      (show m ^ β ≤ B by dsimp [B]; linarith) hr
    rw [hmr] at h₁
    linarith [Real.one_le_rpow hB1 hr]
  have hpow : a ^ (α * (1 + τ / β)) ≤ 2 * (A * B ^ r) := by
    have heq : a ^ (α * (1 + τ / β)) = A * (m ^ τ + 1) := by
      dsimp [A]
      field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hden hA]
  have he : (α * (1 + τ / β)) * q = α := by
    dsimp [q]
    field_simp
  have hre : r * q = s := by
    dsimp [r, q, s]
    field_simp
  have hleft : (a ^ (α * (1 + τ / β))) ^ q = a ^ α := by
    rw [← Real.rpow_mul ha, he]
  have hright : (2 * (A * B ^ r)) ^ q =
      (2 : ℝ) ^ q * (A ^ q * B ^ s) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      Real.mul_rpow hA (Real.rpow_nonneg hB r), ← Real.rpow_mul hB, hre]
  have hraised := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hpow hq
  rw [hleft, hright] at hraised
  have hmean : A ^ q * B ^ s ≤ A + B :=
    (Real.geom_mean_le_arith_mean2_weighted hq hs hA hB hqs).trans
      (add_le_add (mul_le_of_le_one_left hA hq1) (mul_le_of_le_one_left hB hs1))
  have htwo : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hfinal : a ^ α ≤ (2 : ℝ) ^ q * (A + B) :=
    hraised.trans (mul_le_mul_of_nonneg_left hmean htwo.le)
  have hneg : (2 : ℝ) ^ (-β / (β + τ)) = ((2 : ℝ) ^ q)⁻¹ := by
    rw [show -β / (β + τ) = -q by dsimp [q]; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hneg]
  calc
    _ ≤ ((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ q * (A + B)) :=
      mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr htwo.le)
    _ = A + B := by field_simp
    _ = _ := rfl

/-- A uniform Young bound controls the mixed density-momentum term. -/
theorem congestion_cross_young {α β τ a m : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hm : 0 < m) :
    a * (m ^ (β - β / α) + 1) ≤
      4 * (a ^ (α * (1 + τ / β)) / (m ^ τ + 1) + (m ^ β + 1)) := by
  let κ : ℝ := α * (1 + τ / β)
  let δ : ℝ := β - β / α
  let A : ℝ := a ^ κ / (m ^ τ + 1)
  let B : ℝ := m ^ β + 1
  have hk : 1 < κ := momentumExponent_gt_one hα hβ hτ
  have hδ : 0 ≤ δ := (sub_pos.mpr (div_lt_self hβ hα)).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.rpow_nonneg hm.le β]
  have hdpos : 0 < m ^ τ + 1 := by positivity
  have hAeq : A * (m ^ τ + 1) = a ^ κ := div_mul_cancel₀ _ hdpos.ne'
  by_cases hm1 : m ≤ 1
  · have hmt := Real.rpow_le_one hm.le hm1 hτ
    have hmd := Real.rpow_le_one hm.le hm1 hδ
    have hpow : a ^ κ ≤ 2 * A := by
      nlinarith [mul_le_mul_of_nonneg_left hmt hA]
    have ha' : a ≤ a ^ κ + 1 := by
      by_cases ha1 : a ≤ 1
      · linarith [Real.rpow_nonneg ha κ]
      · have hpower := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha1) hk.le
        rw [Real.rpow_one] at hpower
        linarith
    have ham : a * m ^ δ ≤ a := mul_le_of_le_one_right ha hmd
    change a * (m ^ δ + 1) ≤ 4 * (A + B)
    nlinarith
  · have hm1' : 1 ≤ m := (lt_of_not_ge hm1).le
    have hmd : 1 ≤ m ^ δ := Real.one_le_rpow hm1' hδ
    have hmt : 1 ≤ m ^ τ := Real.one_le_rpow hm1' hτ
    have hmp : 0 < m ^ τ := Real.rpow_pos_of_pos hm τ
    let b : ℝ := a / m ^ (τ / κ)
    let y : ℝ := m ^ (δ + τ / κ)
    let U : ℝ := a ^ κ / m ^ τ
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hby : b * y = a * m ^ δ := by
      dsimp [b, y]
      rw [Real.rpow_add hm]
      field_simp [(Real.rpow_pos_of_pos hm (τ / κ)).ne']
    have hbpow : b ^ κ = U := by
      dsimp [b, U]
      rw [Real.div_rpow ha (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le]
      rw [div_mul_cancel₀ τ (by linarith : κ ≠ 0)]
    have he0 : τ + δ * κ = β * (κ - 1) := by
      dsimp [δ, κ]
      field_simp [hβ.ne', (zero_lt_one.trans hα).ne']
      ring
    have hye : (δ + τ / κ) * Real.conjExponent κ = β := by
      rw [Real.conjExponent, ← mul_div_assoc]
      apply (div_eq_iff (sub_pos.mpr hk).ne').2
      rw [add_mul, div_mul_cancel₀ τ (zero_lt_one.trans hk).ne']
      linarith
    have hypow : y ^ Real.conjExponent κ = m ^ β := by
      dsimp [y]
      rw [← Real.rpow_mul hm.le, hye]
    have hc := Real.HolderConjugate.conjExponent hk
    have hyoung := Real.young_inequality_of_nonneg hb hy hc
    rw [hby, hbpow, hypow] at hyoung
    have hsmall : a * m ^ δ ≤ U + m ^ β := hyoung.trans
      (add_le_add (div_le_self (by dsimp [U]; positivity) hk.le)
        (div_le_self (Real.rpow_nonneg hm.le β) hc.symm.lt.le))
    have hUeq : U * m ^ τ = a ^ κ := div_mul_cancel₀ _ hmp.ne'
    have hUA : U ≤ 2 * A := (mul_le_mul_iff_right₀ hmp).mp (by
      nlinarith [mul_le_mul_of_nonneg_left hmt hA])
    have ham : a ≤ a * m ^ δ := le_mul_of_one_le_right ha hmd
    change a * (m ^ δ + 1) ≤ 4 * (A + B)
    dsimp [B]
    nlinarith [Real.rpow_nonneg hm.le β]

/-- Rescaling Young's inequality gives a freely chosen density coefficient. -/
theorem congestion_cross_young_parameter {α β τ a m θ : ℝ} (hα : 1 < α)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hm : 0 < m) (hθ : 0 < θ) :
    a * (m ^ (β - β / α) + 1) ≤
      4 * (a ^ (α * (1 + τ / β)) /
        (θ ^ (α * (1 + τ / β) - 1) * (m ^ τ + 1)) + θ * (m ^ β + 1)) := by
  have h := mul_le_mul_of_nonneg_left
    (congestion_cross_young hα hβ hτ (div_nonneg ha hθ.le) hm) hθ.le
  have hpow : θ ^ (α * (1 + τ / β)) =
      θ ^ (α * (1 + τ / β) - 1) * θ := by
    simpa only [sub_add_cancel] using
      Real.rpow_add_one hθ.ne' (α * (1 + τ / β) - 1)
  rw [Real.div_rpow ha hθ.le, hpow] at h
  convert h using 1 <;>
    field_simp [(Real.rpow_pos_of_pos hθ (α * (1 + τ / β) - 1)).ne', hθ.ne']

/-- Congestion growth implies the simple-power lower bound with a uniform explicit constant. -/
theorem hamiltonian_hierarchy {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    let C₁ : ℝ := max
      (hcong.C / (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ)))
      (hcong.C + 1 / hcong.C)
    0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      ‖p‖ ^ hcong.α / C₁ - C₁ * (m ^ hcong.β + 1) ≤ H x p m := by
  let a : ℝ := (2 : ℝ) ^ (-hcong.β / (hcong.β + hcong.τ))
  let C₁ : ℝ := max (hcong.C / a) (hcong.C + 1 / hcong.C)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hC₁ : 0 < C₁ := (div_pos hcong.hC ha).trans_le (le_max_left _ _)
  refine ⟨hC₁, ?_⟩
  filter_upwards [hcong.H_lower] with x hx
  intro p m hm
  have hB : 0 ≤ m ^ hcong.β + 1 := by positivity
  have hp : 0 ≤ ‖p‖ ^ hcong.α := by positivity
  have hy := congestion_hierarchy_inequality (zero_lt_one.trans hcong.hα)
    hcong.hβ hcong.hτ.1 (norm_nonneg p) hm
  have hy' := div_le_div_of_nonneg_right hy hcong.hC.le
  have he : (‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (m ^ hcong.τ + 1)) / hcong.C =
      (1 / hcong.C) * (1 / (m ^ hcong.τ + 1)) *
        ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by ring
  have hcoeff : ‖p‖ ^ hcong.α / C₁ ≤ a * ‖p‖ ^ hcong.α / hcong.C := by
    calc
      _ ≤ ‖p‖ ^ hcong.α / (hcong.C / a) :=
        div_le_div_of_nonneg_left hp (div_pos hcong.hC ha) (le_max_left _ _)
      _ = _ := by field_simp
  have herror := mul_le_mul_of_nonneg_right
    (show hcong.C + 1 / hcong.C ≤ C₁ from le_max_right _ _) hB
  have hlow := hx p m hm
  change a * ‖p‖ ^ hcong.α / hcong.C ≤ _ at hy'
  rw [add_div, he] at hy'
  change ‖p‖ ^ hcong.α / C₁ - C₁ * (m ^ hcong.β + 1) ≤ H x p m
  simp only [div_eq_mul_inv] at hcoeff hy' herror hlow ⊢
  nlinarith

/-- Convexity and the zero-momentum upper bound give the Lagrangian lower bound. -/
theorem lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      m ^ hcong.β / hcong.C - hcong.C ≤
        dotProduct (DpH x p m) p - H x p m := by
  filter_upwards [SimplePower.hamiltonian_supporting hmon,
    hcong.H_zero_momentum_upper] with x hs hz
  intro p m hm
  have hs' := hs p 0 m hm
  simp only [zero_sub, dotProduct_neg] at hs'
  have hz' := hz m hm
  rw [neg_div] at hz'
  linarith

/-- At density one, both the zero-momentum Hamiltonian and its derivative are bounded. -/
theorem base_point_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, |H x 0 1| ≤ 2 * hcong.C ∧
      ‖DpH x 0 1‖ ≤ 2 * hcong.C := by
  have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  filter_upwards [hcong.H_lower, hcong.H_zero_momentum_upper, hcong.DpH_upper]
    with x hl hz hd
  have hl' := hl 0 1 zero_lt_one
  have hz' := hz 1 zero_lt_one
  have hd' := hd 0 1 zero_lt_one
  simp only [norm_zero, Real.zero_rpow (by linarith :
    hcong.α * (1 + hcong.τ / hcong.β) ≠ 0), Real.one_rpow,
    mul_zero, zero_sub] at hl'
  simp only [Real.one_rpow, neg_div] at hz'
  simp only [norm_zero, Real.zero_rpow (by linarith :
    hcong.α * (1 + hcong.τ / hcong.β) - 1 ≠ 0), Real.one_rpow,
    mul_zero, zero_add, div_one] at hd'
  refine ⟨abs_le.mpr ⟨by linarith, ?_⟩, by linarith⟩
  have : 0 < 1 / hcong.C := one_div_pos.mpr hcong.hC
  linarith [hcong.hC]

/-- An upper estimate retaining the mixed density-momentum term before Young absorption. -/
theorem hamiltonian_upper_unabsorbed {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ -(m ^ hcong.β) / hcong.C + hcong.C +
        ((d : ℝ) * hcong.C) * (1 / m + 1 / m ^ hcong.τ) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) +
        ((d : ℝ) * hcong.C) *
          (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * ‖p‖ := by
  filter_upwards [SimplePower.hamiltonian_supporting hmon,
    hcong.H_zero_momentum_upper, hcong.DpH_upper] with x hs hz hd
  intro p m hm
  have hs' := hs p 0 m hm
  simp only [zero_sub, dotProduct_neg] at hs'
  have hbound := (SimplePower.abs_dotProduct_le (DpH x p m) p).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd p m hm) (Nat.cast_nonneg d)) (norm_nonneg p))
  have hp : ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) * ‖p‖ =
      ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by
    have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
    simpa only [sub_add_cancel] using (Real.rpow_add_one' (norm_nonneg p)
      (by linarith : hcong.α * (1 + hcong.τ / hcong.β) - 1 + 1 ≠ 0)).symm
  have he : (d : ℝ) *
      (hcong.C * (1 / m + 1 / m ^ hcong.τ) *
        ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) +
        hcong.C * (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m)) * ‖p‖ =
      ((d : ℝ) * hcong.C) * (1 / m + 1 / m ^ hcong.τ) *
        ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) +
      ((d : ℝ) * hcong.C) *
        (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * ‖p‖ := by
    rw [mul_add, add_mul]
    rw [show (d : ℝ) * (hcong.C * (1 / m + 1 / m ^ hcong.τ) *
      ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1)) * ‖p‖ =
      ((d : ℝ) * hcong.C) * (1 / m + 1 / m ^ hcong.τ) *
        (‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) * ‖p‖) by ring, hp]
    ring
  rw [he] at hbound
  linarith [hz m hm, le_abs_self (dotProduct (DpH x p m) p)]

/-- Young absorption preserves a negative density power in the Hamiltonian upper bound. -/
theorem hamiltonian_upper {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      H x p m ≤ C₂ * (1 / m + 1 / m ^ hcong.τ) *
        (‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) + 1) - m ^ hcong.β / C₂ := by
  let C := hcong.C
  let k := (d : ℝ) * C
  let κ := hcong.α * (1 + hcong.τ / hcong.β)
  have hC : 0 < C := hcong.hC
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg d) hC.le
  have hκ : 1 < κ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  let θ := 1 / (8 * (k + 1) * C)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let T := θ ^ (κ - 1)
  have hT : 0 < T := Real.rpow_pos_of_pos hθ _
  have hθsmall : 4 * k * θ ≤ 1 / (2 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
    have he : (4 * k * θ) * (2 * C) = k / (k + 1) := by
      dsimp [θ]
      field_simp
      ring
    rw [he]
    exact (div_le_one (by positivity : 0 < k + 1)).mpr (by linarith)
  let D := C + 4 * k * θ
  have hD : 0 < D := by dsimp [D]; positivity
  let η := 1 / (4 * C * D)
  have hη : 0 < η := by dsimp [η]; positivity
  let E := η ^ (1 / hcong.β)
  have hE : 0 < E := Real.rpow_pos_of_pos hη _
  let K := 2 * k + 4 * k / T + D / E
  let C₂ := max (4 * C) K
  have hC₂ : 0 < C₂ := (by positivity : 0 < 4 * C).trans_le (le_max_left _ _)
  refine ⟨C₂, hC₂, ?_⟩
  filter_upwards [hamiltonian_upper_unabsorbed hmon hcong] with x hu
  intro p m hm
  let a := ‖p‖
  let P := a ^ κ
  let B := m ^ hcong.β
  let S := 1 / m + 1 / m ^ hcong.τ
  have ha : 0 ≤ a := norm_nonneg p
  have hP : 0 ≤ P := Real.rpow_nonneg ha _
  have hB : 0 ≤ B := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hweight : 1 / (m ^ hcong.τ + 1) ≤ S := by
    calc
      _ ≤ 1 / m ^ hcong.τ := one_div_le_one_div_of_le
        (Real.rpow_pos_of_pos hm _) (by linarith)
      _ ≤ S := le_add_of_nonneg_left (by positivity)
  have hlin : a ≤ P + 1 := by
    by_cases ha1 : a ≤ 1
    · linarith
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha1) hκ.le
      rw [Real.rpow_one] at hh
      linarith
  have hcross := congestion_cross_young_parameter hcong.hα hcong.hβ hcong.hτ.1
    ha hm hθ
  change a * (m ^ (hcong.β - hcong.β / hcong.α) + 1) ≤
    4 * (P / (T * (m ^ hcong.τ + 1)) + θ * (B + 1)) at hcross
  have hfrac : P / (T * (m ^ hcong.τ + 1)) ≤ (1 / T) * S * (P + 1) := by
    calc
      _ = (1 / T) * (1 / (m ^ hcong.τ + 1)) * P := by
        field_simp
      _ ≤ (1 / T) * S * (P + 1) := by
        gcongr
        linarith
  have hrec : k / m * a ≤ k * S * (P + 1) := by
    calc
      _ = k * (1 / m) * a := by ring
      _ ≤ k * S * (P + 1) := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  have hterm : k * (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * a ≤
      (4 * k / T + k) * S * (P + 1) + 4 * k * θ * (B + 1) := by
    have hc := mul_le_mul_of_nonneg_left hcross hk
    have hf := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 4 * k)
    have he : k * (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * a =
        k * (a * (m ^ (hcong.β - hcong.β / hcong.α) + 1)) + k / m * a - k * a := by
      ring
    rw [he]
    have hnonneg : 0 ≤ k * a := mul_nonneg hk ha
    simp only [div_eq_mul_inv] at hc hf hrec ⊢
    nlinarith only [hc, hf, hrec, hnonneg]
  have hu' := hu p m hm
  change H x p m ≤ -B / C + C + k * S * P +
    k * (m ^ (hcong.β - hcong.β / hcong.α) + 1 / m) * a at hu'
  rw [neg_div] at hu'
  have hupper : H x p m ≤ (2 * k + 4 * k / T) * S * (P + 1) + D - B / (2 * C) := by
    have hb := mul_le_mul_of_nonneg_right hθsmall hB
    have hs : k * S * P ≤ k * S * (P + 1) := by
      gcongr
      linarith
    have hsplit : B / C = 2 * (B / (2 * C)) := by ring
    dsimp only [D]
    simp only [div_eq_mul_inv] at hterm hb hs hu' hsplit ⊢
    nlinarith only [hterm, hb, hs, hu', hsplit]
  have hconstant : D ≤ (D / E) * S * (P + 1) + B / (4 * C) := by
    have hr := mul_le_mul_of_nonneg_left (reciprocal_young hcong.hβ hη hm) hD.le
    have he : D * (1 / (E * m) + η * B) = (D / E) * (1 / m) + B / (4 * C) := by
      dsimp [η]
      field_simp
    change D * 1 ≤ D * (1 / (E * m) + η * B) at hr
    rw [mul_one, he] at hr
    apply hr.trans
    apply add_le_add _ le_rfl
    calc
      (D / E) * (1 / m) ≤ (D / E) * S :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
          (div_nonneg hD.le hE.le)
      _ ≤ (D / E) * S * (P + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
  have hfinal : H x p m ≤ K * S * (P + 1) - B / (4 * C) := by
    have hsplit : B / (2 * C) = 2 * (B / (4 * C)) := by ring
    dsimp only [K]
    nlinarith only [hupper, hconstant, hsplit]
  have hcoeff : K * S * (P + 1) ≤ C₂ * S * (P + 1) := by
    gcongr
    exact le_max_right _ _
  have hden : B / C₂ ≤ B / (4 * C) :=
    div_le_div_of_nonneg_left hB (by positivity) (le_max_left _ _)
  change H x p m ≤ C₂ * S * (P + 1) - B / C₂
  linarith

end Papers.FerreiraGomesUcer2025.Congestion
