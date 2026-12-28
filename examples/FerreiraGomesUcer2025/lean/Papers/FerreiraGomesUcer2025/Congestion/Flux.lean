/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Convexity
import Papers.FerreiraGomesUcer2025.SimplePower.Integrability

/-!
# Flux under congestion growth

The continuous flux extension need not vanish at zero density. Its growth bound and
nonnegative pairing with momentum follow by taking limits of positive-density bounds.
When `τ = 1`, the factor `1 + m ^ (1 - τ)` equals `2`, including at zero density.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- The extended flux satisfies the congestion growth bound at every nonnegative density. -/
theorem flux_growth {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      ‖J x p m‖ ≤ hcong.C *
        ((1 + m ^ (1 - hcong.τ)) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) +
          m ^ (hcong.β + 1 - hcong.β / hcong.α) + 1) := by
  filter_upwards [hcong.DpH_upper, hcong.flux_extension.tendsto_at_zero] with x hD ht
  have hpos : ∀ p m, 0 < m →
      ‖m • DpH x p m‖ ≤ hcong.C *
        ((1 + m ^ (1 - hcong.τ)) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) +
          m ^ (hcong.β + 1 - hcong.β / hcong.α) + 1) := by
    intro p m hm
    have h := mul_le_mul_of_nonneg_left (hD p m hm) hm.le
    rw [norm_smul, Real.norm_of_nonneg hm.le]
    have he : hcong.β + 1 - hcong.β / hcong.α =
        (hcong.β - hcong.β / hcong.α) + 1 := by ring
    rw [Real.rpow_sub hm, Real.rpow_one, he, Real.rpow_add_one hm.ne']
    have hpowne : m ^ hcong.τ ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    convert h using 1
    field_simp
    ring
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · have he : 0 ≤ hcong.β + 1 - hcong.β / hcong.α := by
      have := div_lt_self hcong.hβ hcong.hα
      linarith
    have hlim₁ := ((Real.continuous_rpow_const (sub_nonneg.mpr hcong.hτ.2)).tendsto
      (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hlim₂ := ((Real.continuous_rpow_const he).tendsto
      (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact le_of_tendsto_of_tendsto (ht p).norm
      ((((hlim₁.const_add 1).mul_const _).add hlim₂).add_const 1 |>.const_mul _)
      (by filter_upwards [self_mem_nhdsWithin] with m hm using hpos p m hm)
  · rw [hcong.flux_extension.J_of_pos x p m hm]
    exact hpos p m hm

/-- The limiting flux has nonnegative pairing with momentum at zero density. -/
theorem flux_zero_dot_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p, 0 ≤ dotProduct (J x p 0) p := by
  filter_upwards [SimplePower.hamiltonian_supporting hmon,
    hcong.H_zero_momentum_upper, hcong.H_lower,
    hcong.flux_extension.tendsto_at_zero] with x hs hz hl ht
  intro p
  have hC := hcong.hC
  have hid : Tendsto (fun m : ℝ => m) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hpow := hid.rpow_const_nhds_zero hcong.hβ
  have hlow := ((hid.mul (hpow.add_const 2)).const_mul (-hcong.C))
  have hdot : Continuous (fun q : Point d => dotProduct q p) :=
    continuous_id.dotProduct continuous_const
  have hhigh := (hdot.tendsto _).comp (ht p)
  have hineq : ∀ᶠ m : ℝ in 𝓝[>] (0 : ℝ),
      -hcong.C * (m * (m ^ hcong.β + 2)) ≤ dotProduct (m • DpH x p m) p := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    have hmpos : 0 < m := hm
    have hsupport := hs p 0 m hm
    simp only [zero_sub, dotProduct_neg] at hsupport
    have hzero : H x 0 m ≤ hcong.C := by
      have hb := hz m hm
      rw [neg_div] at hb
      have := div_nonneg (Real.rpow_nonneg hm.le hcong.β) hcong.hC.le
      linarith
    have hlower : -hcong.C * (m ^ hcong.β + 1) ≤ H x p m := by
      have hb := hl p m hm
      have : 0 ≤ (1 / hcong.C) * (1 / (m ^ hcong.τ + 1)) *
          ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by positivity
      linarith
    rw [smul_dotProduct, smul_eq_mul]
    have hb : -hcong.C * (m ^ hcong.β + 2) ≤ dotProduct (DpH x p m) p := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hb hm.le]
  simpa only [zero_mul, mul_zero] using le_of_tendsto_of_tendsto hlow hhigh hineq

/-- The Lagrangian coercivity bound extends to zero density after multiplication by density. -/
theorem flux_lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hcong.β + 1) / hcong.C - hcong.C * m ≤
        dotProduct (J x p m) p - m * H x p m := by
  filter_upwards [SimplePower.hamiltonian_supporting hmon,
    hcong.H_zero_momentum_upper, flux_zero_dot_nonneg hmon hcong] with x hs hz hzero
  intro p m hm
  rcases hm.eq_or_lt with rfl | hm
  · simpa [Real.zero_rpow (show hcong.β + 1 ≠ 0 by linarith [hcong.hβ])]
      using hzero p
  · have hsupport := hs p 0 m hm
    simp only [zero_sub, dotProduct_neg] at hsupport
    have hb : m ^ hcong.β / hcong.C - hcong.C ≤
        dotProduct (DpH x p m) p - H x p m := by
      have h := hz m hm
      rw [neg_div] at h
      linarith
    rw [hcong.flux_extension.J_of_pos x p m hm, smul_dotProduct, smul_eq_mul,
      Real.rpow_add_one hm.ne']
    have h := mul_le_mul_of_nonneg_left hb hm.le
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith

/-- The extended flux along measurable nonnegative densities and gradients is measurable. -/
theorem aestronglyMeasurable_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hext : ContinuousFluxExtension DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    AEStronglyMeasurable (fun x => J x (Du x) (m x)) (cubeMeasure d) := by
  classical
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let positive : ℕ → Field d := fun n x => if 0 < m x then m x else step n
  have hs : NullMeasurableSet {x | 0 < m x} (cubeMeasure d) :=
    nullMeasurableSet_lt aemeasurable_const hm.aemeasurable
  have hseq : ∀ n, AEStronglyMeasurable
      (fun x => positive n x • DpH x (Du x) (positive n x)) (cubeMeasure d) := by
    intro n
    have hpositive : AEStronglyMeasurable (positive n) (cubeMeasure d) :=
      hm.restrict.piecewise hs aestronglyMeasurable_const
    apply hpositive.smul
    apply SimplePower.aestronglyMeasurable_momentum_derivative hreg hpositive hDu
    filter_upwards with x
    change 0 < if 0 < m x then m x else 1 / ((n : ℝ) + 1)
    split_ifs with hx
    · exact hx
    · positivity
  apply aestronglyMeasurable_of_tendsto_ae atTop hseq
  filter_upwards [hext.tendsto_at_zero, hmnonneg] with x hx hmx
  by_cases hpos : 0 < m x
  · simp [positive, hpos, hext.J_of_pos x (Du x) (m x) hpos]
  · have hmzero : m x = 0 := le_antisymm (le_of_not_gt hpos) hmx
    have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
    simpa [Function.comp_def, positive, hpos, hmzero] using (hx (Du x)).comp hstep

end Papers.FerreiraGomesUcer2025.Congestion
