/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Correction
import Papers.FerreiraGomesUcer2025.Congestion.Regularized
import Papers.FerreiraGomesUcer2025.SimplePower.Boundary

/-!
# Density tests and the Hamilton–Jacobi boundary inequality

Tests with unchanged value function remove the regularizer and all flux terms.
The boundary lemmas identify the challenge's extended Hamiltonian whenever the
positive-density values at the momentum under consideration have a finite bound.
They do not assume a global finite extension for congestion Hamiltonians.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- A bounded antitone Hamiltonian has the finite extension already defined for
simple-power growth; the identification needs no simple-power growth assumption. -/
theorem hext_eq_coe_Hfin_of_bddAbove {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d)
    (ha : AntitoneOn (H x p) (Ioi 0)) (hb : BddAbove (H x p '' Ioi 0)) (m : ℝ) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ) := by
  by_cases hm : 0 < m
  · simp [Hext, SimplePower.Hfin, hm]
  · have hlim : Tendsto (H x p) (𝓝[>] (0 : ℝ))
        (𝓝 (SimplePower.Hfin H x p 0)) := by
      simpa [SimplePower.Hfin] using ha.tendsto_nhdsGT hb
    have ht := WithTop.continuous_coe.continuousAt.tendsto.comp hlim
    have he := Classical.epsilon_spec (show ∃ L : WithTop ℝ,
        Tendsto (fun a : ℝ => (H x p a : WithTop ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L) from
      ⟨(SimplePower.Hfin H x p 0 : WithTop ℝ), ht⟩)
    simpa [Hext, SimplePower.Hfin, hm] using tendsto_nhds_unique he ht

/-- Bounds above the given nonnegative density yield a finite extended value and
the same upper bound, including at zero density. -/
theorem hext_eq_coe_Hfin_and_le_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m b : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → H x p a ≤ b) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ) ∧
      SimplePower.Hfin H x p m ≤ b := by
  rcases hm.eq_or_lt with rfl | hm
  · have hbound : BddAbove (H x p '' Ioi 0) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact hb a ha ha.le
    refine ⟨hext_eq_coe_Hfin_of_bddAbove x p ha hbound 0, ?_⟩
    simp only [SimplePower.Hfin, lt_self_iff_false, ite_false]
    apply csSup_le (Set.Nonempty.image _ ⟨(1 : ℝ), by norm_num⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact hb a ha ha.le
  · exact ⟨by simp [Hext, SimplePower.Hfin, hm], by
      simpa [SimplePower.Hfin, hm] using hb m hm le_rfl⟩

/-- Positive density truncations converge to the finite Hamiltonian whenever the
positive-density values above the original density have a finite bound. -/
theorem tendsto_hamiltonian_truncation_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m b : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → H x p a ≤ b) :
    Tendsto (fun δ : ℝ => H x p (max m δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (SimplePower.Hfin H x p m)) := by
  rcases hm.eq_or_lt with rfl | hm
  · have hbound : BddAbove (H x p '' Ioi 0) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact hb a ha ha.le
    have ht : Tendsto (H x p) (𝓝[>] (0 : ℝ))
        (𝓝 (SimplePower.Hfin H x p 0)) := by
      simpa [SimplePower.Hfin] using ha.tendsto_nhdsGT hbound
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [max_eq_right hδ.le]
  · rw [SimplePower.Hfin_of_pos H x p hm]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_lt_nhds hm).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with δ hδ
    rw [max_eq_left hδ.le]

/-- The finite extension along measurable fields is measurable when the needed
upper bound holds only at the chosen momentum and above the chosen density. -/
theorem aestronglyMeasurable_Hfin_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) {m b : Field d} {Du : Gradient d}
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ b x) :
    AEStronglyMeasurable (fun x => SimplePower.Hfin H x (Du x) (m x))
      (cubeMeasure d) := by
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hseq (n : ℕ) : AEStronglyMeasurable
      (fun x => H x (Du x) (max (m x) (step n))) (cubeMeasure d) := by
    apply SimplePower.aestronglyMeasurable_hamiltonian hmon.toRegularityH
      (hm.aemeasurable.max aemeasurable_const).aestronglyMeasurable hDu
    filter_upwards with x
    exact lt_max_of_lt_right (by dsimp [step]; positivity)
  apply aestronglyMeasurable_of_tendsto_ae atTop hseq
  have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with n
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  filter_upwards [hmnonneg, hbound, SimplePower.hamiltonian_antitone hmon]
    with x hmx hbx hax
  exact (tendsto_hamiltonian_truncation_of_density_bounds x (Du x)
    hmx (hax (Du x)) hbx).comp hstep

/-- The literal congestion lower bound passes to the finite value at zero density
where a finite upper bound has been established along the chosen fields. -/
theorem hamiltonian_fin_lower_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m b : Field d} {Du : Gradient d}
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ b x) :
    ∀ᵐ x ∂cubeMeasure d,
      (1 / hcong.C) * (1 / (m x ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) -
          hcong.C * (m x ^ hcong.β + 1) ≤
            SimplePower.Hfin H x (Du x) (m x) := by
  filter_upwards [hmnonneg, hbound, SimplePower.hamiltonian_antitone hmon,
    hcong.H_lower] with x hmx hbx hax hlx
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hmax : Tendsto (fun δ : ℝ => max (m x) δ) (𝓝[>] (0 : ℝ)) (𝓝 (m x)) := by
    simpa only [max_eq_left hmx] using ((tendsto_const_nhds (x := m x)).max hid)
  have hτ := (Real.continuous_rpow_const hcong.hτ.1).tendsto (m x)
  have hβ := (Real.continuous_rpow_const hcong.hβ.le).tendsto (m x)
  have hden : m x ^ hcong.τ + 1 ≠ 0 := by positivity
  have hlow : Tendsto (fun δ : ℝ => (1 / hcong.C) *
      (1 / ((max (m x) δ) ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) -
          hcong.C * ((max (m x) δ) ^ hcong.β + 1)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / hcong.C) * (1 / (m x ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) -
          hcong.C * (m x ^ hcong.β + 1))) :=
    (((tendsto_const_nhds.mul
      (tendsto_const_nhds.div (hτ.add_const 1) hden)).mul_const
        (‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)))).sub
          ((hβ.add_const 1).const_mul hcong.C)).comp hmax
  apply le_of_tendsto_of_tendsto hlow
    (tendsto_hamiltonian_truncation_of_density_bounds x (Du x)
      hmx (hax (Du x)) hbx)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hlx (Du x) (max (m x) δ) (lt_max_of_lt_right hδ)

private instance cubeMeasure_finite_hj (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- A Hamilton–Jacobi upper bound above the density puts the finite Hamiltonian
in the dual density space, including on the zero-density set. -/
theorem memLp_Hfin_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    MemLp (fun x => SimplePower.Hfin H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  have hmp : MemLp (fun x => ‖m x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    simpa only [ENNReal.toReal_ofReal hcong.hβ.le,
      ← ENNReal.ofReal_div_of_pos hcong.hβ, betaBar, betaBar'] using
        hm.norm_rpow_div (ENNReal.ofReal hcong.β)
  have hmajor := (((hmp.add (memLp_const 1)).const_mul hcong.C).add hu.norm).add hV.norm
  apply hmajor.mono' (aestronglyMeasurable_Hfin_of_density_bounds hmon
    hm.aestronglyMeasurable hDu hmnonneg hbound)
  filter_upwards [hmnonneg, hbound, SimplePower.hamiltonian_antitone hmon,
    hamiltonian_fin_lower_of_density_bounds hmon hcong hmnonneg hbound]
      with x hmx hbx hax hlx
  have hupp := (hext_eq_coe_Hfin_and_le_of_density_bounds x (Du x)
    hmx (hax (Du x)) hbx).2
  have hC := hcong.hC
  have hpos : 0 ≤ (1 / hcong.C) * (1 / (m x ^ hcong.τ + 1)) *
      ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by positivity
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hmx]
  apply abs_le.mpr
  constructor
  · linarith [abs_nonneg (u x), abs_nonneg (V x)]
  · have hpow : 0 ≤ hcong.C * (m x ^ hcong.β + 1) := by positivity
    linarith [neg_le_abs (u x), le_abs_self (V x)]

/-- The same upper bound and the congestion lower bound give the extra weighted
momentum integrability needed by the congestion domain. -/
theorem memLp_weightedEnergy_of_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (m x ^ hcong.τ + 1)) (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  have hmp : MemLp (fun x => ‖m x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    simpa only [ENNReal.toReal_ofReal hcong.hβ.le,
      ← ENNReal.ofReal_div_of_pos hcong.hβ, betaBar, betaBar'] using
        hm.norm_rpow_div (ENNReal.ofReal hcong.β)
  have hmajor := ((((hmp.add (memLp_const 1)).const_mul hcong.C).add hu.norm).add
    hV.norm).const_mul hcong.C
  have hmeas : AEStronglyMeasurable
      (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (m x ^ hcong.τ + 1)) (cubeMeasure d) :=
    ((hDu.norm.aemeasurable.pow_const _).div
      ((hm.aestronglyMeasurable.aemeasurable.pow_const _).add_const 1)).aestronglyMeasurable
  apply hmajor.mono' hmeas
  filter_upwards [hmnonneg, hbound, SimplePower.hamiltonian_antitone hmon,
    hamiltonian_fin_lower_of_density_bounds hmon hcong hmnonneg hbound]
      with x hmx hbx hax hlx
  have hupp := (hext_eq_coe_Hfin_and_le_of_density_bounds x (Du x)
    hmx (hax (Du x)) hbx).2
  have hC := hcong.hC
  have heq : (1 / hcong.C) * (1 / (m x ^ hcong.τ + 1)) *
      ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) =
      (‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (m x ^ hcong.τ + 1)) / hcong.C := by ring
  rw [heq] at hlx
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hmx]
  rw [abs_of_nonneg (by positivity)]
  rw [mul_comm hcong.C]
  apply (div_le_iff₀ hC).mp
  nlinarith [neg_le_abs (u x), le_abs_self (V x)]

/-- Countably many reciprocal residual bounds imply the exact extended-real
Hamilton–Jacobi inequality, with a finite value at zero density as well. -/
theorem hext_le_of_reciprocal_density_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ} (x p : Point d) {m u V : ℝ}
    (hm : 0 ≤ m) (ha : AntitoneOn (H x p) (Ioi 0))
    (hb : ∀ n : ℕ, ∀ a : ℝ, 0 < a → m ≤ a →
      u + H x p a - V ≤ 1 / ((n : ℝ) + 1)) :
    Hext H x p m = (SimplePower.Hfin H x p m : WithTop ℝ) ∧
      Hext H x p m ≤ ((V - u : ℝ) : WithTop ℝ) := by
  have hbound : ∀ a : ℝ, 0 < a → m ≤ a → H x p a ≤ V - u := by
    intro a ha hma
    have hres : u + H x p a - V ≤ 0 :=
      ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => hb n a ha hma)
    linarith
  obtain ⟨heq, hle⟩ := hext_eq_coe_Hfin_and_le_of_density_bounds x p hm ha hbound
  refine ⟨heq, ?_⟩
  rw [heq]
  exact WithTop.coe_le_coe.mpr hle

/-- If all reciprocal-level minimal corrections equal the original density, the
extended Hamiltonian is finite and satisfies the Hamilton–Jacobi inequality. -/
theorem hext_inequality_of_minimalCorrection_eq {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hcorr : ∀ n : ℕ, (fun x => minimalCorrection
      (fun a => u x + H x (Du x) a - V x) (m x) (1 / ((n : ℝ) + 1)))
        =ᵐ[cubeMeasure d] m) :
    ∀ᵐ x ∂cubeMeasure d,
      Hext H x (Du x) (m x) = (SimplePower.Hfin H x (Du x) (m x) : WithTop ℝ) ∧
      Hext H x (Du x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ) := by
  filter_upwards [hm, ae_all_iff.mpr hcorr, SimplePower.hamiltonian_antitone hmon,
    hmon.continuous_H_pm, hamiltonian_sublevel_nonempty hmon hcong]
      with x hmx hcx hax hHx hnex
  apply hext_le_of_reciprocal_density_bounds x (Du x) hmx (hax (Du x))
  have ha : AntitoneOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) := by
    intro a ha b hb hab
    dsimp only
    linarith [hax (Du x) ha hb hab]
  have hc : ContinuousOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) := by
    have hH : ContinuousOn (fun a : ℝ => H x (Du x) a) (Ioi 0) :=
      hHx.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ha => ha)
    exact (continuousOn_const.add hH).sub continuousOn_const
  intro n a ha' hma
  have hle : minimalCorrection (fun a => u x + H x (Du x) a - V x)
      (m x) (1 / ((n : ℝ) + 1)) ≤ a := by rw [hcx n]; exact hma
  exact ((minimalCorrection_le_iff
    (hnex (Du x) (m x) (u x) (V x) (1 / ((n : ℝ) + 1))) ha hc ha').mp hle).2

/-- The truncated residual product has the correction-gap limit. At zero
density both a lower and an upper bound are used to prove convergence. -/
theorem truncated_residual_tendsto {g : ℝ → ℝ} {m μ k L : ℝ}
    (hm : 0 ≤ m) (hμ : m ≤ μ)
    (hupper : ∀ a : ℝ, 0 < a → μ ≤ a → g a ≤ k)
    (hlower : ∀ a : ℝ, 0 < a → a ≤ 1 → L ≤ g a)
    (hlevel : m < μ → g μ = k) :
    Tendsto (fun δ : ℝ => g (max μ δ) * (max μ δ - m))
      (𝓝[>] (0 : ℝ)) (𝓝 (k * (μ - m))) := by
  by_cases hpos : 0 < μ
  · have heq : g μ * (μ - m) = k * (μ - m) := by
      rcases hμ.eq_or_lt with h | h
      · simp [← h]
      · rw [hlevel h]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_lt_nhds hpos).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with δ hδ
    rw [max_eq_left hδ.le, heq]
  · have hμzero : μ = 0 := le_antisymm (le_of_not_gt hpos) (hm.trans hμ)
    have hmzero : m = 0 := le_antisymm (hμ.trans_eq hμzero) hm
    subst μ
    subst m
    simp only [sub_zero, mul_zero]
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      nhdsWithin_le_nhds
    have hlo : Tendsto (fun δ : ℝ => L * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.const_mul L
    have hhi : Tendsto (fun δ : ℝ => k * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hid.const_mul k
    apply hlo.squeeze' hhi
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds zero_lt_one).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with δ hδ hδone
      rw [max_eq_right hδ.le]
      exact mul_le_mul_of_nonneg_right (hlower δ hδ hδone.le) hδ.le
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [max_eq_right hδ.le]
      exact mul_le_mul_of_nonneg_right (hupper δ hδ hδ.le) hδ.le

/-- The actual congestion correction has the required residual-product limit,
including where the correction and the original density both vanish. -/
theorem minimalCorrection_residual_tendsto {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d}
    (hm : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) (k : ℝ) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      Tendsto (fun δ : ℝ => (u x + H x (Du x) (max μ δ) - V x) *
        (max μ δ - m x)) (𝓝[>] (0 : ℝ)) (𝓝 (k * (μ - m x))) := by
  filter_upwards [hm, SimplePower.hamiltonian_antitone hmon, hmon.continuous_H_pm,
    hamiltonian_sublevel_nonempty hmon hcong, hcong.H_lower]
      with x hmx hax hHx hnex hlow
  let g : ℝ → ℝ := fun a => u x + H x (Du x) a - V x
  have hne := hnex (Du x) (m x) (u x) (V x) k
  have ha : AntitoneOn g (Ioi 0) := by
    intro a ha b hb hab
    dsimp only [g]
    linarith [hax (Du x) ha hb hab]
  have hc : ContinuousOn g (Ioi 0) := by
    have hH : ContinuousOn (fun a : ℝ => H x (Du x) a) (Ioi 0) :=
      hHx.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ha => ha)
    exact (continuousOn_const.add hH).sub continuousOn_const
  apply truncated_residual_tendsto (g := g) (L := u x - V x - 2 * hcong.C)
    hmx (le_minimalCorrection hne)
  · intro a ha' hma
    exact ((minimalCorrection_le_iff hne ha hc ha').mp hma).2
  · intro a ha' haone
    have hH := hlow (Du x) a ha'
    have hapow : a ^ hcong.β ≤ 1 := Real.rpow_le_one ha'.le haone hcong.hβ.le
    have hC := hcong.hC
    have hp : 0 ≤ (1 / hcong.C) * (1 / (a ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by
      positivity
    dsimp only [g]
    nlinarith
  · exact minimalCorrection_eq_level hmx hne ha hc

/-- Dominated convergence turns nonpositive test integrals into equality of a
density and its nonnegative correction. Integrability of the gap is explicit. -/
theorem density_eq_of_dominated_tests {d : ℕ} {m μ : Field d} {k : ℝ}
    (hk : 0 < k)
    (hgap : Integrable (fun x => μ x - m x) (cubeMeasure d))
    (horder : ∀ᵐ x ∂cubeMeasure d, m x ≤ μ x)
    {F : ℕ → Field d} {bound : Field d}
    (hF : ∀ n, AEStronglyMeasurable (F n) (cubeMeasure d))
    (hbound : Integrable bound (cubeMeasure d))
    (hdom : ∀ n, ∀ᵐ x ∂cubeMeasure d, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂cubeMeasure d,
      Tendsto (fun n => F n x) atTop (𝓝 (k * (μ x - m x))))
    (htest : ∀ n, (∫ x, F n x ∂cubeMeasure d) ≤ 0) :
    μ =ᵐ[cubeMeasure d] m := by
  have hI : (∫ x, k * (μ x - m x) ∂cubeMeasure d) ≤ 0 :=
    le_of_tendsto (tendsto_integral_of_dominated_convergence bound hF hbound hdom hlim)
      (Eventually.of_forall htest)
  have hnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ k * (μ x - m x) :=
    horder.mono fun _ hx => mul_nonneg hk.le (sub_nonneg.mpr hx)
  have hzero : (∫ x, k * (μ x - m x) ∂cubeMeasure d) = 0 :=
    le_antisymm hI (integral_nonneg_of_ae hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hgap.const_mul k)).mp hzero
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk.ne')

/-- A weak variational test with the same value function has an integrable
density residual and nonpositive integral. The regularization parameter cancels. -/
theorem same_value_density_test {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w v : X hcong} (hv : v ∈ Kc hcong) (hvalue : v.2 = w.2)
    (hvi : ∀ z ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV ε z (z - w)) :
    let f : Field d := fun x => (valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong v x) - V x) *
        (densityRep hcong v x - densityRep hcong w x)
    Integrable f (cubeMeasure d) ∧ (∫ x, f x ∂cubeMeasure d) ≤ 0 := by
  let f : Field d := fun x => (valueRep hcong w x +
    H x (gradientRep hcong w x) (densityRep hcong v x) - V x) *
      (densityRep hcong v x - densityRep hcong w x)
  let g : Field d := fun x => (-valueRep hcong v x -
    H x (gradientRep hcong v x) (densityRep hcong v x) + V x) *
      densityRep hcong (v - w) x +
    dotProduct (J x (gradientRep hcong v x) (densityRep hcong v x))
      (gradientRep hcong (v - w) x) +
    (densityRep hcong v x - 1) * valueRep hcong (v - w) x
  have hvalues : valueRep hcong v = valueRep hcong w :=
    congrArg (fun z => SimplePower.valueRep (spaceData hcong) (w.1, z)) hvalue
  have hgrads : gradientRep hcong v = gradientRep hcong w :=
    congrArg (fun z => SimplePower.gradientRep (spaceData hcong) (w.1, z)) hvalue
  have heq : g =ᵐ[cubeMeasure d] -f := by
    filter_upwards [SimplePower.densityRep_sub (spaceData hcong) v w,
      SimplePower.valueRep_sub (spaceData hcong) v w,
      SimplePower.gradientRep_sub (spaceData hcong) v w] with x hm hu hp
    change densityRep hcong (v - w) x =
      densityRep hcong v x - densityRep hcong w x at hm
    change valueRep hcong (v - w) x =
      valueRep hcong v x - valueRep hcong w x at hu
    change gradientRep hcong (v - w) x =
      gradientRep hcong v x - gradientRep hcong w x at hp
    dsimp only [g, f, Pi.neg_apply]
    rw [hm, hu, hp, hvalues, hgrads]
    simp only [sub_self, dotProduct_zero, mul_zero, add_zero]
    ring
  have hg : Integrable g (cubeMeasure d) :=
    integrable_operator_integrand hmon hcong hV hv (v - w)
  have hf : Integrable f (cubeMeasure d) := by
    simpa only [neg_neg] using (hg.congr heq).neg
  refine ⟨hf, ?_⟩
  have ht := hvi v hv
  change 0 ≤ Ac hmon hcong hV v (v - w) +
    ε * SimplePower.valueRegularizer (spaceData hcong) v (v - w) at ht
  rw [SimplePower.valueRegularizer_apply] at ht
  simp only [Prod.snd_sub, hvalue, sub_self, map_zero, mul_zero, add_zero] at ht
  rw [Ac_apply hmon hcong hV hv] at ht
  change 0 ≤ ∫ x, g x ∂cubeMeasure d at ht
  rw [integral_congr_ae heq] at ht
  simp only [Pi.neg_apply, integral_neg] at ht
  linarith

/-- A weak variational solution equals each of its positive-level minimal corrections. -/
theorem minimalCorrection_eq_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    (fun x => minimalCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k) =ᵐ[cubeMeasure d] densityRep hcong w := by
  let m := densityRep hcong w
  let u := valueRep hcong w
  let Du := gradientRep hcong w
  let μ : Field d := fun x => minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → Field d := fun n x =>
    (u x + H x (Du x) (max (μ x) (step n)) - V x) * (max (μ x) (step n) - m x)
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hDu := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) w)
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have hμ := memLp_hamiltonian_correction hmon hcong hk.le hm hu hV hDu
  have hstep0 (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  have hstep1 (n : ℕ) : step n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hstep0⟩
  have htest (n : ℕ) : Integrable (F n) (cubeMeasure d) ∧
      (∫ x, F n x ∂cubeMeasure d) ≤ 0 := by
    obtain ⟨v, hv, hvalue, hrep⟩ :=
      exists_correction_truncation hmon hcong hV w hk.le (hstep0 n)
    obtain ⟨hf, hle⟩ := same_value_density_test hmon hcong hV hv hvalue hvi
    have heq : (fun x => (valueRep hcong w x +
        H x (gradientRep hcong w x) (densityRep hcong v x) - V x) *
          (densityRep hcong v x - densityRep hcong w x)) =ᵐ[cubeMeasure d] F n := by
      filter_upwards [hrep] with x hx
      dsimp only [F, μ, u, Du, m]
      rw [hx]
    refine ⟨hf.congr heq, ?_⟩
    rwa [integral_congr_ae heq] at hle
  obtain ⟨bound, hbound, hdom⟩ :=
    exists_correction_majorant hmon hcong hk.le hm hu hV hDu
  apply density_eq_of_dominated_tests hk
    ((hμ.sub hm).integrable (densityExponentFact hcong).out)
      (F := F) (bound := bound)
  · filter_upwards [hamiltonian_sublevel_nonempty hmon hcong] with x hx
    exact le_minimalCorrection (hx (Du x) (m x) (u x) (V x) k)
  · exact fun n => (htest n).1.aestronglyMeasurable
  · exact hbound
  · exact fun n => hdom (step n) (hstep0 n) (hstep1 n)
  · filter_upwards [minimalCorrection_residual_tendsto hmon hcong
      (m := m) (u := u) (V := V) (Du := Du) hm0 k] with x hx
    exact hx.comp hstep
  · exact fun n => (htest n).2

/-- The weak inequality bounds the Hamiltonian at every positive density above the solution. -/
theorem hamiltonian_density_bounds_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → densityRep hcong w x ≤ a →
      H x (gradientRep hcong w x) a ≤ V x - valueRep hcong w x := by
  have heq (n : ℕ) := minimalCorrection_eq_of_weak_vi hmon hcong hV hw hvi
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  filter_upwards [ae_all_iff.mpr heq, hamiltonian_sublevel_nonempty hmon hcong,
    SimplePower.hamiltonian_antitone hmon, hmon.continuous_H_pm] with x he hn ha hc
  let g := fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x
  have hganti : AntitoneOn g (Ioi 0) := by
    intro a ha' b hb hab
    dsimp [g]
    linarith [ha (gradientRep hcong w x) ha' hb hab]
  have hgcont : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.add (hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))).sub
        continuousOn_const
  intro a ha' hma
  have hres (n : ℕ) : g a ≤ 1 / ((n : ℝ) + 1) := by
    apply ((minimalCorrection_le_iff
      (hn (gradientRep hcong w x) (densityRep hcong w x)
        (valueRep hcong w x) (V x) (1 / ((n : ℝ) + 1))) hganti hgcont ha').mp ?_).2
    rw [he n]
    exact hma
  have hzero : g a ≤ 0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall hres)
  dsimp [g] at hzero
  linarith

/-- The challenge's Hamilton–Jacobi inequality holds also on the zero-density set. -/
theorem hjb_inequality_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d,
      Hext H x (gradientRep hcong w x) (densityRep hcong w x) ≤
        ((V x - valueRep hcong w x : ℝ) : WithTop ℝ) := by
  apply (hext_inequality_of_minimalCorrection_eq hmon hcong
    (SimplePower.densityRep_nonneg (spaceData hcong) hw) ?_).mono
    (fun _ hx => hx.2)
  intro n
  exact minimalCorrection_eq_of_weak_vi hmon hcong hV hw hvi (by positivity)

/-- At positive solution density the real Hamilton–Jacobi residual is nonpositive. -/
theorem hjb_inequality_pos_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x → valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong w x) - V x ≤ 0 := by
  filter_upwards [hamiltonian_density_bounds_of_weak_vi hmon hcong hV hw hvi] with x hx
  intro hm
  linarith [hx (densityRep hcong w x) hm le_rfl]

/-- A weak solution has dual-density weighted energy and finite Hamiltonian regularity. -/
theorem regularity_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) ∧
    MemLp (fun x => SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) ∧
    (∀ᵐ x ∂cubeMeasure d,
      Hext H x (gradientRep hcong w x) (densityRep hcong w x) =
        (SimplePower.Hfin H x (gradientRep hcong w x) (densityRep hcong w x) : WithTop ℝ)) := by
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hDu : AEStronglyMeasurable (gradientRep hcong w) (cubeMeasure d) :=
    (SimplePower.measurable_gradientRep (spaceData hcong) w).aestronglyMeasurable
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have hb := hamiltonian_density_bounds_of_weak_vi hmon hcong hV hw hvi
  refine ⟨memLp_weightedEnergy_of_density_bounds hmon hcong hm hu hV hDu hm0 hb,
    memLp_Hfin_of_density_bounds hmon hcong hm hu hV hDu hm0 hb, ?_⟩
  filter_upwards [hm0, hb, SimplePower.hamiltonian_antitone hmon] with x hmx hbx hax
  exact (hext_eq_coe_Hfin_and_le_of_density_bounds x (gradientRep hcong w x)
    hmx (hax (gradientRep hcong w x)) hbx).1

end Papers.FerreiraGomesUcer2025.Congestion
