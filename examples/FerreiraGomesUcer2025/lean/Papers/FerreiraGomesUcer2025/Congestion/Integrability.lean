/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Flux
import Papers.FerreiraGomesUcer2025.Congestion.Growth
import Papers.FerreiraGomesUcer2025.SimplePower.Exponents

/-!
# Integrability under congestion growth

The two flux powers have the dual gradient exponent. Hölder controls the mixed
term, with the endpoint `τ = 1` treated separately so that the density power is
exactly one, including where the density vanishes. On densities bounded away from
zero, the weighted momentum energy also controls the Hamiltonian in the dual
density space.
-/

open MeasureTheory Filter Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- The mixed density and momentum powers match the dual gradient exponent. -/
theorem flux_mixed_exponent {α β τ : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 / Real.conjExponent (gammaBar α β) =
      (1 - τ) / betaBar β + (α * (1 + τ / β) - 1) / gammaBar α β := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hβ1 : β + 1 ≠ 0 := by linarith
  dsimp [Real.conjExponent, gammaBar, betaBar]
  field_simp
  ring

/-- The pure density power also matches the dual gradient exponent. -/
theorem flux_density_exponent {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    1 / Real.conjExponent (gammaBar α β) =
      (β + 1 - β / α) / betaBar β := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hβ1 : β + 1 ≠ 0 := by linarith
  dsimp [Real.conjExponent, gammaBar, betaBar]
  field_simp

private instance cubeMeasure_finite (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

private lemma memLp_norm_power {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} {p r : ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d)) (hr : 0 < r) :
    MemLp (fun x => ‖f x‖ ^ r) (ENNReal.ofReal (p / r)) (cubeMeasure d) := by
  simpa only [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr]
    using hf.norm_rpow_div (ENNReal.ofReal r)

private lemma memLp_flux_majorant {d : ℕ} {α β τ : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hτ : 0 ≤ τ ∧ τ ≤ 1)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar β)) (cubeMeasure d))
    (hp : MemLp Du (ENNReal.ofReal (gammaBar α β)) (cubeMeasure d)) :
    MemLp (fun x => (1 + ‖m x‖ ^ (1 - τ)) *
      ‖Du x‖ ^ (α * (1 + τ / β) - 1) + ‖m x‖ ^ (β + 1 - β / α) + 1)
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) (cubeMeasure d) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hκ : 1 < α * (1 + τ / β) := by
    have hnonneg := div_nonneg hτ.1 hβ.le
    nlinarith
  have hs : 0 < β + 1 - β / α := by
    linarith [div_lt_self hβ hα]
  have hg : 0 < gammaBar α β := zero_lt_one.trans (SimplePower.gammaBar_gt_one hα hβ)
  have hq : 0 < Real.conjExponent (gammaBar α β) :=
    (SimplePower.gammaBar_holderConjugate hα hβ).symm.pos
  have hden := memLp_norm_power hm hs
  have hdeneq : betaBar β / (β + 1 - β / α) =
      Real.conjExponent (gammaBar α β) := by
    apply inv_injective
    simpa only [inv_div, one_div] using (flux_density_exponent hα hβ).symm
  rw [hdeneq] at hden
  have hpower := memLp_norm_power hp (sub_pos.mpr hκ)
  have hincl : Real.conjExponent (gammaBar α β) ≤
      gammaBar α β / (α * (1 + τ / β) - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hκ)).2
    have hi := flux_mixed_exponent (τ := τ) hα hβ
    have hz : 0 ≤ (1 - τ) / betaBar β :=
      div_nonneg (sub_nonneg.mpr hτ.2) (by dsimp [betaBar]; linarith)
    have hh : (α * (1 + τ / β) - 1) / gammaBar α β ≤
        1 / Real.conjExponent (gammaBar α β) := by linarith
    have := (div_le_div_iff₀ hg hq).1 hh
    nlinarith
  have hpower' := hpower.mono_exponent (ENNReal.ofReal_le_ofReal hincl)
  have hmixed : MemLp (fun x => ‖m x‖ ^ (1 - τ) *
      ‖Du x‖ ^ (α * (1 + τ / β) - 1))
      (ENNReal.ofReal (Real.conjExponent (gammaBar α β))) (cubeMeasure d) := by
    rcases hτ.2.eq_or_lt with heq | hlt
    · simpa only [heq, sub_self, Real.rpow_zero, one_mul] using hpower'
    · have hm' := memLp_norm_power hm (sub_pos.mpr hlt)
      have hholder : Real.HolderTriple (betaBar β / (1 - τ))
          (gammaBar α β / (α * (1 + τ / β) - 1))
          (Real.conjExponent (gammaBar α β)) := by
        refine ⟨?_, div_pos (by dsimp [betaBar]; linarith) (sub_pos.mpr hlt),
          div_pos hg (sub_pos.mpr hκ)⟩
        simpa only [inv_div, one_div] using (flux_mixed_exponent (τ := τ) hα hβ).symm
      let := hholder.ennrealOfReal
      exact hm'.fun_mul hpower
  convert (((hpower'.add hmixed).add hden).add (memLp_const 1)) using 1
  funext x
  simp only [Pi.add_apply]
  ring

/-- The whole extended flux belongs to the dual gradient space. -/
theorem memLp_flux {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => J x (Du x) (m x))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) (cubeMeasure d) := by
  have hp := MemLp.of_eval hDu
  have hmeas := aestronglyMeasurable_flux hreg hcong.flux_extension
    hm.aestronglyMeasurable hp.aestronglyMeasurable hmnonneg
  apply ((memLp_flux_majorant hcong.hα hcong.hβ hcong.hτ hm hp).const_mul
    hcong.C).mono' hmeas
  filter_upwards [flux_growth hcong, hmnonneg] with x hx hmx
  simpa only [Real.norm_eq_abs, abs_of_nonneg hmx] using hx (Du x) (m x) hmx

/-- Each coordinate of the extended flux has the dual gradient exponent. -/
theorem memLp_flux_component {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) (i : Fin d) :
    MemLp (fun x => J x (Du x) (m x) i)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) (cubeMeasure d) := by
  exact (memLp_flux hreg hcong hm hDu hmnonneg).eval i

/-- Pairing the flux with an admissible gradient is integrable. -/
theorem integrable_flux_dotProduct {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hreg : RegularityH H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hmnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    {Dw : Gradient d}
    (hDw : ∀ i, MemLp (fun x => Dw x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    Integrable (fun x => dotProduct (J x (Du x) (m x)) (Dw x)) (cubeMeasure d) := by
  let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
  exact integrable_finsetSum _ fun i _ =>
    (memLp_flux_component hreg hcong hm hDu hmnonneg i).integrable_mul (hDw i)

/-- A positive density lower bound uniformly bounds the congestion weight. -/
theorem reciprocal_weight_bound {τ c m : ℝ}
    (hτ : 0 ≤ τ ∧ τ ≤ 1) (hc : 0 < c) (hm : c ≤ m) :
    (1 / m + 1 / m ^ τ) * (m ^ τ + 1) ≤ 3 / c + 3 := by
  have hm0 : 0 < m := hc.trans_le hm
  have hp : 0 < m ^ τ := Real.rpow_pos_of_pos hm0 _
  have hinv : 1 / m ≤ 1 / c := one_div_le_one_div_of_le hc hm
  have heq : (1 / m + 1 / m ^ τ) * (m ^ τ + 1) =
      1 + 1 / m + m ^ τ / m + 1 / m ^ τ := by
    field_simp
    ring
  rw [heq]
  have hthree : 3 / c = 3 * (1 / c) := by ring
  rw [hthree]
  by_cases hm1 : m ≤ 1
  · have hp1 : m ^ τ ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hm0.le hm1 hτ.1
    have hmp : m ≤ m ^ τ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hτ.2
    have hratio : m ^ τ / m ≤ 1 / m := div_le_div_of_nonneg_right hp1 hm0.le
    have hpinv : 1 / m ^ τ ≤ 1 / m := one_div_le_one_div_of_le hm0 hmp
    linarith
  · have hm1' : 1 ≤ m := (lt_of_not_ge hm1).le
    have hp1 : 1 ≤ m ^ τ := Real.one_le_rpow hm1' hτ.1
    have hpm : m ^ τ ≤ m := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1' hτ.2
    have hratio : m ^ τ / m ≤ 1 := (div_le_one hm0).2 hpm
    have hpinv : 1 / m ^ τ ≤ 1 := (div_le_one hp).2 hp1
    have hcdiv : 0 ≤ 1 / c := by positivity
    linarith

/-- A positive density lower bound and weighted momentum energy control the Hamiltonian. -/
theorem memLp_hamiltonian {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hDu : ∀ i, MemLp (fun x => Du x i)
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    {c : ℝ} (hc : 0 < c) (hmge : ∀ᵐ x ∂cubeMeasure d, c ≤ m x)
    (henergy : MemLp
      (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (m x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) :
    MemLp (fun x => H x (Du x) (m x))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  obtain ⟨C₂, hC₂, hu⟩ := hamiltonian_upper hmon hcong
  have hmp : ∀ᵐ x ∂cubeMeasure d, 0 < m x := hmge.mono fun _ hx => hc.trans_le hx
  have hH := SimplePower.aestronglyMeasurable_hamiltonian hmon.toRegularityH
    hm.aestronglyMeasurable (MemLp.of_eval hDu).aestronglyMeasurable hmp
  have hmβ : MemLp (fun x => ‖m x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    simpa only [betaBar, betaBar'] using memLp_norm_power hm hcong.hβ
  let B : ℝ := 3 / c + 3
  let K : ℝ := hcong.C + C₂ * B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC := hcong.hC
  apply (((henergy.add hmβ).add (memLp_const 1)).const_mul K).mono' hH
  filter_upwards [hu, hcong.H_lower, hmge] with x hu hl hmge
  have hmx : 0 < m x := hc.trans_le hmge
  let P : ℝ := ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β))
  let M : ℝ := m x ^ hcong.β
  let T : ℝ := m x ^ hcong.τ + 1
  let W : ℝ := 1 / m x + 1 / m x ^ hcong.τ
  let E : ℝ := P / T
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hE : 0 ≤ E := div_nonneg hP hT.le
  have hWT : W * T ≤ B := reciprocal_weight_bound hcong.hτ hc hmge
  have hTone : 1 ≤ T := le_add_of_nonneg_left (Real.rpow_nonneg hmx.le _)
  have hWB : W ≤ B := (le_mul_of_one_le_right hW hTone).trans hWT
  have hweighted : W * (P + 1) ≤ B * (E + 1) := by
    have heq : W * (P + 1) = (W * T) * E + W := by
      dsimp [E]
      field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hWT hE]
  have hupper : H x (Du x) (m x) ≤ C₂ * B * (E + 1) := by
    have hh := hu (Du x) (m x) hmx
    have hnonneg : 0 ≤ M / C₂ := div_nonneg hM hC₂.le
    have hmul := mul_le_mul_of_nonneg_left hweighted hC₂.le
    change H x (Du x) (m x) ≤ C₂ * W * (P + 1) - M / C₂ at hh
    nlinarith
  have hlower : -(hcong.C * (M + 1)) ≤ H x (Du x) (m x) := by
    have hh := hl (Du x) (m x) hmx
    have hnonneg : 0 ≤ (1 / hcong.C) * (1 / T) * P := by positivity
    change (1 / hcong.C) * (1 / T) * P - hcong.C * (M + 1) ≤
      H x (Du x) (m x) at hh
    linarith
  have hbound₁ : hcong.C * (M + 1) ≤ K * (E + M + 1) := by
    dsimp [K]
    nlinarith [mul_nonneg hcong.hC.le hE,
      mul_nonneg (mul_nonneg hC₂.le hB) (by positivity : 0 ≤ E + M + 1)]
  have hbound₂ : C₂ * B * (E + 1) ≤ K * (E + M + 1) := by
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hC₂.le hB) hM,
      mul_nonneg hcong.hC.le (by positivity : 0 ≤ E + M + 1)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos hmx]
  exact abs_le.mpr ⟨by linarith, hupper.trans hbound₂⟩

end Papers.FerreiraGomesUcer2025.Congestion
