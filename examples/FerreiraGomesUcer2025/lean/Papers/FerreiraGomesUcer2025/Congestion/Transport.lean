/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.HJEquality
import AnalysisBase.Sobolev.TorusDensity

/-!
# Transport for congestion variational solutions

Positive density truncations permit bounded-gradient value perturbations. The
Hamiltonian term is bounded from below without taking its limit at vacuum.
Continuity of the extended flux gives the transport equation by two limits.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong
open AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.Congestion

noncomputable section

private instance cubeMeasure_finite_transport (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

section
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}

/-- A weak variational solution admits every smooth value perturbation after
positive density truncation. -/
theorem truncationAddSmooth_mem_Kc_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {δ : ℝ} (hδ : 0 < δ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    truncationAddSmooth hcong w δ φ ∈ Kc hcong :=
  truncationAddSmooth_mem_Kc hcong hw hδ
    (regularity_of_weak_vi hmon hcong hV hw hvi).1 φ

/-- Every Sobolev transport pairing is integrable on the closed density cone. -/
theorem integrable_transport
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong)
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    Integrable (fun x => (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong (0, ν) x)) (cubeMeasure d) := by
  let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
  exact (((SimplePower.memLp_densityRep_gradientDual (spaceData hcong) w).sub
    (memLp_const 1)).integrable_mul
      (SimplePower.memLp_valueRep (spaceData hcong) (0, ν))).add
    (integrable_flux_dotProduct hmon.toRegularityH hcong
      (SimplePower.memLp_densityRep (spaceData hcong) w)
      (SimplePower.memLp_gradientRep (spaceData hcong) w)
      (SimplePower.densityRep_nonneg (spaceData hcong) hw)
      (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν)))

private theorem memLp_mul_norm_rpow {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Point d → E} {g : Point d → F} {p q r a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a / p + b / q = 1 / r)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    MemLp (fun x => ‖f x‖ ^ a * ‖g x‖ ^ b)
      (ENNReal.ofReal r) (cubeMeasure d) := by
  let : ENNReal.HolderTriple (ENNReal.ofReal p / ENNReal.ofReal a)
      (ENNReal.ofReal q / ENNReal.ofReal b) (ENNReal.ofReal r) := by
    constructor
    rw [ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
        (Or.inr (ENNReal.ofReal_pos.mpr hp).ne'),
      ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
        (Or.inr (ENNReal.ofReal_pos.mpr hq).ne'),
      ← ENNReal.ofReal_div_of_pos hp, ← ENNReal.ofReal_div_of_pos hq,
      ← ENNReal.ofReal_add (div_nonneg ha hp.le) (div_nonneg hb hq.le),
      he, one_div, ENNReal.ofReal_inv_of_pos hr]
  simpa only [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    using (hf.norm_rpow_div (ENNReal.ofReal a)).fun_mul
      (hg.norm_rpow_div (ENNReal.ofReal b))

private theorem exists_flux_majorant (hcong : HypothesisCongestionGrowth H DpH J)
    {m : Field d} {p q : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hp : MemLp p (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    ∃ B : Field d, Integrable B (cubeMeasure d) ∧
      ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, ∀ r : Point d,
        0 ≤ a → a ≤ ‖m x‖ + 1 → ‖r‖ ≤ ‖p x‖ + ‖q x‖ →
        ‖dotProduct (J x r a) (q x)‖ ≤ B x := by
  let M : Field d := fun x => ‖m x‖ + 1
  let P : Field d := fun x => ‖p x‖ + ‖q x‖
  have hM : MemLp M (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) :=
    hm.norm.add (memLp_const (1 : ℝ))
  have hP : MemLp P (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d) :=
    hp.norm.add hq.norm
  have hMnorm (x) : ‖M x‖ = M x := Real.norm_of_nonneg (by dsimp [M]; positivity)
  have hPnorm (x) : ‖P x‖ = P x := Real.norm_of_nonneg (by dsimp [P]; positivity)
  have hg := SimplePower.gammaBar_holderConjugate hcong.hα hcong.hβ
  have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  have hmix : MemLp (fun x => M x ^ (1 - hcong.τ) *
      P x ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (cubeMeasure d) := by
    simpa only [hMnorm, hPnorm] using memLp_mul_norm_rpow
      (zero_lt_one.trans (SimplePower.betaBar_gt_one hcong.hβ)) hg.pos hg.symm.pos
      (sub_nonneg.mpr hcong.hτ.2) (sub_nonneg.mpr hκ.le)
      (flux_mixed_exponent (τ := hcong.τ) hcong.hα hcong.hβ).symm hM hP
  have hs : 0 < hcong.β + 1 - hcong.β / hcong.α := by
    linarith [div_lt_self hcong.hβ hcong.hα]
  have hden : MemLp (fun x => M x ^ (hcong.β + 1 - hcong.β / hcong.α))
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (cubeMeasure d) := by
    have he : betaBar hcong.β / (hcong.β + 1 - hcong.β / hcong.α) =
        Real.conjExponent (gammaBar hcong.α hcong.β) := by
      apply inv_injective
      simpa only [inv_div, one_div] using
        (flux_density_exponent hcong.hα hcong.hβ).symm
    simpa only [ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_div_of_pos hs,
      he, hMnorm] using hM.norm_rpow_div
        (ENNReal.ofReal (hcong.β + 1 - hcong.β / hcong.α))
  let b : Field d := fun x => hcong.C *
    (2 * (M x ^ (1 - hcong.τ) *
      P x ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1)) +
      M x ^ (hcong.β + 1 - hcong.β / hcong.α) + 1)
  have hb := (((hmix.const_mul 2).add hden).add (memLp_const 1)).const_mul hcong.C
  let := hg.ennrealOfReal.symm
  refine ⟨fun x => (d : ℝ) * (b x * ‖q x‖),
    (hb.integrable_mul hq.norm).const_mul _, ?_⟩
  filter_upwards [flux_growth hcong] with x hx
  intro a r ha haM hrP
  have hM1 : 1 ≤ M x := le_add_of_nonneg_left (norm_nonneg _)
  have hMa : 1 ≤ M x ^ (1 - hcong.τ) :=
    Real.one_le_rpow hM1 (sub_nonneg.mpr hcong.hτ.2)
  have hbound : ‖J x r a‖ ≤ b x := by
    apply (hx r a ha).trans
    dsimp only [b]
    apply mul_le_mul_of_nonneg_left _ hcong.hC.le
    have hpow := Real.rpow_le_rpow (norm_nonneg r) hrP (sub_nonneg.mpr hκ.le)
    have hma := Real.rpow_le_rpow ha haM (sub_nonneg.mpr hcong.hτ.2)
    have hms := Real.rpow_le_rpow ha haM hs.le
    have hmul := mul_le_mul (add_le_add_left hma 1) hpow
      (Real.rpow_nonneg (norm_nonneg r) _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hMa
      (Real.rpow_nonneg (by dsimp [P]; positivity : 0 ≤ P x)
        (hcong.α * (1 + hcong.τ / hcong.β) - 1))]
  calc
    _ ≤ (d : ℝ) * ‖J x r a‖ * ‖q x‖ := SimplePower.abs_dotProduct_le _ _
    _ ≤ (d : ℝ) * b x * ‖q x‖ := by gcongr
    _ = _ := by ring

private theorem truncation_add_mem_Kc
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    ((truncation hcong w δ).1, w.2 + ν) ∈ Kc hcong := by
  let z : X hcong := ((truncation hcong w δ).1, w.2 + ν)
  change z ∈ Kc hcong
  have ht := truncation_mem_Kc hcong hw hδ henergy
  have hgrad : gradientRep hcong z =ᵐ[cubeMeasure d]
      fun x => gradientRep hcong w x + gradientRep hcong (0, ν) x :=
    SimplePower.gradientRep_add (spaceData hcong) w (0, ν)
  have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  have hνpow : MemLp (fun x => ‖gradientRep hcong (0, ν) x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    have htop : MemLp (fun x => ‖gradientRep hcong (0, ν) x‖ ^
        (hcong.α * (1 + hcong.τ / hcong.β))) ⊤ (cubeMeasure d) := by
      simpa only [ENNReal.toReal_ofReal (zero_lt_one.trans hκ).le,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
        using hν.norm_rpow_div
          (ENNReal.ofReal (hcong.α * (1 + hcong.τ / hcong.β)))
    exact htop.mono_exponent le_top
  refine ⟨ht.1, ?_⟩
  have hmeas := ((SimplePower.measurable_gradientRep (spaceData hcong) z).norm.pow_const
    (hcong.α * (1 + hcong.τ / hcong.β))).div
      (((SimplePower.measurable_densityRep (spaceData hcong) z).pow_const hcong.τ).add_const 1)
  apply ((ht.2.add hνpow).const_mul ((2 : ℝ) ^
    (hcong.α * (1 + hcong.τ / hcong.β) - 1))).mono' hmeas.aestronglyMeasurable
  filter_upwards [hgrad, densityRep_pos hcong ht] with x hpx hmx
  have hden : 1 ≤ densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1 := by
    linarith [Real.rpow_nonneg hmx.le hcong.τ]
  have hdenpos : 0 < densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1 :=
    zero_lt_one.trans_le hden
  change ‖‖gradientRep hcong z x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
    (densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpx]
  have hpow : ‖gradientRep hcong w x + gradientRep hcong (0, ν) x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) ≤
      (2 : ℝ) ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) *
        (‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) +
          ‖gradientRep hcong (0, ν) x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β))) := by
    apply (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
      (zero_lt_one.trans hκ).le).trans
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      ‖gradientRep hcong w x‖₊ ‖gradientRep hcong (0, ν) x‖₊ hκ.le
  have hbound := div_le_div_of_nonneg_right hpow hdenpos.le
  have hνbound := div_le_self (by positivity : 0 ≤
    ‖gradientRep hcong (0, ν) x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β))) hden
  simp only [mul_div_assoc, add_div] at hbound
  apply hbound.trans
  change _ ≤ (2 : ℝ) ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) *
    (‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1) +
      ‖gradientRep hcong (0, ν) x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hνbound) (by positivity)

/-- The Hamiltonian contribution has a lower bound tending to zero with the
truncation height, without requiring a Hamiltonian limit at zero density. -/
theorem truncated_transport_lower_bound
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    ∃ b : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      -δ * b ≤ (∫ x, (max (densityRep hcong w x) δ - 1) *
        valueRep hcong (0, ν) x + dotProduct
        (J x (gradientRep hcong w x + gradientRep hcong (0, ν) x)
          (max (densityRep hcong w x) δ)) (gradientRep hcong (0, ν) x)
        ∂cubeMeasure d) + ε * AnalysisBase.Sobolev.Torus.regularizerIso
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + ν) ν := by
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hφ := SimplePower.memLp_valueRep_densityDual (spaceData hcong) (0, ν)
  have hp := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) w)
  have hq := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν))
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  let M : Field d := fun x => ‖densityRep hcong w x‖ + 1
  have hM : MemLp M (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) :=
    hm.norm.add (memLp_const 1)
  have hMpow : MemLp (fun x => M x ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    have hn (x) : ‖M x‖ = M x := Real.norm_of_nonneg (by dsimp [M]; positivity)
    simpa only [ENNReal.toReal_ofReal hcong.hβ.le,
      ← ENNReal.ofReal_div_of_pos hcong.hβ, betaBar, betaBar', hn]
      using hM.norm_rpow_div (ENNReal.ofReal hcong.β)
  let B : Field d := fun x => ‖valueRep hcong w x‖ + ‖valueRep hcong (0, ν) x‖ +
    ‖V x‖ + hcong.C * (M x ^ hcong.β + 1)
  have hB : Integrable B (cubeMeasure d) :=
    (((hu.norm.add hφ.norm).add hV.norm).add
      ((hMpow.add (memLp_const 1)).const_mul hcong.C)).integrable
        (ENNReal.one_le_ofReal.mpr (SimplePower.betaBar'_gt_one hcong.hβ).le)
  refine ⟨∫ x, B x ∂cubeMeasure d, ?_⟩
  intro δ hδ hδ1
  let v : X hcong := ((truncation hcong w δ).1, w.2 + ν)
  have hv : v ∈ Kc hcong := truncation_add_mem_Kc hcong hw hδ
    (regularity_of_weak_vi hmon hcong hV hw hvi).1 ν hν
  let F : Field d := fun x => (max (densityRep hcong w x) δ - 1) *
    valueRep hcong (0, ν) x + dotProduct
      (J x (gradientRep hcong w x + gradientRep hcong (0, ν) x)
        (max (densityRep hcong w x) δ)) (gradientRep hcong (0, ν) x)
  have hμ := memLp_truncated_density hcong w δ
  have hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ max (densityRep hcong w x) δ :=
    Eventually.of_forall fun x => hδ.le.trans (le_max_right _ _)
  have hF : Integrable F (cubeMeasure d) := by
    let := SimplePower.ofReal_betaBar_holderConjugate hcong.hβ
    exact ((hμ.sub (memLp_const 1)).integrable_mul hφ).add
      (integrable_flux_dotProduct hmon.toRegularityH hcong hμ
        (fun i => (hp.add hq).eval i) hμ0 (fun i => hq.eval i))
  have htest := hvi v hv
  change 0 ≤ Ac hmon hcong hV v (v - w) + ε *
    AnalysisBase.Sobolev.Torus.regularizerIso
      (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + ν) (w.2 + ν - w.2)
      at htest
  rw [add_sub_cancel_left, Ac_apply hmon hcong hV hv] at htest
  have hcomp := integral_mono_ae
    (integrable_operator_integrand hmon hcong hV hv (v - w))
    (hF.add (hB.const_mul δ)) (show ∀ᵐ x ∂cubeMeasure d, _ ≤ F x + δ * B x from by
      filter_upwards [hm0, hcong.H_lower, densityRep_truncation hcong w δ,
        SimplePower.valueRep_add (spaceData hcong) w (0, ν),
        SimplePower.gradientRep_add (spaceData hcong) w (0, ν),
        SimplePower.densityRep_sub (spaceData hcong) v w,
        SimplePower.valueRep_sub (spaceData hcong) v w,
        SimplePower.gradientRep_sub (spaceData hcong) v w]
        with x hmx hl hm' hu' hp' hdm hdu hdp
      change valueRep hcong v x = valueRep hcong w x + valueRep hcong (0, ν) x at hu'
      change gradientRep hcong v x =
        gradientRep hcong w x + gradientRep hcong (0, ν) x at hp'
      change densityRep hcong v x = _ at hm'
      change densityRep hcong (v - w) x =
        densityRep hcong v x - densityRep hcong w x at hdm
      change valueRep hcong (v - w) x =
        valueRep hcong v x - valueRep hcong w x at hdu
      change gradientRep hcong (v - w) x =
        gradientRep hcong v x - gradientRep hcong w x at hdp
      change 0 ≤ densityRep hcong w x at hmx
      rw [hdm, hdu, hdp, hm', hu', hp', add_sub_cancel_left, add_sub_cancel_left]
      let a := max (densityRep hcong w x) δ
      have ha : 0 < a := hδ.trans_le (le_max_right _ _)
      have haM : a ≤ M x := max_le
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (hδ1.trans (le_add_of_nonneg_left (norm_nonneg _)))
      have hgap : 0 ≤ a - densityRep hcong w x := sub_nonneg.mpr (le_max_left _ _)
      have hgapδ : a - densityRep hcong w x ≤ δ := by
        dsimp [a]
        exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
      have hC := hcong.hC
      have hlow := hl (gradientRep hcong w x + gradientRep hcong (0, ν) x) a ha
      have hpos : 0 ≤ (1 / hcong.C) * (1 / (a ^ hcong.τ + 1)) *
          ‖gradientRep hcong w x + gradientRep hcong (0, ν) x‖ ^
            (hcong.α * (1 + hcong.τ / hcong.β)) := by positivity
      have hpow := mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.rpow_le_rpow ha.le haM hcong.hβ.le) 1) hC.le
      have hB0 : 0 ≤ B x := by dsimp [B]; positivity
      have hres : -(valueRep hcong w x + valueRep hcong (0, ν) x) -
          H x (gradientRep hcong w x + gradientRep hcong (0, ν) x) a + V x ≤ B x := by
        dsimp [B]
        linarith [neg_le_abs (valueRep hcong w x),
          neg_le_abs (valueRep hcong (0, ν) x), le_abs_self (V x)]
      have hb := (mul_le_mul_of_nonneg_right hres hgap).trans
        (mul_le_mul_of_nonneg_left hgapδ hB0)
      dsimp only [F]
      nlinarith)
  have he := integral_add hF (hB.const_mul δ)
  simp only [Pi.add_apply] at hcomp
  rw [he, integral_const_mul] at hcomp
  dsimp only [F] at hcomp
  linarith

private theorem tendsto_transport_pairing
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m ν mlim : Field d} {p q plim : Gradient d}
    {a : ℕ → Field d} {r : ℕ → Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hp : MemLp p (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hq : MemLp q (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d))
    (hν : MemLp ν (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hameas : ∀ n, AEStronglyMeasurable (a n) (cubeMeasure d))
    (hrmeas : ∀ n, AEStronglyMeasurable (r n) (cubeMeasure d))
    (hb : ∀ n, ∀ᵐ x ∂cubeMeasure d,
      0 ≤ a n x ∧ a n x ≤ ‖m x‖ + 1 ∧ ‖r n x‖ ≤ ‖p x‖ + ‖q x‖)
    (hlim : ∀ᵐ x ∂cubeMeasure d,
      Tendsto (fun n => a n x) atTop (𝓝 (mlim x)) ∧
      Tendsto (fun n => r n x) atTop (𝓝 (plim x)))
    (hmlim0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ mlim x) :
    Tendsto (fun n => ∫ x,
      (a n x - 1) * ν x + dotProduct (J x (r n x) (a n x)) (q x)
        ∂cubeMeasure d) atTop
      (𝓝 (∫ x, (mlim x - 1) * ν x +
        dotProduct (J x (plim x) (mlim x)) (q x) ∂cubeMeasure d)) := by
  obtain ⟨B, hB, hflux⟩ := exists_flux_majorant hcong hm hp hq
  let := SimplePower.ofReal_betaBar_holderConjugate hcong.hβ
  have hmass : Integrable
      (fun x => (‖m x‖ + 2) * ‖ν x‖) (cubeMeasure d) :=
    (hm.norm.add (memLp_const 2)).integrable_mul hν.norm
  have hdot : Continuous
      (fun z : Point d × Point d => dotProduct z.1 z.2) :=
    continuous_fst.dotProduct continuous_snd
  apply tendsto_integral_of_dominated_convergence
    (fun x => (‖m x‖ + 2) * ‖ν x‖ + B x)
  · intro n
    have hJ := aestronglyMeasurable_flux hmon.toRegularityH
      hcong.flux_extension (hameas n) (hrmeas n) ((hb n).mono fun _ hx => hx.1)
    exact (((hameas n).sub aestronglyMeasurable_const).mul
      hν.aestronglyMeasurable).add
        (hdot.comp_aestronglyMeasurable (hJ.prodMk hq.aestronglyMeasurable))
  · exact hmass.add hB
  · intro n
    filter_upwards [hb n, hflux] with x hbx hfx
    have hmassBound : ‖(a n x - 1) * ν x‖ ≤ (‖m x‖ + 2) * ‖ν x‖ := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖a n x - 1‖ ≤ ‖a n x‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
        _ = a n x + 1 := by rw [Real.norm_of_nonneg hbx.1, norm_one]
        _ ≤ ‖m x‖ + 2 := by linarith [hbx.2.1]
    exact (norm_add_le _ _).trans
      (add_le_add hmassBound (hfx (a n x) (r n x) hbx.1 hbx.2.1 hbx.2.2))
  · filter_upwards [hlim, hmlim0, hcong.flux_extension.continuous_J,
      ae_all_iff.mpr hb] with x hl hmlim hc hbn
    have ht : Tendsto (fun n => (r n x, a n x)) atTop
        (𝓝[{pm : Point d × ℝ | 0 ≤ pm.2}] (plim x, mlim x)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hl.2.prodMk_nhds hl.1, Eventually.of_forall fun n => (hbn n).1⟩
    have hJ : Tendsto (fun n => J x (r n x) (a n x)) atTop
        (𝓝 (J x (plim x) (mlim x))) :=
      (hc (plim x, mlim x) hmlim).tendsto.comp ht
    have hdotx : Continuous (fun s : Point d => dotProduct s (q x)) :=
      continuous_id.dotProduct continuous_const
    exact ((hl.1.sub_const 1).mul_const (ν x)).add ((hdotx.tendsto _).comp hJ)

/-- Removing the density truncation gives a nonnegative nonlinear transport
pairing for every bounded-gradient perturbation. -/
theorem transport_perturbation_nonneg
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    0 ≤ (∫ x, (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x + gradientRep hcong (0, ν) x)
        (densityRep hcong w x)) (gradientRep hcong (0, ν) x) ∂cubeMeasure d) +
      ε * AnalysisBase.Sobolev.Torus.regularizerIso
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + ν) ν := by
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < step n ∧ step n ≤ 1 := by
    dsimp [step]
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hp := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) w)
  have hq := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν))
  have hφ := SimplePower.memLp_valueRep_densityDual (spaceData hcong) (0, ν)
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have ht := tendsto_transport_pairing hmon hcong hm hp hq hφ
    (a := fun n x => max (densityRep hcong w x) (step n))
    (r := fun _ x => gradientRep hcong w x + gradientRep hcong (0, ν) x)
    (fun n => (memLp_truncated_density hcong w (step n)).aestronglyMeasurable)
    (fun _ => (hp.add hq).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x => ⟨
      (hs n).1.le.trans (le_max_right _ _), max_le
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        ((hs n).2.trans (le_add_of_nonneg_left (norm_nonneg _))), norm_add_le _ _⟩)
    (show ∀ᵐ x ∂cubeMeasure d, _ from by
      filter_upwards [hm0] with x hx
      refine ⟨?_, tendsto_const_nhds⟩
      simpa only [max_eq_left hx] using
        (tendsto_const_nhds (x := densityRep hcong w x)).max
          tendsto_one_div_add_atTop_nhds_zero_nat) hm0
  obtain ⟨b, hb⟩ := truncated_transport_lower_bound hmon hcong hV hw hvi ν hν
  have hz : Tendsto (fun n => -step n * b) atTop (𝓝 0) := by
    simpa [step] using tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const b
  exact le_of_tendsto_of_tendsto hz (ht.add_const _)
    (Eventually.of_forall fun n => hb (step n) (hs n).1 (hs n).2)

/-- The transport integral is a continuous linear functional of the Sobolev test. -/
theorem exists_transport_functional
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) :
    ∃ L : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))),
      ∀ ν, L ν = ∫ x,
        (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong (0, ν) x) ∂cubeMeasure d := by
  let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
  let : Fact (1 ≤ ENNReal.ofReal
      (Real.conjExponent (gammaBar hcong.α hcong.β))) :=
    ⟨ENNReal.HolderConjugate.one_le _
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))⟩
  let j : Fin d → Field d := fun i x =>
    J x (gradientRep hcong w x) (densityRep hcong w x) i
  let k : Field d := fun x => densityRep hcong w x - 1
  have hj (i : Fin d) := memLp_flux_component hmon.toRegularityH hcong
    (SimplePower.memLp_densityRep (spaceData hcong) w)
    (SimplePower.memLp_gradientRep (spaceData hcong) w)
    (SimplePower.densityRep_nonneg (spaceData hcong) hw) i
  have hk : MemLpPer
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) k :=
    (SimplePower.memLp_densityRep_gradientDual (spaceData hcong) w).sub
      (memLp_const 1)
  let FJ (i : Fin d) : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))
      (((cubeToTorus_memLp_iff (j i) _).mpr (hj i)).toLp
        (cubeToTorus (j i)))).comp (AnalysisBase.Sobolev.Torus.gradient i)
  let M : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))
      (((cubeToTorus_memLp_iff k _).mpr hk).toLp (cubeToTorus k))).comp
        AnalysisBase.Sobolev.Torus.value
  refine ⟨M + ∑ i : Fin d, FJ i, ?_⟩
  intro ν
  have hJ (i : Fin d) : FJ i ν =
      ∫ x, j i x * gradientRep hcong (0, ν) x i ∂cubeMeasure d :=
    SimplePower.cube_pairing_eq_integral (hj i)
      (AnalysisBase.Sobolev.Torus.gradient i ν)
      (SimplePower.cubeToTorus_gradientRep (spaceData hcong) (0, ν) i)
  have hM : M ν = ∫ x, k x * valueRep hcong (0, ν) x ∂cubeMeasure d :=
    SimplePower.cube_pairing_eq_integral hk
      (AnalysisBase.Sobolev.Torus.value ν)
      (SimplePower.cubeToTorus_valueRep (spaceData hcong) (0, ν))
  have hmass : Integrable
      (fun x => k x * valueRep hcong (0, ν) x) (cubeMeasure d) :=
    hk.integrable_mul (SimplePower.memLp_valueRep (spaceData hcong) (0, ν))
  have hflux := integrable_flux_dotProduct hmon.toRegularityH hcong
    (SimplePower.memLp_densityRep (spaceData hcong) w)
    (SimplePower.memLp_gradientRep (spaceData hcong) w)
    (SimplePower.densityRep_nonneg (spaceData hcong) hw)
    (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν))
  have hsum :
      (∑ i : Fin d, ∫ x, j i x * gradientRep hcong (0, ν) x i ∂cubeMeasure d) =
      ∫ x, dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong (0, ν) x) ∂cubeMeasure d :=
    (integral_finsetSum Finset.univ
      (f := fun i x => j i x * gradientRep hcong (0, ν) x i)
      (fun i _ => (hj i).integrable_mul
        (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν) i))).symm
  simp only [add_apply, sum_apply, hM, hJ]
  rw [hsum]
  exact (integral_add hmass hflux).symm

private theorem functional_eq_zero_of_bounded_gradient_tests
    (hcong : HypothesisCongestionGrowth H DpH J)
    (L : StrongDual ℝ (AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))))
    (hz : ∀ ν, MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d) → L ν = 0)
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    L ν = 0 := by
  refine (AnalysisBase.Sobolev.TorusDensity.denseRange_ofSmooth d
    (ENNReal.ofReal (gammaBar hcong.α hcong.β))
    ENNReal.ofReal_ne_top).induction_on
      (p := fun v => L v = 0) ν (isClosed_eq L.continuous continuous_const) ?_
  intro ψ
  apply hz
  apply MemLp.of_eval
  intro i
  apply (cubeToTorus_memLp_iff _ _).mp
  rw [SimplePower.cubeToTorus_gradientRep]
  exact (ψ.derivToTorus_memLp_top i).ae_eq
    (AnalysisBase.Sobolev.Torus.gradient_ofSmooth
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) ψ i).symm

private theorem transport_pairing_nonneg
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
    (hν : MemLp (gradientRep hcong (0, ν)) ⊤ (cubeMeasure d)) :
    0 ≤ (∫ x, (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong (0, ν) x) ∂cubeMeasure d) +
      ε * AnalysisBase.Sobolev.Torus.regularizerIso
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν := by
  let m := densityRep hcong w
  let p := gradientRep hcong w
  let q := gradientRep hcong (0, ν)
  let φ := valueRep hcong (0, ν)
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let I : ℝ → ℝ := fun t =>
    (∫ x, (m x - 1) * φ x + dotProduct (J x (p x + t • q x) (m x)) (q x)
      ∂cubeMeasure d) + ε * AnalysisBase.Sobolev.Torus.regularizerIso
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) (w.2 + t • ν) ν
  have hs (n : ℕ) : 0 < step n ∧ step n ≤ 1 := by
    dsimp [step]
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hstep : Tendsto step atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hqscale (n : ℕ) : gradientRep hcong (0, step n • ν) =ᵐ[cubeMeasure d]
      fun x => step n • q x :=
    SimplePower.gradientRep_smul (spaceData hcong) (step n) (0, ν)
  have hφscale (n : ℕ) : valueRep hcong (0, step n • ν) =ᵐ[cubeMeasure d]
      fun x => step n • φ x :=
    SimplePower.valueRep_smul (spaceData hcong) (step n) (0, ν)
  have hnonneg (n : ℕ) : 0 ≤ I (step n) := by
    have hνn : MemLp (gradientRep hcong (0, step n • ν)) ⊤ (cubeMeasure d) :=
      (hν.const_smul (step n)).ae_eq (hqscale n).symm
    have htest := transport_perturbation_nonneg hmon hcong hV hw hvi (step n • ν) hνn
    have he :
        (∫ x, (m x - 1) * valueRep hcong (0, step n • ν) x +
          dotProduct (J x (p x + gradientRep hcong (0, step n • ν) x) (m x))
            (gradientRep hcong (0, step n • ν) x) ∂cubeMeasure d) =
        step n * (∫ x, (m x - 1) * φ x +
          dotProduct (J x (p x + step n • q x) (m x)) (q x) ∂cubeMeasure d) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hφscale n, hqscale n] with x hv hg
      simp only [hv, hg, dotProduct_smul, smul_eq_mul]
      ring
    rw [he, map_smul, smul_eq_mul] at htest
    have hf : 0 ≤ step n * I (step n) := by
      dsimp only [I]
      nlinarith only [htest]
    exact nonneg_of_mul_nonneg_right hf (hs n).1
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hp := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) w)
  have hq := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) (0, ν))
  have hφ := SimplePower.memLp_valueRep_densityDual (spaceData hcong) (0, ν)
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have ht := tendsto_transport_pairing hmon hcong hm hp hq hφ
    (a := fun _ x => m x) (r := fun n x => p x + step n • q x)
    (mlim := m) (plim := p)
    (fun _ => hm.aestronglyMeasurable)
    (fun n => hp.aestronglyMeasurable.add
      (hq.aestronglyMeasurable.const_smul (step n)))
    (fun n => show ∀ᵐ x ∂cubeMeasure d, _ from by
      filter_upwards [hm0] with x hx
      refine ⟨hx, (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one), ?_⟩
      calc
        ‖p x + step n • q x‖ ≤ ‖p x‖ + ‖step n • q x‖ := norm_add_le _ _
        _ ≤ ‖p x‖ + ‖q x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hs n).1.le]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hs n).2))
    (show ∀ᵐ x ∂cubeMeasure d, _ from by
      filter_upwards [] with x
      refine ⟨tendsto_const_nhds, ?_⟩
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := p x)).add (hstep.smul_const (q x))) hm0
  have hR := ((AnalysisBase.Sobolev.Torus.continuous_regularizerIso_line
    (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν).tendsto 0).comp hstep
  have hI : Tendsto (fun n => I (step n)) atTop (𝓝 (I 0)) := by
    simpa only [I, m, p, q, φ, Function.comp_def, zero_smul, add_zero]
      using ht.add (hR.const_mul ε)
  have hz : 0 ≤ I 0 := ge_of_tendsto hI (Eventually.of_forall hnonneg)
  simpa only [I, zero_smul, add_zero] using hz

/-- Every Sobolev test satisfies the integrable regularized transport identity. -/
theorem transport_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))) :
    let f : Field d := fun x =>
      (densityRep hcong w x - 1) * valueRep hcong (0, ν) x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong (0, ν) x)
    Integrable f (cubeMeasure d) ∧
      (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν = 0 := by
  obtain ⟨L, hL⟩ := exists_transport_functional hmon hcong hw
  let F := L + ε • AnalysisBase.Sobolev.Torus.regularizerIso
    (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2
  have hzero : ∀ ψ, MemLp (gradientRep hcong (0, ψ)) ⊤ (cubeMeasure d) → F ψ = 0 := by
    intro ψ hψ
    have hneg : gradientRep hcong (0, -ψ) =ᵐ[cubeMeasure d]
        fun x => -gradientRep hcong (0, ψ) x := by
      have hs : gradientRep hcong (0, (-1 : ℝ) • ψ) =ᵐ[cubeMeasure d]
          fun x => (-1 : ℝ) • gradientRep hcong (0, ψ) x :=
        SimplePower.gradientRep_smul (spaceData hcong) (-1) (0, ψ)
      have hn : (-1 : ℝ) • ψ = -ψ := by module
      rw [hn] at hs
      simpa only [neg_one_smul] using hs
    have hp := transport_pairing_nonneg hmon hcong hV hw hvi ψ hψ
    have hn := transport_pairing_nonneg hmon hcong hV hw hvi (-ψ)
      (hψ.neg.ae_eq hneg.symm)
    rw [← hL ψ] at hp
    rw [← hL (-ψ)] at hn
    change 0 ≤ F ψ at hp
    change 0 ≤ F (-ψ) at hn
    rw [map_neg] at hn
    exact le_antisymm (by linarith) hp
  refine ⟨integrable_transport hmon hcong hw ν, ?_⟩
  have hz := functional_eq_zero_of_bounded_gradient_tests hcong F hzero ν
  change L ν + ε * AnalysisBase.Sobolev.Torus.regularizerIso
    (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 ν = 0 at hz
  rwa [hL ν] at hz

/-- At zero regularization the representatives satisfy the challenge's
transport predicate. -/
theorem strongSolution_transport_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w)) :
    IsStrongSolution_Transport J (gradientRep hcong w) (densityRep hcong w) := by
  have hvi₀ : ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV 0 v (v - w) := by
    simpa [regularizedOperator] using hvi
  constructor
  · let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
    exact (memLp_flux hmon.toRegularityH hcong
      (SimplePower.memLp_densityRep (spaceData hcong) w)
      (SimplePower.memLp_gradientRep (spaceData hcong) w)
      (SimplePower.densityRep_nonneg (spaceData hcong) hw)).integrable
        (ENNReal.HolderConjugate.one_le _
          (ENNReal.ofReal (gammaBar hcong.α hcong.β)))
  · intro φ
    obtain ⟨hv, hg, _⟩ := smoothValue_representatives hcong φ
    have ht := (transport_of_weak_vi hmon hcong hV hw hvi₀
      (smoothValue hcong φ)).2
    simp only [zero_mul, add_zero] at ht
    calc
      _ = ∫ x, (densityRep hcong w x - 1) *
          valueRep hcong (0, smoothValue hcong φ) x +
          dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
            (gradientRep hcong (0, smoothValue hcong φ) x) ∂cubeMeasure d := by
        apply integral_congr_ae
        filter_upwards [hv, hg] with x hv hg
        rw [hv, hg]
      _ = 0 := ht

/-- The unregularized weak variational solution has the challenge's full
regularity and satisfies both strong equations. -/
theorem strongSolution_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ Ac hmon hcong hV v (v - w)) :
    SolutionRegularity hcong.α hcong.β (densityRep hcong w)
      (valueRep hcong w) (gradientRep hcong w) ∧
    IsStrongSolution V H J (gradientRep hcong w)
      (densityRep hcong w) (valueRep hcong w) := by
  have hvi₀ : ∀ v ∈ Kc hcong,
      0 ≤ regularizedOperator hmon hcong hV 0 v (v - w) := by
    simpa [regularizedOperator] using hvi
  exact ⟨SimplePower.solutionRegularity_representatives (spaceData hcong) hw,
    strongSolution_hjb_of_weak_vi hmon hcong hV hw hvi₀,
    strongSolution_transport_of_weak_vi hmon hcong hV hw hvi⟩

/-- Each term in the energy identity is integrable. The density-weighted
Hamiltonian is independent of its assigned value at zero density. -/
theorem integrable_energy_terms_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    Integrable (valueRep hcong w) (cubeMeasure d) ∧
    Integrable (fun x => densityRep hcong w x *
      H x (gradientRep hcong w x) (densityRep hcong w x)) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x)) (cubeMeasure d) ∧
    Integrable (fun x => V x * densityRep hcong w x) (cubeMeasure d) := by
  let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  refine ⟨(SimplePower.memLp_valueRep (spaceData hcong) w).integrable
    (gradientExponentFact hcong).out, ?_,
    integrable_flux_dotProduct hmon.toRegularityH hcong hm
      (SimplePower.memLp_gradientRep (spaceData hcong) w) hm0
      (SimplePower.memLp_gradientRep (spaceData hcong) w),
    hV.integrable_mul hm⟩
  apply ((hV.sub hu).integrable_mul hm).congr
  filter_upwards [hm0, hjb_eq_pos_of_weak_vi hmon hcong hV hw hvi] with x hm hx
  by_cases hp : 0 < densityRep hcong w x
  · have hH : H x (gradientRep hcong w x) (densityRep hcong w x) =
        V x - valueRep hcong w x := by
      linarith [hx hp]
    change (V x - valueRep hcong w x) * densityRep hcong w x = _
    rw [hH]
    ring
  · have hz : densityRep hcong w x = 0 := le_antisymm (le_of_not_gt hp) hm
    change (V x - valueRep hcong w x) * densityRep hcong w x = _
    simp [hz]

/-- Testing transport by the value function and using Hamilton–Jacobi
complementarity gives the regularized energy identity. -/
theorem energy_identity_of_weak_vi
    (hmon : HypothesisMonotone H DpH)
    (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    let f : Field d := fun x =>
      -valueRep hcong w x - densityRep hcong w x *
        H x (gradientRep hcong w x) (densityRep hcong w x) +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x) + V x * densityRep hcong w x
    Integrable f (cubeMeasure d) ∧
      0 = (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 w.2 := by
  obtain ⟨hu, hH, hJ, hVm⟩ :=
    integrable_energy_terms_of_weak_vi hmon hcong hV hw hvi
  refine ⟨((hu.neg.sub hH).add hJ).add hVm, ?_⟩
  have ht := (transport_of_weak_vi hmon hcong hV hw hvi w.2).2
  change (∫ x, (densityRep hcong w x - 1) * valueRep hcong w x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x) ∂cubeMeasure d) + ε *
      AnalysisBase.Sobolev.Torus.regularizerIso
        (SimplePower.gammaBar_gt_one hcong.hα hcong.hβ) w.2 w.2 = 0 at ht
  rw [← ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [SimplePower.densityRep_nonneg (spaceData hcong) hw,
    hjb_eq_pos_of_weak_vi hmon hcong hV hw hvi] with x hm hx
  by_cases hp : 0 < densityRep hcong w x
  · have hH : H x (gradientRep hcong w x) (densityRep hcong w x) =
        V x - valueRep hcong w x := by
      linarith [hx hp]
    rw [hH]
    ring
  · have hz : densityRep hcong w x = 0 := le_antisymm (le_of_not_gt hp) hm
    simp [hz]

end
end

end Papers.FerreiraGomesUcer2025.Congestion
