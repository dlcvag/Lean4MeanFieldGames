/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.SimplePower.Space
import Papers.FerreiraGomesUcer2025.Congestion.Growth

/-!
# The admissible domain for congestion growth

The product space and its representatives are those already used for simple power
growth. An auxiliary power-growth bundle indexes that space by the same exponents;
it makes no assertion about the congestion Hamiltonian. The smaller domain requires
a positive density lower bound and integrability of the weighted momentum energy.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.Congestion

noncomputable section

section Domain
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH J : Point d → Point d → ℝ → Point d}

/-- Auxiliary data indexing the existing product space by the congestion exponents.
The auxiliary Hamiltonian and zero drift are unrelated to the actual `H` and `DpH`. -/
abbrev spaceData (hcong : HypothesisCongestionGrowth H DpH J) :
    HypothesisPowerGrowth (fun _ p m => ‖p‖ ^ hcong.α - m ^ hcong.β)
      (fun _ _ _ => (0 : Point d)) where
  C := 1
  α := hcong.α
  β := hcong.β
  hC := zero_lt_one
  hα := hcong.hα
  hβ := hcong.hβ
  H_zero_momentum_upper := by
    filter_upwards [] with x
    intro m hm
    simp only [norm_zero, Real.zero_rpow (by linarith [hcong.hα] : hcong.α ≠ 0),
      zero_sub, div_one]
    linarith
  DpH_upper := by
    filter_upwards [] with x
    intro p m hm
    simp only [norm_zero, one_mul]
    positivity
  H_lower := by
    filter_upwards [] with x
    intro p m hm
    simp only [div_one, one_mul]
    linarith

/-- The congestion density exponent defines a normed `Lp` space. -/
instance densityExponentFact (hcong : HypothesisCongestionGrowth H DpH J) :
    Fact (1 ≤ ENNReal.ofReal (betaBar hcong.β)) :=
  SimplePower.densityExponentFact (spaceData hcong)

/-- The congestion Sobolev exponent defines a normed `Lp` space. -/
instance gradientExponentFact (hcong : HypothesisCongestionGrowth H DpH J) :
    Fact (1 ≤ ENNReal.ofReal (gammaBar hcong.α hcong.β)) :=
  SimplePower.gradientExponentFact (spaceData hcong)

/-- The same density and Sobolev product space, with the congestion exponents. -/
abbrev X (hcong : HypothesisCongestionGrowth H DpH J) := SimplePower.X (spaceData hcong)

/-- The closed nonnegative-density constraint from the simple-power construction. -/
abbrev K (hcong : HypothesisCongestionGrowth H DpH J) : Set (X hcong) :=
  SimplePower.K (spaceData hcong)

/-- The existing fixed density representative. -/
abbrev densityRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.densityRep (spaceData hcong) w

/-- The existing fixed value representative. -/
abbrev valueRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.valueRep (spaceData hcong) w

/-- The existing fixed weak-gradient representative. -/
abbrev gradientRep (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :=
  SimplePower.gradientRep (spaceData hcong) w

/-- Positive densities with weighted momentum energy in the dual density space. -/
def Kc (hcong : HypothesisCongestionGrowth H DpH J) : Set (X hcong) :=
  {w | (∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂cubeMeasure d, c ≤ densityRep hcong w x) ∧
    MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)}

/-- Every density in the congestion domain is strictly positive almost everywhere. -/
theorem densityRep_pos (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x := by
  obtain ⟨c, hc, hcm⟩ := hw.1
  exact hcm.mono fun _ hx => hc.trans_le hx

/-- The congestion domain is contained in the closed nonnegative-density constraint. -/
theorem Kc_subset_K (hcong : HypothesisCongestionGrowth H DpH J) :
    Kc hcong ⊆ K hcong := by
  intro w hw
  have hm := (densityRep_pos hcong hw).mono fun _ hx => hx.le
  have ht := (cubeToTorus_ae_iff (densityRep hcong w) (fun m => 0 ≤ m)).mpr hm
  rw [SimplePower.cubeToTorus_densityRep] at ht
  filter_upwards [ht] with x hx
  exact hx

/-- The constant density one and zero value belong to the congestion domain. -/
theorem basePoint_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J) :
    (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0) ∈ Kc hcong := by
  refine ⟨⟨1, zero_lt_one, ?_⟩, ?_⟩
  · filter_upwards [SimplePower.densityRep_basePoint (spaceData hcong)] with x hx
    exact hx.ge
  · have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
    apply MemLp.ae_eq (hf_Lp := MemLp.zero (μ := cubeMeasure d))
    filter_upwards [SimplePower.gradientRep_basePoint (spaceData hcong)] with x hx
    change gradientRep hcong
      (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0) x = 0 at hx
    rw [hx, norm_zero, Real.zero_rpow (by linarith :
      hcong.α * (1 + hcong.τ / hcong.β) ≠ 0), zero_div]
    rfl

/-- The closure of the congestion domain satisfies the closed density constraint. -/
theorem closure_Kc_subset_K (hcong : HypothesisCongestionGrowth H DpH J) :
    closure (Kc hcong) ⊆ K hcong :=
  closure_minimal (Kc_subset_K hcong) (SimplePower.isClosed_K (spaceData hcong))

private theorem weightedEnergy_measurable
    (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) :
    Measurable (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) /
      (densityRep hcong w x ^ hcong.τ + 1)) := by
  exact ((SimplePower.measurable_gradientRep (spaceData hcong) w).norm.pow_const _).div
    (((SimplePower.measurable_densityRep (spaceData hcong) w).pow_const _).add_const 1)

private theorem weightedEnergy_density_bound {τ κ a m n q : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 < a) (hm : 0 ≤ m) (hn : a * m ≤ n) (hq : 0 ≤ q) :
    q ^ κ / (n ^ τ + 1) ≤
      (1 / a ^ τ + 1) * (q ^ κ / (m ^ τ + 1)) := by
  have hn0 : 0 ≤ n := (mul_nonneg ha.le hm).trans hn
  have hA : 0 < a ^ τ := Real.rpow_pos_of_pos ha τ
  have hM : 0 ≤ m ^ τ := Real.rpow_nonneg hm τ
  have hN : 0 ≤ n ^ τ := Real.rpow_nonneg hn0 τ
  have hMN : a ^ τ * m ^ τ ≤ n ^ τ := by
    rw [← Real.mul_rpow ha.le hm]
    exact Real.rpow_le_rpow (mul_nonneg ha.le hm) hn hτ
  have hcoeff : m ^ τ + 1 ≤ (1 / a ^ τ + 1) * (n ^ τ + 1) := by
    apply (mul_le_mul_iff_left₀ hA).mp
    field_simp
    nlinarith [mul_nonneg hA.le hN]
  have hdenm : 0 < m ^ τ + 1 := by positivity
  have hdenn : 0 < n ^ τ + 1 := by positivity
  apply (div_le_iff₀ hdenn).mpr
  have hpow : 0 ≤ q ^ κ := Real.rpow_nonneg hq κ
  have hmul := mul_le_mul_of_nonneg_left hcoeff (div_nonneg hpow hdenm.le)
  rw [div_mul_cancel₀ _ hdenm.ne'] at hmul
  nlinarith only [hmul]

/-- Increasing density by a positive multiplicative factor preserves admissibility
when the weak gradient is unchanged. -/
theorem mem_Kc_of_density_domination (hcong : HypothesisCongestionGrowth H DpH J)
    {w z : X hcong} (hw : w ∈ Kc hcong) {a : ℝ} (ha : 0 < a)
    (hm : ∀ᵐ x ∂cubeMeasure d,
      a * densityRep hcong w x ≤ densityRep hcong z x)
    (hgrad : gradientRep hcong z =ᵐ[cubeMeasure d] gradientRep hcong w) :
    z ∈ Kc hcong := by
  obtain ⟨c, hc, hcm⟩ := hw.1
  refine ⟨⟨a * c, mul_pos ha hc, ?_⟩, ?_⟩
  · filter_upwards [hcm, hm] with x hcx hmx
    exact (mul_le_mul_of_nonneg_left hcx ha.le).trans hmx
  · apply (hw.2.const_mul (1 / a ^ hcong.τ + 1)).mono'
      (weightedEnergy_measurable hcong z).aestronglyMeasurable
    filter_upwards [hcm, hm, hgrad] with x hcx hmx hpx
    have hm0 : 0 ≤ densityRep hcong w x := (hc.trans_le hcx).le
    have hn0 : 0 ≤ densityRep hcong z x := (mul_nonneg ha.le hm0).trans hmx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpx]
    exact weightedEnergy_density_bound hcong.hτ.1 ha hm0 hmx (norm_nonneg _)

/-- The positive-density weighted-energy domain is convex. -/
theorem convex_Kc (hcong : HypothesisCongestionGrowth H DpH J) :
    Convex ℝ (Kc hcong) := by
  intro w hw z hz a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hz
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa only [hb0, ha1, zero_smul, one_smul, add_zero] using hw
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let v : X hcong := a • w + b • z
  let w' : X hcong := (v.1, w.2)
  let z' : X hcong := (v.1, z.2)
  have hm : densityRep hcong v =ᵐ[cubeMeasure d]
      fun x => a * densityRep hcong w x + b * densityRep hcong z x := by
    filter_upwards [SimplePower.densityRep_add (spaceData hcong) (a • w) (b • z),
      SimplePower.densityRep_smul (spaceData hcong) a w,
      SimplePower.densityRep_smul (spaceData hcong) b z] with x hx hw hz
    simp only [v, hx, hw, hz, smul_eq_mul]
  have hp : gradientRep hcong v =ᵐ[cubeMeasure d]
      fun x => a • gradientRep hcong w x + b • gradientRep hcong z x := by
    filter_upwards [SimplePower.gradientRep_add (spaceData hcong) (a • w) (b • z),
      SimplePower.gradientRep_smul (spaceData hcong) a w,
      SimplePower.gradientRep_smul (spaceData hcong) b z] with x hx hw hz
    simp only [v, hx, hw, hz]
  have hw' : w' ∈ Kc hcong := by
    apply mem_Kc_of_density_domination hcong (z := w') hw ha' _ Filter.EventuallyEq.rfl
    filter_upwards [hm, densityRep_pos hcong hz] with x hmx hzx
    change a * densityRep hcong w x ≤ densityRep hcong v x
    rw [hmx]
    exact le_add_of_nonneg_right (mul_nonneg hb hzx.le)
  have hz' : z' ∈ Kc hcong := by
    apply mem_Kc_of_density_domination hcong (z := z') hz hb' _ Filter.EventuallyEq.rfl
    filter_upwards [hm, densityRep_pos hcong hw] with x hmx hwx
    change b * densityRep hcong z x ≤ densityRep hcong v x
    rw [hmx]
    exact le_add_of_nonneg_left (mul_nonneg ha hwx.le)
  refine ⟨hw'.1, ?_⟩
  apply ((hw'.2.const_mul a).add (hz'.2.const_mul b)).mono'
    (weightedEnergy_measurable hcong v).aestronglyMeasurable
  filter_upwards [hp, densityRep_pos hcong hw'] with x hpx hmx
  have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  have hnorm : ‖a • gradientRep hcong w x + b • gradientRep hcong z x‖ ≤
      a * ‖gradientRep hcong w x‖ + b * ‖gradientRep hcong z x‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      using norm_add_le (a • gradientRep hcong w x) (b • gradientRep hcong z x)
  have hconv := (convexOn_rpow hκ.le).2 (norm_nonneg (gradientRep hcong w x))
    (norm_nonneg (gradientRep hcong z x)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_lt_one.trans hκ).le).trans
    hconv
  change 0 < densityRep hcong v x at hmx
  change ‖‖gradientRep hcong v x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
    (densityRep hcong v x ^ hcong.τ + 1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpx]
  change _ ≤ a * (‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong v x ^ hcong.τ + 1)) +
    b * (‖gradientRep hcong z x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong v x ^ hcong.τ + 1))
  simpa only [add_div, mul_div_assoc]
    using div_le_div_of_nonneg_right hpow
      (by positivity : 0 ≤ densityRep hcong v x ^ hcong.τ + 1)

private instance cubeMeasure_finite (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Truncating a density from below preserves its density exponent. -/
theorem memLp_truncated_density (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    MemLp (fun x => max (densityRep hcong w x) δ)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) := by
  have hmeas := (SimplePower.measurable_densityRep (spaceData hcong) w).max
    (measurable_const (a := δ))
  apply ((SimplePower.memLp_densityRep (spaceData hcong) w).norm.add
    (memLp_const |δ|)).mono' hmeas.aestronglyMeasurable
  filter_upwards [] with x
  simp only [Pi.add_apply]
  by_cases hx : densityRep hcong w x ≤ δ
  · rw [max_eq_right hx, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [max_eq_left (le_of_not_ge hx)]
    exact le_add_of_nonneg_right (abs_nonneg δ)

/-- The explicit bridge element with density `max m δ` and unchanged value function. -/
def truncation (hcong : HypothesisCongestionGrowth H DpH J) (w : X hcong) (δ : ℝ) :
    X hcong :=
  (((cubeToTorus_memLp_iff (fun x => max (densityRep hcong w x) δ)
    (ENNReal.ofReal (betaBar hcong.β))).mpr
      (memLp_truncated_density hcong w δ)).toLp
        (cubeToTorus (fun x => max (densityRep hcong w x) δ)), w.2)

/-- The bridge truncation has the prescribed density almost everywhere. -/
theorem densityRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    densityRep hcong (truncation hcong w δ) =ᵐ[cubeMeasure d]
      fun x => max (densityRep hcong w x) δ := by
  apply (cubeToTorus_ae_eq_iff _ _).mp
  rw [SimplePower.cubeToTorus_densityRep]
  exact MemLp.coeFn_toLp ((cubeToTorus_memLp_iff _ _).mpr
    (memLp_truncated_density hcong w δ))

/-- Density truncation leaves the fixed value representative unchanged. -/
theorem valueRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    valueRep hcong (truncation hcong w δ) = valueRep hcong w := rfl

/-- Density truncation leaves the fixed gradient representative unchanged. -/
theorem gradientRep_truncation (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) :
    gradientRep hcong (truncation hcong w δ) = gradientRep hcong w := rfl

/-- A positive density truncation is admissible whenever the original weighted
momentum energy belongs to the dual density space. -/
theorem truncation_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d)) :
    truncation hcong w δ ∈ Kc hcong := by
  refine ⟨⟨δ, hδ, ?_⟩, ?_⟩
  · filter_upwards [densityRep_truncation hcong w δ] with x hx
    rw [hx]
    exact le_max_right _ _
  · apply henergy.mono'
      (weightedEnergy_measurable hcong (truncation hcong w δ)).aestronglyMeasurable
    filter_upwards [densityRep_truncation hcong w δ,
      SimplePower.densityRep_nonneg (spaceData hcong) hw] with x hx hmx
    rw [gradientRep_truncation, hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add (Real.rpow_le_rpow hmx (le_max_left _ _) hcong.hτ.1) le_rfl)

/-- The torus Sobolev element obtained by the smooth periodic cube bridge. -/
def smoothValue (hcong : HypothesisCongestionGrowth H DpH J)
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hcong.α hcong.β)) :=
  AnalysisBase.Sobolev.Torus.ofSmooth (ENNReal.ofReal (gammaBar hcong.α hcong.β))
    (Classical.choose (exists_smoothPeriodic_of_cube (φ : Field d) φ.smooth φ.periodic))

/-- The smooth bridge preserves the value and gradient and gives a bounded gradient. -/
theorem smoothValue_representatives (hcong : HypothesisCongestionGrowth H DpH J)
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    (valueRep hcong (0, smoothValue hcong φ) =ᵐ[cubeMeasure d] (φ : Field d)) ∧
    (gradientRep hcong (0, smoothValue hcong φ) =ᵐ[cubeMeasure d] φ.gradient) ∧
    MemLp φ.gradient ⊤ (cubeMeasure d) := by
  let ψ := Classical.choose
    (exists_smoothPeriodic_of_cube (φ : Field d) φ.smooth φ.periodic)
  obtain ⟨hψ, hDψ⟩ := Classical.choose_spec
    (exists_smoothPeriodic_of_cube (φ : Field d) φ.smooth φ.periodic)
  have hψT : ψ.toTorus = cubeToTorus (φ : Field d) := by
    funext x
    change ψ (torusSection d x) = φ (WithLp.ofLp (torusSection d x))
    simpa only [WithLp.toLp_ofLp] using hψ (WithLp.ofLp (torusSection d x))
  have hDψT (i : Fin d) : ψ.derivToTorus i =
      cubeToTorus (fun x => φ.gradient x i) := by
    funext x
    change partialDeriv i ψ (torusSection d x) =
      φ.gradient (WithLp.ofLp (torusSection d x)) i
    simpa only [WithLp.toLp_ofLp, StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient]
      using hDψ i (WithLp.ofLp (torusSection d x))
  refine ⟨?_, ?_, ?_⟩
  · apply (cubeToTorus_ae_eq_iff _ _).mp
    rw [SimplePower.cubeToTorus_valueRep]
    simpa only [smoothValue, ψ, hψT] using AnalysisBase.Sobolev.Torus.value_ofSmooth
      (ENNReal.ofReal (gammaBar hcong.α hcong.β)) ψ
  · have hc (i : Fin d) :
        (fun x => gradientRep hcong (0, smoothValue hcong φ) x i) =ᵐ[cubeMeasure d]
          fun x => φ.gradient x i := by
      apply (cubeToTorus_ae_eq_iff _ _).mp
      rw [SimplePower.cubeToTorus_gradientRep]
      simpa only [smoothValue, ψ, hDψT] using AnalysisBase.Sobolev.Torus.gradient_ofSmooth
        (ENNReal.ofReal (gammaBar hcong.α hcong.β)) ψ i
    filter_upwards [ae_all_iff.mpr hc] with x hx
    exact funext hx
  · apply MemLp.of_eval
    intro i
    apply (cubeToTorus_memLp_iff _ _).mp
    rw [← hDψT]
    exact ψ.derivToTorus_memLp_top i

/-- The explicit test pair with density truncated below and a smooth value perturbation. -/
def truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    X hcong :=
  ((truncation hcong w δ).1, w.2 + smoothValue hcong φ)

/-- The smooth perturbation does not change the truncated density. -/
theorem densityRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    densityRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => max (densityRep hcong w x) δ :=
  densityRep_truncation hcong w δ

private theorem truncationAddSmooth_eq (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    truncationAddSmooth hcong w δ φ =
      truncation hcong w δ + (0, smoothValue hcong φ) := by
  ext <;> simp [truncationAddSmooth, truncation]

/-- The smooth perturbation adds the prescribed test to the value representative. -/
theorem valueRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    valueRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => valueRep hcong w x + φ x := by
  rw [truncationAddSmooth_eq]
  filter_upwards [SimplePower.valueRep_add (spaceData hcong) (truncation hcong w δ)
    (0, smoothValue hcong φ), (smoothValue_representatives hcong φ).1] with x hx hφx
  simpa only [valueRep_truncation, hφx] using hx

/-- The smooth perturbation adds its classical gradient to the weak gradient. -/
theorem gradientRep_truncationAddSmooth (hcong : HypothesisCongestionGrowth H DpH J)
    (w : X hcong) (δ : ℝ) (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    gradientRep hcong (truncationAddSmooth hcong w δ φ) =ᵐ[cubeMeasure d]
      fun x => gradientRep hcong w x + φ.gradient x := by
  rw [truncationAddSmooth_eq]
  filter_upwards [SimplePower.gradientRep_add (spaceData hcong) (truncation hcong w δ)
    (0, smoothValue hcong φ), (smoothValue_representatives hcong φ).2.1] with x hx hφx
  simpa only [gradientRep_truncation, hφx] using hx

private theorem norm_add_rpow_bound {κ : ℝ} (hκ : 1 ≤ κ) (p q : Point d) :
    ‖p + q‖ ^ κ ≤ (2 : ℝ) ^ (κ - 1) * (‖p‖ ^ κ + ‖q‖ ^ κ) := by
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le p q) (by linarith)).trans
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖p‖₊ ‖q‖₊ hκ

/-- Positive density truncations remain admissible after adding any smooth periodic test. -/
theorem truncationAddSmooth_mem_Kc (hcong : HypothesisCongestionGrowth H DpH J)
    {w : X hcong} (hw : w ∈ K hcong) {δ : ℝ} (hδ : 0 < δ)
    (henergy : MemLp (fun x => ‖gradientRep hcong w x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)) / (densityRep hcong w x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (φ : StationaryMFGChallenge.Periodic.SmoothPeriodic d) :
    truncationAddSmooth hcong w δ φ ∈ Kc hcong := by
  have ht := truncation_mem_Kc hcong hw hδ henergy
  refine ⟨ht.1, ?_⟩
  have hκ := momentumExponent_gt_one hcong.hα hcong.hβ hcong.hτ.1
  have hφpow : MemLp (fun x => ‖φ.gradient x‖ ^
      (hcong.α * (1 + hcong.τ / hcong.β)))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    have hh : MemLp (fun x => ‖φ.gradient x‖ ^
        (hcong.α * (1 + hcong.τ / hcong.β))) ⊤ (cubeMeasure d) := by
      simpa only [ENNReal.toReal_ofReal (zero_lt_one.trans hκ).le,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
        using (smoothValue_representatives hcong φ).2.2.norm_rpow_div
          (ENNReal.ofReal (hcong.α * (1 + hcong.τ / hcong.β)))
    exact hh.mono_exponent le_top
  apply ((ht.2.add hφpow).const_mul ((2 : ℝ) ^
    (hcong.α * (1 + hcong.τ / hcong.β) - 1))).mono'
      (weightedEnergy_measurable hcong (truncationAddSmooth hcong w δ φ)).aestronglyMeasurable
  filter_upwards [gradientRep_truncationAddSmooth hcong w δ φ,
    densityRep_pos hcong ht] with x hpx hmx
  have hden : 1 ≤ densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1 := by
    linarith [Real.rpow_nonneg hmx.le hcong.τ]
  have hdenpos : 0 < densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1 :=
    zero_lt_one.trans_le hden
  change ‖‖gradientRep hcong (truncationAddSmooth hcong w δ φ) x‖ ^
    (hcong.α * (1 + hcong.τ / hcong.β)) /
      (densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpx]
  have hbound := div_le_div_of_nonneg_right
    (norm_add_rpow_bound hκ.le (gradientRep hcong w x) (φ.gradient x)) hdenpos.le
  have hφbound := div_le_self (by positivity : 0 ≤
    ‖φ.gradient x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β))) hden
  simp only [mul_div_assoc, add_div] at hbound
  apply hbound.trans
  change _ ≤ (2 : ℝ) ^ (hcong.α * (1 + hcong.τ / hcong.β) - 1) *
    (‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (densityRep hcong (truncation hcong w δ) x ^ hcong.τ + 1) +
      ‖φ.gradient x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hφbound) (by positivity)

end Domain
end

end Papers.FerreiraGomesUcer2025.Congestion
