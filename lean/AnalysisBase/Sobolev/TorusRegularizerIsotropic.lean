/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.TorusRegularizerIso
import AnalysisBase.Lp.DualityMap
import AnalysisBase.Lp.Nemytskii
import AnalysisBase.Monotone.PowerMap
import AnalysisBase.Monotone.OperatorCalculus
import AnalysisBase.Sobolev.Torus

/-!
# The isotropic regularizer on the torus Sobolev space

For `1 < p` the operator `u ↦ |u|^{p-2} u - div (|Du|^{p-2} Du)` on `W^{1,p}`, where `|Du|` is
the Euclidean length of the gradient, is the functional
`v ↦ ∫ |u|^{p-2} u v + ∫ |Du|^{p-2} ⟨Du, Dv⟩`.
It differs from the coordinatewise regularizer `Torus.regularizer`, which uses
`Σ_i |∂_i u|^{p-2} ∂_i u ∂_i v`, except when `d = 1` or `p = 2`.

The functional is assembled from the real `Lᵖ` duality map for the value and, for the gradient,
from the Hölder pairings against the `Lᵠ` fluxes `|Du|^{p-2} ∂_i u`, one per coordinate. These
fluxes are Nemytskii images of the Euclidean gradient field, which gives their `Lᵠ` membership
and continuity in `u`.

Main results: the pairing formula `regularizerIso_apply`, norm continuity
`continuous_regularizerIso`, monotonicity and hemicontinuity, the energy identity
`regularizerIso_self`, the lower bound `norm_rpow_le_regularizerIso_self` (constant `1`, no
dependence on `d`), and, for `2 ≤ p`, the quantitative bound
`norm_sub_rpow_le_regularizerIso_sub` with constant `2^(1-p)`.
-/

noncomputable section

open MeasureTheory Filter Topology
open AnalysisBase.Domains AnalysisBase.Monotone
open scoped ENNReal BigOperators

namespace AnalysisBase.Sobolev.Torus

/-! ### A pointwise inequality in inner product spaces -/

private theorem power_identity (X Y x y ip δ : ℝ) (hd : δ ^ 2 = x ^ 2 - 2 * ip + y ^ 2) :
    X * x ^ 2 - X * ip - Y * ip + Y * y ^ 2 =
      (X + Y) / 2 * δ ^ 2 + (X - Y) / 2 * (x ^ 2 - y ^ 2) := by
  rw [hd]; ring

/-- For `2 ≤ p` the power map is uniformly monotone in every real inner product space:
`⟪|a|^{p-2} a - |b|^{p-2} b, a - b⟫ ≥ 2^{1-p} |a - b|^p`. -/
theorem two_rpow_mul_norm_sub_rpow_le_inner_powerMap_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 ≤ p) (a b : E) :
    (2 : ℝ) ^ (1 - p) * ‖a - b‖ ^ p ≤ inner ℝ (powerMap p a - powerMap p b) (a - b) := by
  have hs : 0 ≤ p - 2 := by linarith
  have hX : 0 ≤ ‖a‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hY : 0 ≤ ‖b‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hid : inner ℝ (powerMap p a - powerMap p b) (a - b) =
      (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) / 2 * ‖a - b‖ ^ 2 +
        (‖a‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) / 2 * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    have hd : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := norm_sub_sq_real a b
    rw [← power_identity _ _ _ _ _ _ hd]
    simp only [powerMap, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring
  have hsecond : 0 ≤ (‖a‖ ^ (p - 2) - ‖b‖ ^ (p - 2)) / 2 * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    apply mul_nonneg_iff.mpr
    rcases le_total ‖b‖ ‖a‖ with h | h
    · left
      refine ⟨by linarith [Real.rpow_le_rpow (norm_nonneg b) h hs], ?_⟩
      nlinarith [norm_nonneg a, norm_nonneg b]
    · right
      refine ⟨by linarith [Real.rpow_le_rpow (norm_nonneg a) h hs], ?_⟩
      nlinarith [norm_nonneg a, norm_nonneg b]
  -- the larger of the two norms is at least half of `‖a - b‖`
  have hsum : ‖a - b‖ / 2 ≤ max ‖a‖ ‖b‖ := by
    have := norm_sub_le a b
    have := le_max_left ‖a‖ ‖b‖
    have := le_max_right ‖a‖ ‖b‖
    linarith
  have hM : (‖a - b‖ / 2) ^ (p - 2) ≤ ‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2) := by
    refine (Real.rpow_le_rpow (by positivity) hsum hs).trans ?_
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hδ : 0 ≤ ‖a - b‖ := norm_nonneg _
  have hpow : ‖a - b‖ ^ p = ‖a - b‖ ^ (p - 2) * ‖a - b‖ ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add' hδ (by linarith)]
    congr 1; ring
  have hhalf : (‖a - b‖ / 2) ^ (p - 2) = ‖a - b‖ ^ (p - 2) * (2 : ℝ) ^ (2 - p) := by
    rw [Real.div_rpow hδ (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    congr 2; ring
  have h2 : (2 : ℝ) ^ (1 - p) = (2 : ℝ) ^ (2 - p) / 2 := by
    rw [show (1 - p) = (2 - p) - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [hid, hpow, h2]
  have hd2 : 0 ≤ ‖a - b‖ ^ 2 := by positivity
  have hc : 0 ≤ (2 : ℝ) ^ (2 - p) := by positivity
  have key : ‖a - b‖ ^ (p - 2) * (2 : ℝ) ^ (2 - p) ≤ ‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2) := by
    rw [← hhalf]; exact hM
  nlinarith [mul_le_mul_of_nonneg_right key hd2]


/-! ### The Hölder pairing and the coordinate fluxes -/

section Flux

variable {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

private theorem pairing_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (hp : 1 < p)
    (h : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) μ) (g : Lp ℝ (ENNReal.ofReal p) μ) :
    isoPairing μ hp h g = ∫ x, h x * g x ∂μ := by
  have hpq := Real.HolderConjugate.conjExponent hp
  let : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  unfold isoPairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

private theorem continuous_pairing {α : Type*} [MeasurableSpace α] (μ : Measure α) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] :
    Continuous (isoPairing μ hp) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  let : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent p))
    (ENNReal.ofReal p)).continuous

private theorem gradientField_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : W1p d q)
    (x : UnitAddTorus (Fin d)) (i : Fin d) : (gradientField u x).ofLp i = gradient i u x := rfl

private theorem flux_apply (p : ℝ) (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    isoFluxCoord p i w = ‖w‖ ^ (p - 2) * w i := by
  simp [isoFluxCoord, powerMap]

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private theorem inner_powerMap_gradientField {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u v : W1p d q) (x : UnitAddTorus (Fin d)) :
    inner ℝ (powerMap p (gradientField u x)) (gradientField v x) =
      ∑ i : Fin d, isoFluxCoord p i (gradientField u x) * gradient i v x := by
  simp only [PiLp.inner_apply, flux_apply, gradientField, RCLike.inner_apply, conj_trivial,
    powerMap, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem isoFlux_ae (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) (i : Fin d) :
    isoFlux hp u i =ᵐ[torusMeasure d] fun x => isoFluxCoord p i (gradientField u x) :=
  (memLp_isoFluxCoord hp u i).coeFn_toLp

/-- The gradient field of a sequence converging in `W^{1,p}` converges in `Lᵖ`. -/
private theorem tendsto_eLpNorm_gradientField {u : ℕ → W1p d (ENNReal.ofReal p)}
    {u₀ : W1p d (ENNReal.ofReal p)} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => eLpNorm (gradientField (u n) - gradientField u₀) (ENNReal.ofReal p)
      (torusMeasure d)) atTop (𝓝 0) := by
  have hcomp (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => ‖gradient i (u n) x - gradient i u₀ x‖) (ENNReal.ofReal p) (torusMeasure d))
      atTop (𝓝 0) := by
    have h := ((gradient (p := ENNReal.ofReal p) i).continuous.tendsto u₀).comp hu
    have h1 := h.sub_const (gradient i u₀)
    rw [sub_self] at h1
    have h2 : Tendsto (fun n => ‖gradient i (u n) - gradient i u₀‖ₑ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : Lp ℝ (ENNReal.ofReal p)
        (torusMeasure d))).comp h1
    refine h2.congr fun n => ?_
    rw [Lp.enorm_def]
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (((Lp.aestronglyMeasurable
      (gradient i (u n))).sub (Lp.aestronglyMeasurable (gradient i u₀))).norm) ?_
    filter_upwards [Lp.coeFn_sub (gradient i (u n)) (gradient i u₀)] with x hx
    rw [hx]
    simp
  have hsum : Tendsto (fun n => ∑ i : Fin d, eLpNorm
      (fun x => ‖gradient i (u n) x - gradient i u₀ x‖) (ENNReal.ofReal p) (torusMeasure d))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hcomp i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  have hle := eLpNorm_sum_le (μ := torusMeasure d) (p := ENNReal.ofReal p)
    (s := Finset.univ) (f := fun (i : Fin d) x => ‖gradient i (u n) x - gradient i u₀ x‖)
    (by simpa using (Fact.out : 1 ≤ ENNReal.ofReal p))
  refine le_trans (eLpNorm_mono ((memLp_gradientField (u n)).aestronglyMeasurable.sub
    (memLp_gradientField u₀).aestronglyMeasurable) fun x => ?_) hle
  have hx : ‖(gradientField (u n) - gradientField u₀) x‖ ≤
      ∑ i : Fin d, ‖gradient i (u n) x - gradient i u₀ x‖ := by
    have : (gradientField (u n) - gradientField u₀) x =
        ∑ i : Fin d, (gradient i (u n) x - gradient i u₀ x) •
          EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [gradientField, Pi.single_apply, Finset.sum_apply]
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [norm_smul]
  refine hx.trans ?_
  rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]


/-- The coordinate fluxes depend continuously on the Sobolev function. -/
private theorem continuous_isoFlux (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (i : Fin d) :
    Continuous (fun u : W1p d (ENNReal.ofReal p) => isoFlux hp u i) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  apply continuous_iff_seqContinuous.mpr
  intro u u₀ hu
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n x => isoFluxCoord p i (gradientField (u n) x)) (fun n => memLp_isoFluxCoord hp (u n) i)
    (fun x => isoFluxCoord p i (gradientField u₀ x)) (memLp_isoFluxCoord hp u₀ i)).mpr
  exact AnalysisBase.Lp.tendsto_nemytskii
    (H := fun (_ : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) => isoFluxCoord p i w)
    (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => continuous_isoFluxCoord hp i)
    hp.le hpq.symm.lt.le (a := fun _ => 0) (C := 1) (by simp)
    (Filter.Eventually.of_forall fun x v => isoFluxCoord_growth hp i v)
    (u := fun n => gradientField (u n)) (u₀ := gradientField u₀)
    (fun n => memLp_gradientField (u n)) (memLp_gradientField u₀)
    (tendsto_eLpNorm_gradientField hu)

end Flux

/-! ### The operator -/

section Properties

variable {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

private theorem integrable_flux_mul (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) (i : Fin d)
    (g : Lp ℝ (ENNReal.ofReal p) (torusMeasure d)) :
    Integrable (fun x => isoFluxCoord p i (gradientField u x) * g x) (torusMeasure d) := by
  have := (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  exact (memLp_isoFluxCoord hp u i).integrable_mul (Lp.memLp g)

private theorem integrable_inner_powerMap (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    Integrable (fun x => inner ℝ (powerMap p (gradientField u x)) (gradientField v x))
      (torusMeasure d) := by
  simp_rw [inner_powerMap_gradientField]
  exact integrable_finsetSum _ fun i _ => integrable_flux_mul hp u i _

private theorem integrable_inner_powerMap_sub (hp : 1 < p)
    (u v w : W1p d (ENNReal.ofReal p)) :
    Integrable (fun x => inner ℝ (powerMap p (gradientField u x) - powerMap p (gradientField v x))
      (gradientField w x)) (torusMeasure d) := by
  simp_rw [inner_sub_left]
  exact (integrable_inner_powerMap hp u w).sub (integrable_inner_powerMap hp v w)

private theorem integrable_scalar_sub (hp : 1 < p) (u v w : W1p d (ENNReal.ofReal p)) :
    Integrable (fun x => (|value u x| ^ (p - 2) * value u x - |value v x| ^ (p - 2) * value v x) *
      value w x) (torusMeasure d) := by
  simp_rw [sub_mul]
  exact (AnalysisBase.Lp.integrable_dualityMap hp _ _).sub
    (AnalysisBase.Lp.integrable_dualityMap hp _ _)

/-- Splitting the regularizer into the value part and the gradient part. -/
theorem regularizerIso_apply_split (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    regularizerIso hp u v = AnalysisBase.Lp.dualityMap hp (value u) (value v) +
      ∫ x, inner ℝ (powerMap p (gradientField u x)) (gradientField v x) ∂torusMeasure d := by
  simp only [regularizerIso, add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, pairing_apply]
  congr 1
  simp_rw [inner_powerMap_gradientField]
  rw [integral_finsetSum _ fun i _ => integrable_flux_mul hp u i _]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [isoFlux_ae hp u i] with x hx
  rw [hx]

/-- The Euclidean norm of the gradient field. -/
theorem norm_gradientField_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : W1p d q)
    (x : UnitAddTorus (Fin d)) :
    ‖gradientField u x‖ = Real.sqrt (∑ i : Fin d, gradient i u x ^ 2) := by
  simp [gradientField, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- The isotropic regularizer pairs `u` with `v` by
`∫ |u|^{p-2} u v + ∫ ‖Du‖^{p-2} ⟨Du, Dv⟩`, where `‖Du‖` is the Euclidean norm of the gradient
`gradientField u`. -/
theorem regularizerIso_apply (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    regularizerIso hp u v =
      (∫ x, |value u x| ^ (p - 2) * value u x * value v x ∂torusMeasure d) +
      ∫ x, ‖gradientField u x‖ ^ (p - 2) * ∑ i : Fin d, gradient i u x * gradient i v x
        ∂torusMeasure d := by
  rw [regularizerIso_apply_split, AnalysisBase.Lp.dualityMap_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_powerMap_gradientField, flux_apply, gradientField_apply, Finset.mul_sum,
    mul_assoc]

/-- Every integral in `regularizerIso_apply` is integrable. -/
theorem integrable_regularizerIso_gradient (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    Integrable (fun x => ‖gradientField u x‖ ^ (p - 2) *
      ∑ i : Fin d, gradient i u x * gradient i v x) (torusMeasure d) := by
  refine (integrable_inner_powerMap hp u v).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_powerMap_gradientField, flux_apply, gradientField_apply, Finset.mul_sum,
    mul_assoc]

/-- Every pairing `u ↦ regularizerIso hp u w` is continuous in the norm of `W^{1,p}`. -/
theorem continuous_regularizerIso_apply (hp : 1 < p) (w : W1p d (ENNReal.ofReal p)) :
    Continuous (fun u : W1p d (ENNReal.ofReal p) => regularizerIso hp u w) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have e : (fun u : W1p d (ENNReal.ofReal p) => regularizerIso hp u w) = fun u =>
      AnalysisBase.Lp.dualityMap hp (value u) (value w) +
        ∑ i : Fin d, isoPairing (torusMeasure d) hp (isoFlux hp u i) (gradient i w) := by
    funext u
    simp only [regularizerIso, add_apply, ContinuousLinearMap.comp_apply, sum_apply]
  rw [e]
  exact (((AnalysisBase.Lp.continuous_dualityMap hp).comp value.continuous).clm_apply
    continuous_const).add (continuous_finsetSum _ fun i _ =>
      ((continuous_pairing _ hp).comp (continuous_isoFlux hp i)).clm_apply continuous_const)

/-- Along every line the isotropic regularizer pairing is continuous. -/
theorem continuous_regularizerIso_line (hp : 1 < p) (u ν : W1p d (ENNReal.ofReal p)) :
    Continuous (fun t : ℝ => regularizerIso hp (u + t • ν) ν) :=
  (continuous_regularizerIso_apply hp ν).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- The isotropic regularizer is hemicontinuous on every set. -/
theorem isHemicontinuousOperator_regularizerIso (hp : 1 < p)
    (D : Set (W1p d (ENNReal.ofReal p))) : IsHemicontinuousOperator D (regularizerIso hp) := by
  intro u _ v _ w
  exact ((continuous_regularizerIso_apply hp w).comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))).continuousOn

private theorem value_sub_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (u v : W1p d q) :
    ∀ᵐ x ∂torusMeasure d, value (u - v) x = value u x - value v x := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (value u) (value v)] with x hx
  simpa using hx

private theorem gradientField_sub_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (u v : W1p d q) :
    ∀ᵐ x ∂torusMeasure d,
      gradientField (u - v) x = gradientField u x - gradientField v x := by
  have h (i : Fin d) : ∀ᵐ x ∂torusMeasure d,
      gradient i (u - v) x = gradient i u x - gradient i v x := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (gradient i u) (gradient i v)] with x hx
    simpa using hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  ext i
  exact hx i

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private theorem scalar_two_rpow_le (hp2 : 2 ≤ p) (a b : ℝ) :
    (2 : ℝ) ^ (1 - p) * |a - b| ^ p ≤ (|a| ^ (p - 2) * a - |b| ^ (p - 2) * b) * (a - b) := by
  have h := two_rpow_mul_norm_sub_rpow_le_inner_powerMap_sub hp2 a b
  simpa [powerMap_real, Real.norm_eq_abs, mul_comm] using h

/-- The pairing of a difference of regularizer values, in terms of pointwise integrands. -/
theorem regularizerIso_sub_apply (hp : 1 < p) (u v w : W1p d (ENNReal.ofReal p)) :
    (regularizerIso hp u - regularizerIso hp v) w =
      (∫ x, (|value u x| ^ (p - 2) * value u x - |value v x| ^ (p - 2) * value v x) *
        value w x ∂torusMeasure d) +
      ∫ x, inner ℝ (powerMap p (gradientField u x) - powerMap p (gradientField v x))
        (gradientField w x) ∂torusMeasure d := by
  rw [sub_apply, regularizerIso_apply_split, regularizerIso_apply_split,
    AnalysisBase.Lp.dualityMap_apply, AnalysisBase.Lp.dualityMap_apply]
  simp_rw [sub_mul, inner_sub_left]
  rw [integral_sub (AnalysisBase.Lp.integrable_dualityMap hp _ _)
      (AnalysisBase.Lp.integrable_dualityMap hp _ _),
    integral_sub (integrable_inner_powerMap hp u w) (integrable_inner_powerMap hp v w)]
  ring

/-- The difference pairing with `u - v`. -/
theorem regularizerIso_sub_self_sub (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    (regularizerIso hp u - regularizerIso hp v) (u - v) =
      (∫ x, (|value u x| ^ (p - 2) * value u x - |value v x| ^ (p - 2) * value v x) *
        (value u x - value v x) ∂torusMeasure d) +
      ∫ x, inner ℝ (powerMap p (gradientField u x) - powerMap p (gradientField v x))
        (gradientField u x - gradientField v x) ∂torusMeasure d := by
  rw [regularizerIso_sub_apply]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [value_sub_ae u v] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [gradientField_sub_ae u v] with x hx
    rw [hx]

/-- The isotropic regularizer is monotone on every set. -/
theorem isMonotoneOperator_regularizerIso (hp : 1 < p)
    (D : Set (W1p d (ENNReal.ofReal p))) : IsMonotoneOperator D (regularizerIso hp) := by
  intro u _ v _
  rw [regularizerIso_sub_self_sub]
  exact add_nonneg
    (integral_nonneg fun x => rpow_sub_two_mul_sub_nonneg hp _ _)
    (integral_nonneg fun x => inner_powerMap_sub_nonneg hp _ _)

/-- The isotropic regularizer vanishes at the origin. -/
theorem regularizerIso_zero (hp : 1 < p) :
    regularizerIso (d := d) hp (0 : W1p d (ENNReal.ofReal p)) = 0 := by
  ext v
  rw [regularizerIso_apply]
  have hv : ∀ᵐ x ∂torusMeasure d, value (0 : W1p d (ENNReal.ofReal p)) x = 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have hg (i : Fin d) : ∀ᵐ x ∂torusMeasure d, gradient i (0 : W1p d (ENNReal.ofReal p)) x = 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have h1 : (∫ x, |value (0 : W1p d (ENNReal.ofReal p)) x| ^ (p - 2) *
      value (0 : W1p d (ENNReal.ofReal p)) x * value v x ∂torusMeasure d) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with x hx
    simp
  have h2 : (∫ x, ‖gradientField (0 : W1p d (ENNReal.ofReal p)) x‖ ^ (p - 2) *
      ∑ i : Fin d, gradient i (0 : W1p d (ENNReal.ofReal p)) x * gradient i v x
        ∂torusMeasure d) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_all_iff.mpr hg] with x hx
    simp
  rw [h1, h2]
  simp

/-- The `p`th power of the `Lᵖ` norm is the integral of the `p`th power. -/
theorem norm_rpow_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hp : 1 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) : ‖f‖ ^ p = ∫ x, |f x| ^ p ∂μ := by
  rw [← AnalysisBase.Lp.dualityMap_self hp f, AnalysisBase.Lp.dualityMap_apply]
  simp_rw [rpow_sub_two_mul_mul_self hp]

/-- The energy identity: pairing the regularizer with its input gives the `p`-energy of the
value and of the Euclidean gradient. -/
theorem regularizerIso_self (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) :
    regularizerIso hp u u =
      ‖value u‖ ^ p + ∫ x, ‖gradientField u x‖ ^ p ∂torusMeasure d := by
  rw [regularizerIso_apply_split, AnalysisBase.Lp.dualityMap_self]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact inner_powerMap_self hp _

omit [Fact (1 ≤ ENNReal.ofReal p)] in
private theorem integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  have := hf.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le] using this

private theorem norm_eq_component' {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : W1p d q) :
    ‖u‖ = ‖value u‖ ∨ ∃ i : Fin d, ‖u‖ = ‖gradient i u‖ := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · left
    rw [norm_eq]
    have hz : (fun i : Fin d => gradient i u) = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero, max_eq_left (norm_nonneg _)]
  · rcases max_choice ‖value u‖ ‖fun i : Fin d => gradient i u‖ with hv | hg
    · exact Or.inl ((norm_eq u).trans hv)
    · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (fun i : Fin d => gradient i u)).1
      exact Or.inr ⟨i, ((norm_eq u).trans hg).trans hi.symm⟩

/-- Each coordinate derivative is controlled by the `p`-energy of the Euclidean gradient. -/
theorem norm_gradient_rpow_le_integral (hp : 1 < p) (u : W1p d (ENNReal.ofReal p))
    (i : Fin d) : ‖gradient i u‖ ^ p ≤ ∫ x, ‖gradientField u x‖ ^ p ∂torusMeasure d := by
  rw [norm_rpow_eq_integral hp]
  refine integral_mono ?_ (integrable_norm_rpow_of_memLp (zero_lt_one.trans hp)
    (memLp_gradientField u)) fun x => ?_
  · simpa only [Real.norm_eq_abs] using
      integrable_norm_rpow_of_memLp (zero_lt_one.trans hp) (Lp.memLp (gradient i u))
  · exact Real.rpow_le_rpow (abs_nonneg _) (by
      simpa [Real.norm_eq_abs, gradientField_apply] using PiLp.norm_apply_le (gradientField u x) i)
      (zero_lt_one.trans hp).le

/-- The maximum Sobolev norm to the `p` is at most the `p`-energy of value and Euclidean
gradient. -/
theorem norm_rpow_le_energy (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) :
    ‖u‖ ^ p ≤ ‖value u‖ ^ p + ∫ x, ‖gradientField u x‖ ^ p ∂torusMeasure d := by
  have hI : 0 ≤ ∫ x, ‖gradientField u x‖ ^ p ∂torusMeasure d :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rcases norm_eq_component' u with hv | ⟨i, hi⟩
  · rw [hv]; linarith
  · rw [hi]
    linarith [norm_gradient_rpow_le_integral hp u i,
      Real.rpow_nonneg (norm_nonneg (value u)) p]

/-- The regularizer energy bounds the `p`th power of the maximum Sobolev norm, with constant `1`
independent of the dimension. -/
theorem norm_rpow_le_regularizerIso_self (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) :
    ‖u‖ ^ p ≤ regularizerIso hp u u := by
  rw [regularizerIso_self]
  exact norm_rpow_le_energy hp u

/-- For `2 ≤ p` the isotropic regularizer is uniformly monotone, with constant `2^(1-p)`. -/
theorem norm_sub_rpow_le_regularizerIso_sub (hp : 1 < p) (hp2 : 2 ≤ p)
    (u v : W1p d (ENNReal.ofReal p)) :
    (2 : ℝ) ^ (1 - p) * ‖u - v‖ ^ p ≤
      (regularizerIso hp u - regularizerIso hp v) (u - v) := by
  have hc : 0 ≤ (2 : ℝ) ^ (1 - p) := by positivity
  rw [regularizerIso_sub_apply]
  have hs : (2 : ℝ) ^ (1 - p) * ‖value (u - v)‖ ^ p ≤
      ∫ x, (|value u x| ^ (p - 2) * value u x - |value v x| ^ (p - 2) * value v x) *
        value (u - v) x ∂torusMeasure d := by
    rw [norm_rpow_eq_integral hp, ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => by positivity)
      (integrable_scalar_sub hp u v (u - v)) ?_
    filter_upwards [value_sub_ae u v] with x hx
    rw [hx]
    exact scalar_two_rpow_le hp2 (value u x) (value v x)
  have hg : (2 : ℝ) ^ (1 - p) * ∫ x, ‖gradientField (u - v) x‖ ^ p ∂torusMeasure d ≤
      ∫ x, inner ℝ (powerMap p (gradientField u x) - powerMap p (gradientField v x))
        (gradientField (u - v) x) ∂torusMeasure d := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => by positivity)
      (integrable_inner_powerMap_sub hp u v (u - v)) ?_
    filter_upwards [gradientField_sub_ae u v] with x hx
    rw [hx]
    exact two_rpow_mul_norm_sub_rpow_le_inner_powerMap_sub hp2 _ _
  calc (2 : ℝ) ^ (1 - p) * ‖u - v‖ ^ p
      ≤ (2 : ℝ) ^ (1 - p) * (‖value (u - v)‖ ^ p +
          ∫ x, ‖gradientField (u - v) x‖ ^ p ∂torusMeasure d) :=
        mul_le_mul_of_nonneg_left (norm_rpow_le_energy hp (u - v)) hc
    _ ≤ _ := by linarith

end Properties

end AnalysisBase.Sobolev.Torus
