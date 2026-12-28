/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.DualityMap
import AnalysisBase.Lp.Nemytskii
import AnalysisBase.Monotone.PowerMap
import AnalysisBase.Monotone.Pullback

/-!
# The real Lp duality map

For any measure and real exponent `p > 1`, integration against `|f|^(p-2) f` defines a
continuous functional. The construction uses Mathlib's bounded Hölder pairing; it requires
neither finiteness nor sigma-finiteness of the measure. The map `AnalysisBase.Lp.dualityMap` and
the integrability `AnalysisBase.Lp.memLp_dualityPower` its definition needs are in
`AnalysisBase.Spec.Lp.DualityMap`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology
open AnalysisBase.Monotone

namespace AnalysisBase.Lp

/-- Exact Lq norm of the pointwise duality power. -/
theorem norm_dualityPower {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    (eLpNorm (fun x => |f x| ^ (p - 2) * f x)
      (ENNReal.ofReal (Real.conjExponent p)) μ).toReal = ‖f‖ ^ (p - 1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hm : ENNReal.ofReal (Real.conjExponent p) * ENNReal.ofReal (p - 1) =
      ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hpq.symm.nonneg, mul_comm, hpq.sub_one_mul_conj]
  rw [← eLpNorm_norm _ (memLp_dualityPower hp f).aestronglyMeasurable]
  simp_rw [Real.norm_eq_abs, abs_rpow_sub_two_mul hp, ← Real.norm_eq_abs]
  rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable f) (sub_pos.mpr hp), hm]
  simp only [Lp.norm_def, ENNReal.toReal_rpow]

/-- Evaluation is the usual integral, independent of representatives. -/
theorem dualityMap_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f g : Lp ℝ (ENNReal.ofReal p) μ) :
    dualityMap hp f g = ∫ x, |f x| ^ (p - 2) * f x * g x ∂μ := by
  unfold dualityMap
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_dualityPower hp f).coeFn_toLp] with x hx
  simp [hx]

/-- Every integral defining the duality map is integrable. -/
theorem integrable_dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) (f g : Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun x => |f x| ^ (p - 2) * f x * g x) μ := by
  have := (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  exact (memLp_dualityPower hp f).integrable_mul (Lp.memLp g)

/-- Hölder's inequality gives the operator norm bound for the duality map. -/
theorem norm_dualityMap_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖dualityMap hp f‖ ≤ ‖f‖ ^ (p - 1) := by
  let q := Real.conjExponent p
  have hpq := Real.HolderConjugate.conjExponent hp
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  let F := (memLp_dualityPower hp f).toLp (fun x => |f x| ^ (p - 2) * f x)
  have hF : ‖F‖ = ‖f‖ ^ (p - 1) := by
    rw [Lp.norm_toLp]
    exact norm_dualityPower hp f
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg _) _)
  intro g
  change ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ _ _ F g‖ ≤ _
  have hb := L1.norm_integral_le ((ContinuousLinearMap.mul ℝ ℝ).holder 1 F g)
  rw [L1.integral_eq' ℝ] at hb
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).holder 1 F g‖ := hb
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖F‖ * ‖g‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖F‖ * ‖g‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    _ = ‖f‖ ^ (p - 1) * ‖g‖ := by rw [one_mul, hF]

/-- Pairing a function with its duality map gives its p-th power norm. -/
theorem dualityMap_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    dualityMap hp f f = ‖f‖ ^ p := by
  rw [dualityMap_apply]
  simp_rw [rpow_sub_two_mul_mul_self hp]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun x => by positivity
  have heq := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (le_of_lt (zero_lt_one.trans hp))] at heq
  rw [Lp.norm_def, heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
    Real.rpow_inv_rpow hI (ne_of_gt (zero_lt_one.trans hp))]
  simp only [Real.norm_eq_abs]

private theorem power_lower_bound_of_norm_and_self
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 < p) (A : X → StrongDual ℝ X)
    (hnorm : ∀ f, ‖A f‖ ≤ ‖f‖ ^ (p - 1))
    (hself : ∀ f, A f f = ‖f‖ ^ p) (f g : X) :
    (‖f‖ ^ (p - 1) - ‖g‖ ^ (p - 1)) * (‖f‖ - ‖g‖) ≤
      (A f - A g) (f - g) := by
  have hcross (u v : X) : A u v ≤ ‖u‖ ^ (p - 1) * ‖v‖ := by
    calc
      A u v ≤ ‖A u v‖ := le_abs_self _
      _ ≤ ‖A u‖ * ‖v‖ := (A u).le_opNorm v
      _ ≤ ‖u‖ ^ (p - 1) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hnorm u) (norm_nonneg v)
  have hpow (u : X) : ‖u‖ ^ p = ‖u‖ ^ (p - 1) * ‖u‖ := by
    have h := Real.rpow_add_one' (x := ‖u‖) (y := p - 1) (norm_nonneg u)
      (by linarith : p - 1 + 1 ≠ 0)
    simpa only [sub_add_cancel] using h
  simp only [sub_apply, map_sub, hself, hpow]
  nlinarith [hcross f g, hcross g f]

private theorem power_lower_bound_nonneg {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
  rcases le_total b a with hba | hab
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by linarith)))
      (sub_nonneg.mpr hba)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by linarith))) (sub_nonpos.mpr hab)

/-- The radial lower bound obtained from Hölder's inequality and the self-pairing identity. -/
theorem dualityMap_sub_lower_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f g : Lp ℝ (ENNReal.ofReal p) μ) :
    (‖f‖ ^ (p - 1) - ‖g‖ ^ (p - 1)) * (‖f‖ - ‖g‖) ≤
      (dualityMap hp f - dualityMap hp g) (f - g) :=
  power_lower_bound_of_norm_and_self hp (dualityMap hp) (norm_dualityMap_le hp)
    (dualityMap_self hp) f g

/-- The Lp duality map is monotone on every set. -/
theorem isMonotoneOperator_dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (D : Set (Lp ℝ (ENNReal.ofReal p) μ)) : IsMonotoneOperator D (dualityMap hp) := by
  intro f _ g _
  exact (power_lower_bound_nonneg hp (norm_nonneg f) (norm_nonneg g)).trans
    (dualityMap_sub_lower_bound hp f g)

/-- The Lp duality map is coercive, in the base-point difference sense, on every nonempty set. -/
theorem isCoerciveOperator_dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {D : Set (Lp ℝ (ENNReal.ofReal p) μ)} (hD : D.Nonempty) :
    IsCoerciveOperator D (dualityMap hp) := by
  apply isCoerciveOperator_of_power_lower_bound hD hp
  intro g _
  exact ⟨‖g‖ ^ (p - 1), ‖g‖, 0, fun f _ _ => dualityMap_sub_lower_bound hp f g⟩
/-- The Lp duality map is continuous in the norm topology of the strong dual. -/
theorem continuous_dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Continuous (dualityMap (μ := μ) hp) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have : ENNReal.HolderConjugate
      (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  let F (f : Lp ℝ (ENNReal.ofReal p) μ) :
      Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) μ :=
    (memLp_dualityPower hp f).toLp (fun x => |f x| ^ (p - 2) * f x)
  have hF : Continuous F := by
    apply continuous_iff_seqContinuous.mpr
    intro u u₀ hu
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n x => |u n x| ^ (p - 2) * u n x)
      (fun n => memLp_dualityPower hp (u n))
      (fun x => |u₀ x| ^ (p - 2) * u₀ x) (memLp_dualityPower hp u₀)).mpr
    apply tendsto_nemytskii (H := fun (_ : α) (v : ℝ) => |v| ^ (p - 2) * v)
      (fun _ => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => continuous_rpow_sub_two_mul hp)
      hp.le hpq.symm.lt.le (a := fun _ => 0) (C := 1)
      (by simp)
      ?_ (fun n => Lp.memLp (u n)) (Lp.memLp u₀)
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u₀).mp hu
    · exact Filter.Eventually.of_forall fun x v => by
        simp [abs_rpow_sub_two_mul hp, Real.norm_eq_abs, hpq.div_conj_eq_sub_one]
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ
    (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p)).continuous.comp hF

/-- Norm continuity implies hemicontinuity on every set. -/
theorem isHemicontinuousOperator_dualityMap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (D : Set (Lp ℝ (ENNReal.ofReal p) μ)) : IsHemicontinuousOperator D (dualityMap hp) :=
  isHemicontinuousOperator_of_continuousOn (continuous_dualityMap hp).continuousOn

end AnalysisBase.Lp
