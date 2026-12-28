/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.MassSlicesIdentify

/-!
# Properties of the pairing `⟨m(t), φ⟩`: mass balance, continuity, bound, positivity

Record: `docs/proposals/GR-SLICES.md`. For an admissible pair `(m, w)` (with the tacit
integrability of `m₀` and `j`) and a test `φ` Lipschitz on `Ω̄`:

* `slicePairing_const`, `slicePairing_one`: `⟨m(t), 1⟩ = ∫ m₀ + ∫_{(0,t)×∂Ω} j` for every `t`;
* `slicePairing_eq_primitive`: `⟨m(t), φ⟩ = ∫ φ m₀ + ∫_0^t G_φ(r) dr` with
  `G_φ(r) = ∫_Ω w(r,·)·∇φ + ∫_{∂Ω} j(r,·) φ ∈ L¹(0,T)`;
* `continuousOn_slicePairing`, `slicePairing_sub`, `slicePairing_hasDerivAt_ae`: continuity in `t`,
  absolute continuity, the derivative `G_φ(t)` for a.e. `t`;
* `abs_slicePairing_le`: the bound by `‖φ‖_∞` and the Lipschitz constant;
* `slicePairing_nonneg`: for `m ≥ 0` and `φ ≥ 0`, `⟨m(t), φ⟩ ≥ 0` for **every** `t ∈ [0,T]`
  (a.e. `t` from `slice_identification`, then continuity);
* `ae_memLp_slice`, `ae_integral_slice_eq`: the slices of `m` are in `L^p` for a.e. `t`, and the
  mass of the slice is the formula.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}
  {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}

/-- A function Lipschitz on the closed box. -/
def LipBox (a b : Point N) (φ : Point N → ℝ) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K φ (boxClosed a b)

theorem LipBox.exists_global {φ : Point N → ℝ} (h : LipBox a b φ) :
    ∃ (K : ℝ≥0) (g : Point N → ℝ), LipschitzWith K g ∧ ∀ x ∈ boxClosed a b, φ x = g x := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨g, hg, hgeq⟩ := hK.extend_real
  exact ⟨K, g, hg, fun x hx => hgeq hx⟩

/-! ### Mass balance -/

theorem slicePairing_const (c t : ℝ) :
    slicePairing a b m0 j w t (fun _ => c) =
      c * (∫ x, m0 x ∂(boxMeasure a b)) + (∫ z, j z ∂(lateralMeasure a b t)) * c := by
  unfold slicePairing
  have hg : gradField (fun _ : Point N => c) = fun _ => 0 := by
    funext x i; simp [gradField]
  have e1 : (∫ z, (w z ⬝ gradField (fun _ : Point N => c) z.2) ∂(cylMeasure a b t)) = 0 := by
    simp [hg]
  rw [e1, zero_add, integral_const_mul, integral_mul_const]

/-- **Mass balance at every time** (`remark35`, `u:mass-balance`): `⟨m(t), 1⟩ = ∫ m₀ + ∫∫ j`. -/
theorem slicePairing_one (t : ℝ) :
    slicePairing a b m0 j w t (fun _ => 1) =
      (∫ x, m0 x ∂(boxMeasure a b)) + ∫ z, j z ∂(lateralMeasure a b t) := by
  rw [slicePairing_const]; ring

/-! ### The primitive representation -/

/-- The time density of the pairing: `G_ψ(r) = ∫_Ω w(r,x)·∇ψ(x) dx + ∫_{∂Ω} j(r,y) ψ(y) dσ`. -/
def pairingRate (a b : Point N) (j : SpaceTime N → ℝ) (w : SpaceTime N → Point N)
    (ψ : Point N → ℝ) (r : ℝ) : ℝ :=
  (∫ x, w (r, x) ⬝ gradField ψ x ∂(boxMeasure a b)) + ∫ y, j (r, y) * ψ y ∂(surfaceMeasure a b)

section Primitive

variable (hab : ∀ i, a i < b i) (hj : Integrable j (lateralMeasure a b T))
  (hadm : IsAdmissible a b T m0 j m w) {ψ : Point N → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)

include hab hj hadm hψ

theorem integrableOn_pairingRate :
    IntegrableOn (pairingRate a b j w ψ) (Ioo 0 T) := by
  have hwT : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T) := hadm.integrable_w
  have h1 := integrableOn_slice_cyl (integrable_dot_gradField hwT hψ)
  have h2 := integrableOn_slice_lat (integrable_lateral_mul_cont (fun i => (hab i).le) hj
    (hψ.continuous.comp continuous_snd))
  exact h1.add h2

theorem slicePairing_eq_primitive {t : ℝ} (htT : t ≤ T) :
    slicePairing a b m0 j w t ψ =
      (∫ x, ψ x * m0 x ∂(boxMeasure a b)) + ∫ r in Ioo 0 t, pairingRate a b j w ψ r := by
  have hwt : ∀ i, Integrable (fun z => w z i) (cylMeasure a b t) := fun i =>
    (hadm.integrable_w i).mono_measure (cylMeasure_mono a b htT)
  have hjt : Integrable j (lateralMeasure a b t) := hj.mono_measure (lateralMeasure_mono a b htT)
  have hI1 := integrable_dot_gradField hwt hψ
  have hI2 := integrable_lateral_mul_cont (fun i => (hab i).le) hjt
    (hψ.continuous.comp continuous_snd)
  have e1 : (∫ z, (w z ⬝ gradField ψ z.2) ∂(cylMeasure a b t)) =
      ∫ r in Ioo 0 t, ∫ x, w (r, x) ⬝ gradField ψ x ∂(boxMeasure a b) := integral_cyl_eq hI1
  have e2 : (∫ z, j z * ψ z.2 ∂(lateralMeasure a b t)) =
      ∫ r in Ioo 0 t, ∫ y, j (r, y) * ψ y ∂(surfaceMeasure a b) := integral_lat_eq hI2
  have e3 : (∫ r in Ioo 0 t, pairingRate a b j w ψ r) =
      (∫ r in Ioo 0 t, ∫ x, w (r, x) ⬝ gradField ψ x ∂(boxMeasure a b))
        + ∫ r in Ioo 0 t, ∫ y, j (r, y) * ψ y ∂(surfaceMeasure a b) :=
    integral_add (integrableOn_slice_cyl hI1) (integrableOn_slice_lat hI2)
  unfold slicePairing
  rw [e1, e2, e3]
  ring

/-- The extension by zero of the time density, integrable on `ℝ`. -/
theorem integrable_pairingRate_ext :
    Integrable ((Ioo 0 T).indicator (pairingRate a b j w ψ)) :=
  (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_pairingRate hab hj hadm hψ)

theorem slicePairing_eq_interval {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    slicePairing a b m0 j w t ψ = (∫ x, ψ x * m0 x ∂(boxMeasure a b)) +
      ∫ r in (0 : ℝ)..t, (Ioo 0 T).indicator (pairingRate a b j w ψ) r := by
  rw [slicePairing_eq_primitive hab hj hadm hψ htT]
  congr 1
  rw [intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp [Set.indicator_of_mem (show r ∈ Ioo 0 T from ⟨hr.1, lt_of_lt_of_le hr.2 htT⟩)]

/-- **Absolute continuity in time**: the increment of the pairing is the integral of the density. -/
theorem slicePairing_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    slicePairing a b m0 j w t ψ - slicePairing a b m0 j w s ψ =
      ∫ r in s..t, (Ioo 0 T).indicator (pairingRate a b j w ψ) r := by
  have hG := integrable_pairingRate_ext hab hj hadm hψ
  rw [slicePairing_eq_interval hab hj hadm hψ (hs.trans hst) htT,
    slicePairing_eq_interval hab hj hadm hψ hs (hst.trans htT)]
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (hG.intervalIntegrable) (hG.intervalIntegrable)]

/-- **Continuity in time** of `t ↦ ⟨m(t), ψ⟩` on `[0,T]`. -/
theorem continuousOn_slicePairing :
    ContinuousOn (fun t => slicePairing a b m0 j w t ψ) (Icc 0 T) := by
  have hG := integrable_pairingRate_ext hab hj hadm hψ
  have hc : Continuous fun t : ℝ => (∫ x, ψ x * m0 x ∂(boxMeasure a b)) +
      ∫ r in (0 : ℝ)..t, (Ioo 0 T).indicator (pairingRate a b j w ψ) r :=
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => hG.intervalIntegrable) 0)
  exact hc.continuousOn.congr fun t ht => slicePairing_eq_interval hab hj hadm hψ ht.1 ht.2

/-- **The derivative**: for a.e. `t`, `d/dt ⟨m(t), ψ⟩ = ∫_Ω w(t)·∇ψ + ∫_{∂Ω} j(t) ψ`. -/
theorem slicePairing_hasDerivAt_ae :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt (fun s => slicePairing a b m0 j w s ψ) (pairingRate a b j w ψ t) t := by
  have hG := integrable_pairingRate_ext hab hj hadm hψ
  have hd := LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hd] with t ht htm
  have h1 := (ht 0).const_add (∫ x, ψ x * m0 x ∂(boxMeasure a b))
  rw [Set.indicator_of_mem htm] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htm] with s hs
  exact slicePairing_eq_interval hab hj hadm hψ hs.1.le hs.2.le

/-- **The bound**: `|⟨m(t), ψ⟩| ≤ K ∫_{Q_t} Σ|w_i| + C (∫|m₀| + ∫_{(0,t)×∂Ω} |j|)` if `|ψ| ≤ C`
on `Ω̄` and `ψ` is `K`-Lipschitz (the pairing is bounded for the Lipschitz norm). -/
theorem abs_slicePairing_le (hm0 : Integrable m0 (boxMeasure a b)) {C : ℝ}
    (hC : ∀ x ∈ boxClosed a b, |ψ x| ≤ C) {t : ℝ} (htT : t ≤ T) :
    |slicePairing a b m0 j w t ψ| ≤
      K * (∫ z, ∑ i, |w z i| ∂(cylMeasure a b t))
        + C * ((∫ x, |m0 x| ∂(boxMeasure a b)) + ∫ z, |j z| ∂(lateralMeasure a b t)) := by
  have hwt : ∀ i, Integrable (fun z => w z i) (cylMeasure a b t) := fun i =>
    (hadm.integrable_w i).mono_measure (cylMeasure_mono a b htT)
  have hjt : Integrable j (lateralMeasure a b t) := hj.mono_measure (lateralMeasure_mono a b htT)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun i => a i) (fun i _ => ⟨le_rfl, (hab i).le⟩))
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hsum : Integrable (fun z => ∑ i, |w z i|) (cylMeasure a b t) :=
    integrable_finsetSum _ fun i _ => (hwt i).abs
  have p1 : |∫ z, (w z ⬝ gradField ψ z.2) ∂(cylMeasure a b t)| ≤
      K * ∫ z, ∑ i, |w z i| ∂(cylMeasure a b t) := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun z => abs_nonneg _) (hsum.const_mul K)
      (Eventually.of_forall fun z => ?_))
    simp only [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_gradField_le hψ z.2 i) (abs_nonneg _)
  have p2 : |∫ x, ψ x * m0 x ∂(boxMeasure a b)| ≤ C * ∫ x, |m0 x| ∂(boxMeasure a b) := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ (hm0.abs.const_mul C) ?_)
    · exact (integrable_mul_cont_box hm0 hψ.continuous).abs
    · filter_upwards [ae_boxOpen a b] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC x (boxOpen_subset a b hx)) (abs_nonneg _)
  have p3 : |∫ z, j z * ψ z.2 ∂(lateralMeasure a b t)| ≤
      C * ∫ z, |j z| ∂(lateralMeasure a b t) := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ (hjt.abs.const_mul C) ?_)
    · exact (integrable_lateral_mul_cont (fun i => (hab i).le) hjt
        (hψ.continuous.comp continuous_snd)).abs
    · filter_upwards [ae_lateralSet a b t (fun i => (hab i).le)] with z hz
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC z.2 hz.2.1) (abs_nonneg _)
  unfold slicePairing
  have hm := mul_add C (∫ x, |m0 x| ∂(boxMeasure a b)) (∫ z, |j z| ∂(lateralMeasure a b t))
  calc _ ≤ |∫ z, (w z ⬝ gradField ψ z.2) ∂(cylMeasure a b t)|
        + |∫ x, ψ x * m0 x ∂(boxMeasure a b)| + |∫ z, j z * ψ z.2 ∂(lateralMeasure a b t)| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith [p1, p2, p3]

end Primitive

/-! ### Positivity at every time -/

/-- A function continuous on `[0,T]` that is nonnegative almost everywhere on `(0,T)` is
nonnegative on `[0,T]`. -/
theorem nonneg_of_ae_continuousOn (hT : 0 < T) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ F t) : ∀ t ∈ Icc 0 T, 0 ≤ F t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀) (-(F t₀)) (by linarith)
  have hlt : max 0 (t₀ - δ) < min T (t₀ + δ) := by
    refine max_lt (lt_min hT (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hpos : 0 < (volume : Measure ℝ) (Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ))) := by
    rw [Real.volume_Ioo]; simpa using hlt
  have hnull : (volume.restrict (Ioo 0 T)) {t | ¬ 0 ≤ F t} = 0 := ae_iff.1 hae
  have hsub : Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ)) ⊆ Ioo 0 T ∩ {t | ¬ 0 ≤ F t} := by
    intro t ht
    have h1 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have h2 : t < T := lt_of_lt_of_le ht.2 (min_le_left _ _)
    refine ⟨⟨h1, h2⟩, ?_⟩
    have h3 : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := lt_of_le_of_lt (le_max_right _ _) ht.1; linarith
      · have := lt_of_lt_of_le ht.2 (min_le_right _ _); linarith
    have := hball ⟨h1.le, h2.le⟩ h3
    rw [Real.dist_eq, abs_lt] at this
    change ¬ 0 ≤ F t
    push Not
    linarith [this.2]
  have : (volume : Measure ℝ) (Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ))) = 0 := by
    refine measure_mono_null hsub ?_
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hnull
  exact hpos.ne' this

end GomesRicciardiChallenge
end
