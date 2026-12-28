/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.CrossShift
import Papers.GomesUcer2026.LimitTools
import AnalysisBase.Lp.WeightedPower

/-!
# Shifted integrals as weighted integrals (`main.tex` 2110-2125)

The bound `∫_0^{T-s} ∫ m |Du^{[s,y]}|^α ≤ C` involves the shifted gradient on the cylinder of height
`T - s`. To use weak lower semicontinuity of the energy `∫ w |g|^α` for the unshifted gradients
`Du_ε ⇀ Du` in `L^α(Q)`, the shift is moved onto the weight: for `W` on `(0,T-s) × 𝕋^d`,
`∫_{Q_{T-s}} W(z) F(z + (s,y)) dz = ∫_Q w(z) F(z) dz` with `w = 1_{t>s} W(· - (s,y))`.
The second part is the first limit `ε' → 0` against a fixed `L^{β′}` weight.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGluing

namespace Papers.GomesUcer2026

noncomputable section

section Unshift

variable {d : ℕ} {T s : ℝ}

/-- The weight `1_{t > s} W(t - s, x - y)`. -/
def unshiftWeight (s : ℝ) (y : UnitAddTorus (Fin d)) (W : Q d → ℝ) (z : Q d) : ℝ :=
  if s < z.1 then W (z.1 - s, z.2 - y) else 0

/-- The translation `z ↦ (t + s, x + y)` as a measurable equivalence. -/
def shiftEquiv (s : ℝ) (y : UnitAddTorus (Fin d)) : Q d ≃ᵐ Q d :=
  (MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.addRight y)

theorem shiftEquiv_apply (s : ℝ) (y : UnitAddTorus (Fin d)) (z : Q d) :
    shiftEquiv s y z = (z.1 + s, z.2 + y) := rfl

theorem shiftEquiv_symm_apply (s : ℝ) (y : UnitAddTorus (Fin d)) (z : Q d) :
    (shiftEquiv s y).symm z = (z.1 - s, z.2 - y) := by
  rw [MeasurableEquiv.symm_apply_eq]
  simp [shiftEquiv_apply]

/-- **Moving the shift onto the weight.** -/
theorem integral_unshift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) (W F : Q d → ℝ) :
    (∫ z, W z * F (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) =
      ∫ z, unshiftWeight s y W z * F z ∂cylinderMeasure d T := by
  have hmp := measurePreserving_shift (T := T) hs y
  have h1 := hmp.integral_comp (shiftEquiv s y).measurableEmbedding
    (fun z : Q d => W (z.1 - s, z.2 - y) * F z)
  have hA : MeasurableSet {z : Q d | s < z.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : (∫ z, unshiftWeight s y W z * F z ∂cylinderMeasure d T) =
      ∫ z in {z : Q d | s < z.1}, W (z.1 - s, z.2 - y) * F z ∂cylinderMeasure d T := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : s < z.1 <;> simp [unshiftWeight, hz]
  rw [h2, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [shiftEquiv_apply]

/-- The unshifted weight of a bounded measurable weight is bounded measurable. -/
theorem memLp_top_unshift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) {W : Q d → ℝ}
    (hW : AEStronglyMeasurable W (cylinderMeasure d T)) {C : ℝ}
    (hb : ∀ᵐ z ∂cylinderMeasure d T, ‖W z‖ ≤ C) (hC : 0 ≤ C) :
    MemLp (unshiftWeight s y W) ⊤ (cylinderMeasure d T) := by
  have hmp0 := (measurePreserving_shift (T := T) hs y).symm (shiftEquiv s y)
  have hfun : ⇑(shiftEquiv s y).symm = fun z : Q d => (z.1 - s, z.2 - y) :=
    funext (shiftEquiv_symm_apply s y)
  rw [hfun] at hmp0
  have hmp := hmp0
  have hA : MeasurableSet {z : Q d | s < z.1} := measurableSet_lt measurable_const measurable_fst
  have hW' : AEStronglyMeasurable (fun z => W (z.1 - s, z.2 - y))
      ((cylinderMeasure d T).restrict {z | s < z.1}) :=
    (hW.mono_measure (cylinderMeasure_sub_le hs)).comp_measurePreserving hmp
  have hind : unshiftWeight s y W =
      {z : Q d | s < z.1}.indicator (fun z => W (z.1 - s, z.2 - y)) := by
    funext z
    by_cases hz : s < z.1 <;> simp [unshiftWeight, hz]
  have hmeas : AEStronglyMeasurable (unshiftWeight s y W) (cylinderMeasure d T) := by
    rw [hind]; exact (aestronglyMeasurable_indicator_iff hA).2 hW'
  refine memLp_top_of_bound hmeas C ?_
  have hb' : ∀ᵐ z ∂(cylinderMeasure d T).restrict {z | s < z.1}, ‖W (z.1 - s, z.2 - y)‖ ≤ C :=
    hmp.quasiMeasurePreserving.ae ((ae_mono (cylinderMeasure_sub_le hs)) hb)
  rw [ae_restrict_iff' hA] at hb'
  filter_upwards [hb'] with z hz
  by_cases h : s < z.1
  · simp only [unshiftWeight, h, ite_true]; exact hz h
  · simp [unshiftWeight, h, hC]

end Unshift

section FirstLimit

variable {d : ℕ} {T s : ℝ} {b : ℝ≥0∞} [Fact (1 ≤ b)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
  [b.HolderConjugate q]

/-- **The first limit** (`ε' → 0`, `main.tex` 2110-2113): against a fixed weight in `L^q` of the
shorter cylinder, a weakly convergent sequence keeps an upper bound that holds eventually. -/
theorem integral_le_of_weak_limit (hs : 0 ≤ s) {mm : ℕ → CylinderLp d T b} {m : CylinderLp d T b}
    (hweak : ∀ ℓ : StrongDual ℝ (CylinderLp d T b),
      Tendsto (fun n => ℓ (mm n)) atTop (𝓝 (ℓ m)))
    {W : Q d → ℝ} (hW : MemLp W q (cylinderMeasure d (T - s))) {C : ℝ}
    (h : ∀ᶠ n in atTop, (∫ z, mm n z * W z ∂cylinderMeasure d (T - s)) ≤ C) :
    (∫ z, m z * W z ∂cylinderMeasure d (T - s)) ≤ C := by
  have hA : MeasurableSet {z : Q d | z.1 < T - s} := measurableSet_lt_sub T s
  have hI : MemLp ({z : Q d | z.1 < T - s}.indicator W) q (cylinderMeasure d T) := by
    rw [memLp_indicator_iff_restrict hA.nullMeasurableSet, cylinderMeasure_sub_eq hs]
    exact hW
  have hlim := tendsto_pairing_of_weak hweak hI
  have key : ∀ f : Q d → ℝ, (∫ z, f z * {z : Q d | z.1 < T - s}.indicator W z
      ∂cylinderMeasure d T) = ∫ z, f z * W z ∂cylinderMeasure d (T - s) := by
    intro f
    rw [← cylinderMeasure_sub_eq hs, ← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ {z : Q d | z.1 < T - s} <;> simp [hz]
  simp only [key] at hlim
  exact le_of_tendsto hlim h

end FirstLimit

section SecondLimit

variable {d : ℕ} {T s : ℝ}

/-- **The second limit** (`ε → 0` with the truncated density, `main.tex` 2114-2120): weak lower
semicontinuity of `g ↦ ∫ w |g|^α` for the unshifted weight, with the shift moved onto the weight. -/
theorem truncated_energy_le {α : ℝ} (hα : 1 < α) [Fact (1 ≤ ENNReal.ofReal α)] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d))
    (g : ℕ → Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T))
    (v : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T)),
      Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {m : Q d → ℝ} (hmm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (N : ℕ) {C : ℝ}
    (hbound : ∀ n, (∫ z, min (m z) N * ‖g n (z.1 + s, z.2 + y)‖ ^ α
      ∂cylinderMeasure d (T - s)) ≤ C) :
    (∫ z, min (m z) N * ‖v (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C ∧
      Integrable (fun z => min (m z) N * ‖v (z.1 + s, z.2 + y)‖ ^ α)
        (cylinderMeasure d (T - s)) := by
  set W : Q d → ℝ := fun z => min (m z) N with hW
  have hWmeas : AEStronglyMeasurable W (cylinderMeasure d T) :=
    (hmm.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have hWb : ∀ᵐ z ∂cylinderMeasure d T, ‖W z‖ ≤ N := by
    filter_upwards [hm0] with z hz
    show ‖min (m z) (N : ℝ)‖ ≤ N
    rw [Real.norm_of_nonneg (le_min hz (Nat.cast_nonneg N))]
    exact min_le_right _ _
  have hw := memLp_top_unshift (T := T) hs y hWmeas hWb (Nat.cast_nonneg N)
  have hwn : 0 ≤ᵐ[cylinderMeasure d T] unshiftWeight s y W := by
    have hm0' : ∀ᵐ z ∂(cylinderMeasure d T).restrict {z | s < z.1}, 0 ≤ W (z.1 - s, z.2 - y) := by
      have hmp0 := (measurePreserving_shift (T := T) hs y).symm (shiftEquiv s y)
      have hfun : ⇑(shiftEquiv s y).symm = fun z : Q d => (z.1 - s, z.2 - y) :=
        funext (shiftEquiv_symm_apply s y)
      rw [hfun] at hmp0
      have := hmp0.quasiMeasurePreserving.ae
        ((ae_mono (cylinderMeasure_sub_le hs)) (show ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ W z from
          by filter_upwards [hm0] with z hz; exact le_min hz (Nat.cast_nonneg N)))
      exact this
    have hA : MeasurableSet {z : Q d | s < z.1} := measurableSet_lt measurable_const measurable_fst
    rw [ae_restrict_iff' hA] at hm0'
    filter_upwards [hm0'] with z hz
    by_cases h : s < z.1
    · simp only [unshiftWeight, h, ite_true]; exact hz h
    · simp [unshiftWeight, h]
  obtain ⟨hvint, hgint, hlsc⟩ := AnalysisBase.Lp.weighted_power_lowerSemicontinuous hα
    (ENNReal.ofReal α) rfl g v hweak (unshiftWeight s y W) hw hwn
  have e : ∀ h : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T),
      (∫ z, unshiftWeight s y W z * ‖h z‖ ^ α ∂cylinderMeasure d T) =
        ∫ z, W z * ‖h (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s) := fun h =>
    (integral_unshift hs y W (fun z => ‖h z‖ ^ α)).symm
  have hle : (∫⁻ z, ENNReal.ofReal (unshiftWeight s y W z * ‖v z‖ ^ α)
      ∂cylinderMeasure d T) ≤ ENNReal.ofReal C := by
    refine hlsc.trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (le_of_eq (liminf_const _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgint n)]
    · exact ENNReal.ofReal_le_ofReal (by rw [e]; exact hbound n)
    · filter_upwards [hwn] with z hz
      exact mul_nonneg hz (by positivity)
  have hnn : 0 ≤ᵐ[cylinderMeasure d T] fun z => unshiftWeight s y W z * ‖v z‖ ^ α := by
    filter_upwards [hwn] with z hz
    exact mul_nonneg hz (by positivity)
  have hint : (∫ z, unshiftWeight s y W z * ‖v z‖ ^ α ∂cylinderMeasure d T) ≤ C := by
    have hC0 : 0 ≤ C := by
      refine le_trans (integral_nonneg_of_ae ?_) (hbound 0)
      have := (ae_mono (cylinderMeasure_sub_le hs)) hm0
      filter_upwards [this] with z hz
      exact mul_nonneg (le_min hz (Nat.cast_nonneg N)) (by positivity)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hvint.1]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hC0] at this
  refine ⟨by rw [← e]; exact hint, ?_⟩
  have hA : MeasurableSet {z : Q d | s < z.1} := measurableSet_lt measurable_const measurable_fst
  have h1 : Integrable (fun z : Q d => W (z.1 - s, z.2 - y) * ‖v z‖ ^ α)
      ((cylinderMeasure d T).restrict {z | s < z.1}) := by
    have := hvint
    have hind : unshiftWeight s y W * (fun z => ‖v z‖ ^ α) =
        {z : Q d | s < z.1}.indicator (fun z => W (z.1 - s, z.2 - y) * ‖v z‖ ^ α) := by
      funext z
      by_cases hz : s < z.1 <;> simp [unshiftWeight, hz]
    refine (integrable_indicator_iff hA).1 ?_
    rw [← hind]
    exact this
  have h2 := ((measurePreserving_shift (T := T) hs y).integrable_comp_emb
    (shiftEquiv s y).measurableEmbedding (g := fun z : Q d => W (z.1 - s, z.2 - y) * ‖v z‖ ^ α)).2 h1
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, add_sub_cancel_right]
  rfl

end SecondLimit

end

end Papers.GomesUcer2026
