/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# The Green formula on `(s,T) × 𝕋ᵈ` for tests vanishing at `t = s`

If `u` has the anisotropic BV structure on `(0,T) × 𝕋ᵈ` with time measure `τ` and the averaged
`L¹` terminal trace `b`, then for `s ∈ (0,T)` and a periodic `C¹` test `Ψ` with `Ψ(s,·) = 0`,

`∫_{t>s} u ∂ₜΨ + ∫_{t>s} Ψ dτ = ∫ b Ψ(T,·)`.

The proof applies `time_green` to `χ_ε(t) Ψ`, with the ramp `χ_ε(t) = ramp s ε t`, and lets
`ε → 0`. No trace of `u` at `s` is used: since `Ψ(t,x) = O(t - s)` the layer term
`∫ u χ_ε' Ψ` is bounded by `K L ∫_{s < t < s + ε} |u|`, which tends to `0`.

* `AnalysisBase.BoundedVariation.green_after_time`: the formula above.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Lipschitz

variable {d : ℕ}

/-- The time derivative of a periodic test is bounded on the closed cylinder. -/
theorem timeDeriv_bound (φ : C1PeriodicTest d) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x, |φ.timeDeriv (t, x)| ≤ L := by
  obtain ⟨Kc, hKc, hmem⟩ := exists_compact_section d
  have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ φ p (1, 0)) :=
    (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKc
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  have := hM (t, torusSection d x) ⟨ht, hmem x⟩
  exact (by simpa [Real.norm_eq_abs] using this :
    |fderiv ℝ φ (t, torusSection d x) (1, 0)| ≤ M).trans (le_max_left _ _)

/-- A periodic test is Lipschitz in time on `[0,T]`, uniformly in the space variable. -/
theorem test_lipschitz_time (φ : C1PeriodicTest d) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x,
      |φ.toCylinder (t', x) - φ.toCylinder (t, x)| ≤ L * |t' - t| := by
  obtain ⟨L, hL0, hL⟩ := timeDeriv_bound φ T
  refine ⟨L, hL0, fun t ht t' ht' x => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => φ.toCylinder (r, x)) (f' := fun r => φ.timeDeriv (r, x)) (s := Icc 0 T)
    (C := L) (fun r _ => (φ.hasDerivAt_time x r).hasDerivWithinAt)
    (fun r hr => by rw [Real.norm_eq_abs]; exact hL r hr x) (convex_Icc 0 T) ht ht'
  simpa [Real.norm_eq_abs] using this

end Lipschitz

section Green

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem measurableSet_after (s : ℝ) :
    MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} :=
  measurableSet_lt measurable_const measurable_fst

theorem ramp_eq_one_of_lt {s ε t : ℝ} (hε : 0 < ε) (h : s + ε ≤ t) : ramp s ε t = 1 := by
  unfold ramp
  exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith))

theorem ramp_eq_zero_of_le {s ε t : ℝ} (hε : 0 < ε) (h : t ≤ s) : ramp s ε t = 0 := by
  unfold ramp
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem tendsto_ramp_indicator (s t : ℝ) :
    Tendsto (fun ε => ramp s ε t) (𝓝[>] 0) (𝓝 (if s < t then 1 else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with ε hε
    exact (ramp_eq_one_of_lt hε.1 (by linarith [hε.2])).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ramp_eq_zero_of_le (show (0 : ℝ) < ε from hε) (not_lt.mp h)).symm

theorem deriv_ramp (s ε t : ℝ) : deriv (ramp s ε) t = ε⁻¹ * stepDeriv ((t - s) / ε) :=
  (hasDerivAt_ramp s ε t).deriv

/-- **The Green formula on `(s,T) × 𝕋ᵈ`** for a periodic `C¹` test vanishing at `t = s`. -/
theorem green_after_time (hBV : HasAnisotropicBV T u g τ) {a b : UnitAddTorus (Fin d) → ℝ}
    (htr : HasTimeTraces T u a b) {s : ℝ} (hs : s ∈ Ioo 0 T) (Ψ : C1PeriodicTest d)
    (hΨ : ∀ x : EuclideanSpace ℝ (Fin d), Ψ (s, x) = 0) :
    Integrable (fun z => u z * Ψ.timeDeriv z) (cylinderMeasure d T) ∧
    ((∫ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, u z * Ψ.timeDeriv z
        ∂cylinderMeasure d T) +
      (∫ᵛ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, Ψ.toCylinder z ∂•τ) =
      ∫ x, b x * Ψ.toCylinder (T, x) ∂torusMeasure d) := by
  obtain ⟨hT, hu, -, hτ, htime, -⟩ := hBV
  have hΨt := integrable_mul_test hu (Ψ.timeDeriv_memLp_top T)
  refine ⟨hΨt, ?_⟩
  set S : Set (ℝ × UnitAddTorus (Fin d)) := {z | s < z.1} with hSdef
  have hS : MeasurableSet S := measurableSet_after s
  obtain ⟨M, hM0, hM⟩ := test_bound Ψ T
  obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (Ψ.timeDeriv_memLp_top T)
  obtain ⟨K, hK⟩ := exists_bound_stepDeriv
  have hK0 : 0 ≤ K := (stepDeriv_nonneg 0).trans (hK 0)
  obtain ⟨L, hL0, hL⟩ := test_lipschitz_time Ψ T
  have hcyl : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hvar : ∀ᵐ z ∂τ.variation, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    mem_ae_iff.mpr hτ
  have hramp_meas : ∀ ε, Measurable (fun z : ℝ × UnitAddTorus (Fin d) => ramp s ε z.1) :=
    fun ε => (contDiff_ramp s ε).continuous.measurable.comp measurable_fst
  have hramp_abs : ∀ ε t, |ramp s ε t| ≤ 1 := fun ε t => by
    unfold ramp
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hΨs : ∀ x : UnitAddTorus (Fin d), Ψ.toCylinder (s, x) = 0 := fun x => hΨ _
  -- the three integrals
  have hA : ∀ ε, Integrable (fun z => u z * (ramp s ε z.1 * Ψ.timeDeriv z))
      (cylinderMeasure d T) := fun ε => by
    refine hu.mul_bdd (c := C') ((hramp_meas ε).aestronglyMeasurable.mul
      (Ψ.timeDeriv_memLp_top T).aestronglyMeasurable) ?_
    filter_upwards [hC'] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs] at hz
    calc |ramp s ε z.1| * |Ψ.timeDeriv z| ≤ 1 * C' :=
          mul_le_mul (hramp_abs ε z.1) hz (abs_nonneg _) zero_le_one
      _ = C' := one_mul C'
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᵐ z ∂cylinderMeasure d T,
      ‖deriv (ramp s ε) z.1 * Ψ.toCylinder z‖ ≤ K * L := by
    intro ε hε
    filter_upwards [hcyl] with z hz
    rw [deriv_ramp, Real.norm_eq_abs, abs_mul]
    by_cases hr : z.1 < s
    · rw [stepDeriv_eq_zero (r := (z.1 - s) / ε) (fun h => by
        have := h.1
        have : (z.1 - s) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
        linarith), mul_zero, abs_zero, zero_mul]
      exact mul_nonneg hK0 hL0
    · rw [not_lt] at hr
      by_cases hr2 : z.1 - s ≤ ε
      · have h1 := hL s ⟨hs.1.le, hs.2.le⟩ z.1 ⟨hz.1.le, hz.2.le⟩ z.2
        rw [hΨs, sub_zero, abs_of_nonneg (sub_nonneg.mpr hr)] at h1
        have h2 := abs_weight_le hε hK s z.1
        calc |ε⁻¹ * stepDeriv ((z.1 - s) / ε)| * |Ψ.toCylinder z|
            ≤ (ε⁻¹ * K) * (L * (z.1 - s)) :=
              mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hε.le) hK0)
          _ ≤ (ε⁻¹ * K) * (L * ε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hL0)
                (mul_nonneg (inv_nonneg.mpr hε.le) hK0)
          _ = K * L := by field_simp
      · rw [not_le] at hr2
        rw [stepDeriv_eq_zero (r := (z.1 - s) / ε) (fun h => by
          have := h.2
          have : 1 < (z.1 - s) / ε := (one_lt_div hε).mpr hr2
          linarith), mul_zero, abs_zero, zero_mul]
        exact mul_nonneg hK0 hL0
  have hw0 : ∀ r ε : ℝ, 0 < ε → (r < s ∨ s + ε < r) → deriv (ramp s ε) r = 0 := by
    intro r ε hε h
    rw [deriv_ramp]
    rw [stepDeriv_eq_zero (r := (r - s) / ε) (fun hh => by
      rcases h with h | h
      · have : (r - s) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
        linarith [hh.1]
      · have : 1 < (r - s) / ε := (one_lt_div hε).mpr (by linarith)
        linarith [hh.2]), mul_zero]
  have hBint : ∀ ε : ℝ, 0 < ε → Integrable (fun z => u z * (deriv (ramp s ε) z.1 *
      Ψ.toCylinder z)) (cylinderMeasure d T) := fun ε hε => by
    refine hu.mul_bdd (c := K * L) ?_ (by filter_upwards [hbound ε hε] with z hz using hz)
    exact (((contDiff_ramp s ε).continuous_deriv le_rfl).measurable.comp
      measurable_fst).aestronglyMeasurable.mul (measurable_toCylinder Ψ).aestronglyMeasurable
  -- the identity for each small ε
  have hid : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((∫ z, u z * (deriv (ramp s ε) z.1 * Ψ.toCylinder z) ∂cylinderMeasure d T) +
        (∫ z, u z * (ramp s ε z.1 * Ψ.timeDeriv z) ∂cylinderMeasure d T)) +
        (∫ᵛ z, ramp s ε z.1 * Ψ.toCylinder z ∂•τ) =
      ∫ x, b x * Ψ.toCylinder (T, x) ∂torusMeasure d := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))] with ε hε
    have hε0 : 0 < ε := hε.1
    have h1 : ε < s := hε.2.trans_le (min_le_left _ _)
    have h2 : ε < T - s := hε.2.trans_le (min_le_right _ _)
    have h := (time_green hT hu hτ htime htr (cutTest Ψ (ramp s ε) (contDiff_ramp s ε))).2.2.2.2
    simp only [cutTest_toCylinder, cutTest_timeDeriv] at h
    simp only [ramp_eq_one_of_lt hε0 (show s + ε ≤ T by linarith),
      ramp_eq_zero_of_le hε0 (show (0 : ℝ) ≤ s from hs.1.le), zero_mul, mul_zero, integral_zero,
      sub_zero, one_mul] at h
    rw [← integral_add (hBint ε hε0) (hA ε)]
    have e : (fun z : ℝ × UnitAddTorus (Fin d) =>
        u z * (deriv (ramp s ε) z.1 * Ψ.toCylinder z) + u z * (ramp s ε z.1 * Ψ.timeDeriv z)) =
        fun z => u z * (deriv (ramp s ε) z.1 * Ψ.toCylinder z +
          ramp s ε z.1 * Ψ.timeDeriv z) := by
      funext z; ring
    rw [e]
    exact h
  -- limit of the interior term
  have hL2 : Tendsto (fun ε => ∫ z, u z * (ramp s ε z.1 * Ψ.timeDeriv z) ∂cylinderMeasure d T)
      (𝓝[>] 0) (𝓝 (∫ z, S.indicator (fun z => u z * Ψ.timeDeriv z) z ∂cylinderMeasure d T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |u z| * C') ?_ ?_
      (hu.abs.mul_const C') ?_
    · exact Eventually.of_forall fun ε => (hA ε).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ?_
      filter_upwards [hC'] with z hz
      rw [Real.norm_eq_abs] at hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |u z| * (|ramp s ε z.1| * |Ψ.timeDeriv z|) ≤ |u z| * (1 * C') :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hramp_abs ε z.1) hz (abs_nonneg _) zero_le_one)
              (abs_nonneg _)
        _ = |u z| * C' := by rw [one_mul]
    · refine Eventually.of_forall fun z => ?_
      have := (tendsto_ramp_indicator s z.1).mul_const (Ψ.timeDeriv z) |>.const_mul (u z)
      refine this.congr' ?_ |>.trans (by
        by_cases h : s < z.1 <;> simp [Set.indicator, hSdef, h])
      exact Eventually.of_forall fun _ => rfl
  -- limit of the layer term
  have hL3 : Tendsto (fun ε => ∫ z, u z * (deriv (ramp s ε) z.1 * Ψ.toCylinder z)
      ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 0) := by
    suffices key : Tendsto (fun ε => ∫ z, u z * (deriv (ramp s ε) z.1 * Ψ.toCylinder z)
      ∂cylinderMeasure d T) (𝓝[>] 0)
      (𝓝 (∫ _z : ℝ × UnitAddTorus (Fin d), (0 : ℝ) ∂cylinderMeasure d T)) by simpa using key
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |u z| * (K * L)) ?_ ?_
      (hu.abs.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hBint ε hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hbound ε hε] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by rwa [Real.norm_eq_abs] at hz) (abs_nonneg _)
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z.1 = s
      · refine tendsto_const_nhds.congr (fun ε => ?_)
        have : Ψ.toCylinder z = 0 := by
          have hz' : z = (s, z.2) := Prod.ext hz rfl
          rw [hz']; exact hΨs z.2
        rw [this]; simp
      · refine tendsto_const_nhds.congr' ?_
        rcases lt_or_gt_of_ne hz with h | h
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [hw0 z.1 ε hε (Or.inl h)]; simp
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with ε hε
          rw [hw0 z.1 ε hε.1 (Or.inr (by linarith [hε.2]))]; simp
  -- limit of the measure term
  have hL1 : Tendsto (fun ε => ∫ᵛ z, ramp s ε z.1 * Ψ.toCylinder z ∂•τ) (𝓝[>] 0)
      (𝓝 (∫ᵛ z, S.indicator Ψ.toCylinder z ∂•τ)) := by
    refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => M) ?_ ?_ (integrable_const M) ?_
    · exact Eventually.of_forall fun ε => ((hramp_meas ε).mul
        (measurable_toCylinder Ψ)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ?_
      filter_upwards [hvar] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |ramp s ε z.1| * |Ψ.toCylinder z| ≤ 1 * M :=
            mul_le_mul (hramp_abs ε z.1) (hM z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2)
              (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · refine Eventually.of_forall fun z => ?_
      have := (tendsto_ramp_indicator s z.1).mul_const (Ψ.toCylinder z)
      refine this.congr' ?_ |>.trans (by
        by_cases h : s < z.1 <;> simp [Set.indicator, hSdef, h])
      exact Eventually.of_forall fun _ => rfl
  have hsum := (hL3.add hL2).add hL1
  have hconst := tendsto_nhds_unique (hsum.congr' hid) tendsto_const_nhds
  rw [VectorMeasure.integral_indicator hS, integral_indicator hS] at hconst
  rw [zero_add] at hconst
  exact hconst

end Green

end

end AnalysisBase.BoundedVariation
