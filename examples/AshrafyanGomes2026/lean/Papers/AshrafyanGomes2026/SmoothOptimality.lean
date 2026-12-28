/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.SmoothKey
import Papers.AshrafyanGomes2026.RelaxedIdentity
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.DualityDensity
import Papers.AshrafyanGomes2026.Normalization

/-!
# Proposition 5.8: a smooth sufficient condition for optimality

`prop:dense_smooth_optimality` (line 1942 of `main_lipschitz_final.tex`). The first assertion,
`∫_Ω Z · d(TD²h) = 0` for `h ∈ W^{1,1}_0(Ω)`, is `SmoothOpt.pairing_eq_zero` (`SmoothKey`), proved
as in the paper with the trace theorem and the Gauss–Green formula for bounded deformation.

The calibration, as in the paper: for `ψ_* ∈ ℬ` with `∫ Z · d(TD²ψ_*) = |TD²ψ_*|(Ω)` and any
`χ ∈ ℬ`, the function `h = χ - ψ_*` is in `W^{1,1}_0(Ω)` with `TD²h = μ_χ - μ_{ψ_*}` a measure, so
`|TD²ψ_*|(Ω) = ∫ Z · dμ_{ψ_*} = ∫ Z · dμ_χ ≤ |TD²χ|(Ω)`, because `|Z| ≤ 1` on `Ω̄` and the
measures have no mass outside `Ω`. On `𝒜 ⊆ ℬ` the relaxed energy is the dense energy
(`energyB_eq_energyA`), which gives the last assertion.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Set (ℝ × ℝ)}

/-- A `C²` field on a neighbourhood of `Ω̄` agrees on `Ω̄` with a `C²` field of the plane with
compact support. -/
theorem exists_cutoff_field (hb : Bornology.IsBounded Ω) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ₁ : ContDiffOn ℝ 2 Z₁ U)
    (hZ₂ : ContDiffOn ℝ 2 Z₂ U) :
    ∃ Y₁ Y₂ : ℝ × ℝ → ℝ, ContDiff ℝ 2 Y₁ ∧ ContDiff ℝ 2 Y₂ ∧ HasCompactSupport Y₁ ∧
      HasCompactSupport Y₂ ∧ (∀ p ∈ closure Ω, Y₁ p = Z₁ p) ∧ (∀ p ∈ closure Ω, Y₂ p = Z₂ p) := by
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := Relaxed.compact_cutoff hb.isCompact_closure hU hΩU
  exact ⟨fun p => χ p * Z₁ p, fun p => χ p * Z₂ p, contDiff_cutoff_mul hχ hU hχU hZ₁,
    contDiff_cutoff_mul hχ hU hχU hZ₂, hχc.mul_right, hχc.mul_right,
    fun p hp => by simp [hχ1 p hp], fun p hp => by simp [hχ1 p hp]⟩

/-- The pairing with a vector measure without mass outside `Ω` sees only the values in `Ω`. -/
theorem measurePairing_congr {ν : VectorMeasure (ℝ × ℝ) Plane} (hν : ν.variation Ωᶜ = 0)
    {A₁ A₂ B₁ B₂ : ℝ × ℝ → ℝ} (h₁ : ∀ p ∈ Ω, A₁ p = B₁ p) (h₂ : ∀ p ∈ Ω, A₂ p = B₂ p) :
    measurePairing ν A₁ A₂ = measurePairing ν B₁ B₂ := by
  have hae : ∀ᵐ p ∂ν.variation, p ∈ Ω := by
    rw [ae_iff]; exact hν
  unfold measurePairing
  rw [VectorMeasure.integral_congr_ae (f := A₁) (g := B₁) (by
      filter_upwards [hae] with p hp; exact h₁ p hp),
    VectorMeasure.integral_congr_ae (f := A₂) (g := B₂) (by
      filter_upwards [hae] with p hp; exact h₂ p hp)]

/-- The pairing with a difference of finite vector measures, for continuous fields with compact
support. -/
theorem measurePairing_sub_cs {μ μ' : VectorMeasure (ℝ × ℝ) Plane} [IsFiniteMeasure μ.variation]
    [IsFiniteMeasure μ'.variation] {Y₁ Y₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Y₁)
    (k₁ : HasCompactSupport Y₁) (c₂ : Continuous Y₂) (k₂ : HasCompactSupport Y₂) :
    measurePairing (μ - μ') Y₁ Y₂ = measurePairing μ Y₁ Y₂ - measurePairing μ' Y₁ Y₂ := by
  unfold measurePairing
  rw [VectorMeasure.integral_sub_vectorMeasure (c₁.integrable_of_hasCompactSupport k₁)
      (c₁.integrable_of_hasCompactSupport k₁),
    VectorMeasure.integral_sub_vectorMeasure (c₂.integrable_of_hasCompactSupport k₂)
      (c₂.integrable_of_hasCompactSupport k₂)]
  simp only [PiLp.sub_apply]
  ring

/-- The difference of the measures representing `TD²ψ` and `TD²ψ'` represents `TD²(ψ - ψ')`. -/
theorem representsTD2_sub {ψ ψ' : ℝ × ℝ → ℝ} {μ μ' : VectorMeasure (ℝ × ℝ) Plane}
    (hψ : IntegrableOn ψ Ω) (hψ' : IntegrableOn ψ' Ω) (h : RepresentsTD2 Ω ψ μ)
    (h' : RepresentsTD2 Ω ψ' μ') : RepresentsTD2 Ω (fun p => ψ p - ψ' p) (μ - μ') := by
  have hf : IsFiniteMeasure μ.variation := ⟨h.1⟩
  have hf' : IsFiniteMeasure μ'.variation := ⟨h'.1⟩
  refine ⟨?_, ?_, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  · refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨h.1, h'.1⟩)
    simpa using (VectorMeasure.variation_sub_le (μ := μ) (ν := μ')) Set.univ
  · refine le_antisymm ?_ bot_le
    have := (VectorMeasure.variation_sub_le (μ := μ) (ν := μ')) Ωᶜ
    simpa [h.2.1, h'.2.1] using this
  · rw [TD2Pairing_sub hψ hψ' h1 h2, h.2.2 Φ₁ Φ₂ h1 h2, h'.2.2 Φ₁ Φ₂ h1 h2,
      measurePairing_sub_cs h1.1.continuous h1.2.1 h2.1.continuous h2.2.1]

/-- **The calibration bound.** If `|Z| ≤ 1` on `Ω̄`, a finite vector measure without mass outside
`Ω` has `∫ Z · dν ≤ |ν|(ℝ²)`. -/
theorem measurePairing_le (hb : Bornology.IsBounded Ω) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ₁ : ContDiffOn ℝ 2 Z₁ U)
    (hZ₂ : ContDiffOn ℝ 2 Z₂ U) (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
    {ν : VectorMeasure (ℝ × ℝ) Plane} [IsFiniteMeasure ν.variation] (hν : ν.variation Ωᶜ = 0) :
    measurePairing ν Z₁ Z₂ ≤ (ν.variation Set.univ).toReal := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, k₁, k₂, e₁, e₂⟩ := exists_cutoff_field hb hU hΩU hZ₁ hZ₂
  have c₁ : Continuous Y₁ := hY₁.continuous
  have c₂ : Continuous Y₂ := hY₂.continuous
  -- the truncation of `Y` to the unit disc
  set s : ℝ × ℝ → ℝ := fun p => max 1 (√(Y₁ p ^ 2 + Y₂ p ^ 2)) with hs
  have hs1 : ∀ p, 1 ≤ s p := fun p => le_max_left _ _
  have hs0 : ∀ p, 0 < s p := fun p => lt_of_lt_of_le one_pos (hs1 p)
  have hsc : Continuous s := continuous_const.max (by fun_prop)
  have hsinv : Continuous fun p => (s p)⁻¹ := hsc.inv₀ fun p => (hs0 p).ne'
  set W₁ : ℝ × ℝ → ℝ := fun p => Y₁ p * (s p)⁻¹ with hW₁
  set W₂ : ℝ × ℝ → ℝ := fun p => Y₂ p * (s p)⁻¹ with hW₂
  have cW₁ : Continuous W₁ := c₁.mul hsinv
  have cW₂ : Continuous W₂ := c₂.mul hsinv
  have kW₁ : HasCompactSupport W₁ := k₁.mul_right
  have kW₂ : HasCompactSupport W₂ := k₂.mul_right
  have hWb : ∀ p, W₁ p ^ 2 + W₂ p ^ 2 ≤ 1 ^ 2 := by
    intro p
    have h1 : Y₁ p ^ 2 + Y₂ p ^ 2 ≤ s p ^ 2 := by
      have := le_max_right 1 (√(Y₁ p ^ 2 + Y₂ p ^ 2))
      calc Y₁ p ^ 2 + Y₂ p ^ 2 = √(Y₁ p ^ 2 + Y₂ p ^ 2) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ s p ^ 2 := by
            gcongr
    have h2 : W₁ p ^ 2 + W₂ p ^ 2 = (Y₁ p ^ 2 + Y₂ p ^ 2) / s p ^ 2 := by
      simp only [hW₁, hW₂]
      field_simp
    rw [h2, one_pow, div_le_one (by have := hs0 p; positivity)]
    exact h1
  have hWZ : ∀ p ∈ closure Ω, W₁ p = Z₁ p ∧ W₂ p = Z₂ p := by
    intro p hp
    have hn : √(Y₁ p ^ 2 + Y₂ p ^ 2) ≤ 1 := by
      rw [e₁ p hp, e₂ p hp]
      calc √(Z₁ p ^ 2 + Z₂ p ^ 2) ≤ √1 := Real.sqrt_le_sqrt (hZ p hp)
        _ = 1 := Real.sqrt_one
    have : s p = 1 := max_eq_left hn
    simp only [hW₁, hW₂, this, inv_one, mul_one]
    exact ⟨e₁ p hp, e₂ p hp⟩
  have h1 := measurePairing_congr (Ω := Ω) hν (A₁ := Z₁) (A₂ := Z₂) (B₁ := W₁) (B₂ := W₂)
    (fun p hp => (hWZ p (subset_closure hp)).1.symm)
        (fun p hp => (hWZ p (subset_closure hp)).2.symm)
  rw [h1]
  have h2 := Relaxed.abs_measurePairing_le ν cW₁ kW₁ cW₂ kW₂ hWb zero_le_one
  rw [one_mul] at h2
  exact (le_abs_self _).trans h2

/-- The pairing with `Z` is additive in the measure, for measures without mass outside `Ω`. -/
theorem measurePairing_sub_Z (hb : Bornology.IsBounded Ω) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ₁ : ContDiffOn ℝ 2 Z₁ U)
    (hZ₂ : ContDiffOn ℝ 2 Z₂ U) {μ μ' : VectorMeasure (ℝ × ℝ) Plane}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation] (h0 : μ.variation Ωᶜ = 0)
    (h0' : μ'.variation Ωᶜ = 0) (h0'' : (μ - μ').variation Ωᶜ = 0) :
    measurePairing (μ - μ') Z₁ Z₂ = measurePairing μ Z₁ Z₂ - measurePairing μ' Z₁ Z₂ := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, k₁, k₂, e₁, e₂⟩ := exists_cutoff_field hb hU hΩU hZ₁ hZ₂
  have f₁ : ∀ p ∈ Ω, Z₁ p = Y₁ p := fun p hp => (e₁ p (subset_closure hp)).symm
  have f₂ : ∀ p ∈ Ω, Z₂ p = Y₂ p := fun p hp => (e₂ p (subset_closure hp)).symm
  rw [measurePairing_congr h0'' f₁ f₂, measurePairing_congr h0 f₁ f₂,
    measurePairing_congr h0' f₁ f₂,
    measurePairing_sub_cs hY₁.continuous k₁ hY₂.continuous k₂]

open Classical in
theorem energyA_nonneg (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ) : 0 ≤ energyA Ω ψ := by
  unfold energyA
  split_ifs
  · exact mul_nonneg (by positivity) (integral_nonneg fun p => Real.sqrt_nonneg _)
  · exact le_rfl

end SmoothOpt

/-- **Proposition 5.8** (`prop:dense_smooth_optimality`, line 1942). Under A2–A3, let `Z` be `C²`
on an open neighbourhood `U` of `Ω̄`, with `|Z| ≤ 1` on `Ω̄`, `2∂_{xy}Z₁ + (∂_{xx} - ∂_{yy})Z₂ = 0`
in `Ω` and `2Z₁ν₁ν₂ + Z₂(ν₁² - ν₂²) = 0` at arclength-almost every point of `Γ`, for the outward
unit normal `ν`, equation `eq:classical_EL_boundary`. Then `∫_Ω Z · d(TD²h) = 0` for every
`h ∈ W^{1,1}_0(Ω)` with `TD²h ∈ 𝓜(Ω; ℝ²)`; a `ψ_* ∈ ℬ` with `∫_Ω Z · d(TD²ψ_*) = |TD²ψ_*|(Ω)`
minimizes `𝒥` on `ℬ`; and if moreover `ψ_* ∈ 𝒜`, it minimizes `J` on `𝒜`. Measures are the
vector measures representing `TD²` (`RepresentsTD2`). -/
theorem smooth_optimality {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
    (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)
    {ν : Plane → Plane} (hν : IsOutwardNormal Ω ν)
    (hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) +
        Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0) :
    (∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0) ∧
    ∀ ψ ∈ classB Ω ψb, ∀ μ, RepresentsTD2 Ω ψ μ →
      measurePairing μ Z₁ Z₂ = (TD2Variation Ω ψ).toReal →
        (∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ) ∧
        (ψ ∈ classA Ω ψb → ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) := by
  have hΩ : IsOpen Ω := hA.isOpen
  have part1 : ∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0 :=
    fun h hh μ hμ => SmoothOpt.pairing_eq_zero hΩ hA.bounded hA.lipschitz hU hΩU hZ₁ hZ₂ hint hν
      hbdry hh hμ
  refine ⟨part1, fun ψ hψ μψ hμψ hpair => ?_⟩
  have hmin : ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ := by
    intro χ hχ
    obtain ⟨μχ, hμχ⟩ := ((representsTD2_iff hΩ hχ.1).1.1) hχ.2.1
    have hh : MemW110 Ω (fun p => χ p - ψ p) := by
      have := hχ.2.2.sub hψ.2.2
      have e : (fun p => (χ p - ψb p) - (ψ p - ψb p)) = fun p => χ p - ψ p := by
        funext p; ring
      rwa [e] at this
    have hrep := SmoothOpt.representsTD2_sub hχ.1.1 hψ.1.1 hμχ hμψ
    have h0 := part1 _ hh _ hrep
    have hf : MeasureTheory.IsFiniteMeasure μχ.variation := ⟨hμχ.1⟩
    have hf' : MeasureTheory.IsFiniteMeasure μψ.variation := ⟨hμψ.1⟩
    rw [SmoothOpt.measurePairing_sub_Z hA.bounded hU hΩU hZ₁ hZ₂ hμχ.2.1 hμψ.2.1 hrep.2.1] at h0
    have hle := SmoothOpt.measurePairing_le hA.bounded hU hΩU hZ₁ hZ₂ hZ hμχ.2.1
    rw [(representsTD2_iff hΩ hχ.1).2.1 μχ hμχ] at hle
    have hreal : (TD2Variation Ω ψ).toReal ≤ (TD2Variation Ω χ).toReal := by
      rw [← hpair]
      linarith
    have hvar : TD2Variation Ω ψ ≤ TD2Variation Ω χ :=
      (ENNReal.toReal_le_toReal hψ.2.1.ne hχ.2.1.ne).1 hreal
    unfold energyB
    exact mul_le_mul' le_rfl hvar
  refine ⟨hmin, fun hψA χ hχA => ?_⟩
  have h1 := hmin χ (Relaxed.classA_subset_classB hΩ hχA)
  rw [energyB_eq_energyA hΩ hψA, energyB_eq_energyA hΩ hχA] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (SmoothOpt.energyA_nonneg Ω χ)).1 h1

end CrowdCollision
