/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierShiftBound

/-!
# The weighted `L^q` bound for half mollifications (`mollification-Lqm-bound-calculation`)

`main.tex` 2540-2557. Let `F(z, v)` be a function on `Q × (ℝ × ℝᵈ)` (in the paper
`h^c(z + v; z)`) with `|F(z, v)|^q ≤ Ψ₁(z + v) + Ψ₂(z)` for `K`-a.e. `v` and a.e. `z`. Then
`∫ m(z) |∫ K(v) F(z, v) dv|^q dz ≤ ∫ K(v) ∫ m(z) Ψ₁(z + v) dz dv + ∫ m Ψ₂`.
The proof is Jensen's inequality for the probability density `K` (in `ℝ≥0∞`, through Hölder's
inequality, so that no integrability is needed) and Tonelli's theorem (`lintegral_shift_swap`).
All quantities are in `ℝ≥0∞`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- Jensen's inequality for a probability density, in `ℝ≥0∞` and without integrability:
`(∫ |φ| k)^q ≤ ∫ |φ|^q k`, and `|∫ k φ|` is bounded by `∫ |φ| k`. -/
theorem ofReal_abs_integral_rpow_le {T q : ℝ} (hq : 1 < q) {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsHalfKernel T k) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : AEMeasurable φ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))) :
    ENNReal.ofReal (|∫ v, k v * φ v| ^ q) ≤
      ∫⁻ v, ENNReal.ofReal (k v) * ENNReal.ofReal (|φ v| ^ q) := by
  set ν : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (fun v => ENNReal.ofReal (k v)) with hν
  have hkm : Measurable (fun v => ENNReal.ofReal (k v)) :=
    ENNReal.measurable_ofReal.comp hk.continuous.measurable
  have hν1 : ν univ = 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk.integrable (Eventually.of_forall hk.nonneg),
      hk.integral_one, ENNReal.ofReal_one]
  have hνprob : IsProbabilityMeasure ν := ⟨hν1⟩
  have hφ' : AEMeasurable (fun v => ENNReal.ofReal |φ v|) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hφ)
  have hφν : AEMeasurable (fun v => ENNReal.ofReal |φ v|) ν :=
    hφ'.mono_ac (withDensity_absolutelyContinuous _ _)
  -- step 1: `|∫ k φ| ≤ ∫ |φ| dν`
  have h1 : ENNReal.ofReal |∫ v, k v * φ v| ≤ ∫⁻ v, ENNReal.ofReal |φ v| ∂ν := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hkm.aemeasurable hφ']
    have := enorm_integral_le_lintegral_enorm (μ := volume) (fun v => k v * φ v)
    rw [Real.enorm_eq_ofReal_abs] at this
    refine this.trans (le_of_eq (lintegral_congr fun v => ?_))
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hk.nonneg v),
      ENNReal.ofReal_mul (hk.nonneg v)]
    rfl
  -- step 2: Hölder
  have hconj : q.HolderConjugate (Real.conjExponent q) := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 ≤ q := by linarith
  have h2 : ∫⁻ v, ENNReal.ofReal |φ v| ∂ν ≤ (∫⁻ v, ENNReal.ofReal |φ v| ^ q ∂ν) ^ (1 / q) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hφν (g := fun _ => (1 : ℝ≥0∞))
      aemeasurable_const
    simpa [hν1] using this
  have h3 : ∫⁻ v, ENNReal.ofReal |φ v| ^ q ∂ν =
      ∫⁻ v, ENNReal.ofReal (k v) * ENNReal.ofReal (|φ v| ^ q) := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hkm.aemeasurable (hφ'.pow_const q)]
    refine lintegral_congr fun v => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  rw [← h3, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  calc ENNReal.ofReal |∫ v, k v * φ v| ^ q ≤ (∫⁻ v, ENNReal.ofReal |φ v| ∂ν) ^ q :=
        ENNReal.rpow_le_rpow h1 hq0
    _ ≤ ((∫⁻ v, ENNReal.ofReal |φ v| ^ q ∂ν) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h2 hq0
    _ = ∫⁻ v, ENNReal.ofReal |φ v| ^ q ∂ν := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]

/-- **The weighted `L^q` bound** (`main.tex` 2545-2557). -/
theorem lintegral_mul_rpow_halfMollify_le {T q : ℝ} (hq : 1 < q)
    {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk : IsHalfKernel T k)
    {m : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞} (hm : AEMeasurable m (cylinderMeasure d T))
    (hmt : ∀ z, m z ≠ ∞)
    {F : (ℝ × UnitAddTorus (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : AEStronglyMeasurable F ((cylinderMeasure d T).prod volume))
    {Ψ₁ : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞} (hΨ₁ : AEMeasurable (Ψ₁ ∘ liftMap d) volume)
    {Ψ₂ : ℝ × UnitAddTorus (Fin d) → ℝ≥0∞} (hΨ₂ : AEMeasurable Ψ₂ (cylinderMeasure d T))
    (hdom : ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ v ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      k v ≠ 0 → ENNReal.ofReal (|F (z, v)| ^ q) ≤ Ψ₁ (shiftPt d z v) + Ψ₂ z) :
    ∫⁻ z, m z * ENNReal.ofReal (|∫ v, k v * F (z, v)| ^ q) ∂cylinderMeasure d T ≤
      (∫⁻ v : ℝ × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (k v) * ∫⁻ z, m z * Ψ₁ (shiftPt d z v) ∂cylinderMeasure d T) +
        ∫⁻ z, m z * Ψ₂ z ∂cylinderMeasure d T := by
  have hkm : Measurable (fun v => ENNReal.ofReal (k v)) :=
    ENNReal.measurable_ofReal.comp hk.continuous.measurable
  have hk1 : ∫⁻ v, ENNReal.ofReal (k v) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hk.integrable (Eventually.of_forall hk.nonneg),
      hk.integral_one, ENNReal.ofReal_one]
  have hsec : ∀ᵐ z ∂cylinderMeasure d T,
      AEMeasurable (fun v => F (z, v)) (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    hF.prodMk_left.mono fun z hz => hz.aemeasurable
  have key : ∀ᵐ z ∂cylinderMeasure d T,
      ENNReal.ofReal (|∫ v, k v * F (z, v)| ^ q) ≤
        (∫⁻ v, ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v)) + Ψ₂ z := by
    filter_upwards [hdom, hsec] with z hz hFz
    refine (ofReal_abs_integral_rpow_le hq hk (fun v => F (z, v)) hFz).trans ?_
    have hΨz : AEMeasurable (fun v => ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v))
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
      hkm.aemeasurable.mul (hΨ₁.comp_quasiMeasurePreserving
        (measurePreserving_add_left (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
          (cylinderSection d z)).quasiMeasurePreserving)
    calc ∫⁻ v, ENNReal.ofReal (k v) * ENNReal.ofReal (|F (z, v)| ^ q)
        ≤ ∫⁻ v, (ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v) + ENNReal.ofReal (k v) * Ψ₂ z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hz] with v hv
          by_cases hkv : k v = 0
          · simp [hkv]
          · rw [← mul_add]
            exact mul_le_mul' le_rfl (hv hkv)
      _ = (∫⁻ v, ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v)) +
            ∫⁻ v, ENNReal.ofReal (k v) * Ψ₂ z := lintegral_add_left' hΨz _
      _ = _ := by rw [lintegral_mul_const _ hkm, hk1, one_mul]
  calc ∫⁻ z, m z * ENNReal.ofReal (|∫ v, k v * F (z, v)| ^ q) ∂cylinderMeasure d T
      ≤ ∫⁻ z, m z * ((∫⁻ v, ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v)) + Ψ₂ z)
          ∂cylinderMeasure d T := by
        refine lintegral_mono_ae ?_
        filter_upwards [key] with z hz
        exact mul_le_mul' le_rfl hz
    _ = ∫⁻ z, (m z * ∫⁻ v, ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v)) + m z * Ψ₂ z
          ∂cylinderMeasure d T := by simp_rw [mul_add]
    _ = (∫⁻ z, m z * (∫⁻ v : ℝ × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (k v) * Ψ₁ (shiftPt d z v)) ∂cylinderMeasure d T) +
          ∫⁻ z, m z * Ψ₂ z ∂cylinderMeasure d T := lintegral_add_right' _ (hm.mul hΨ₂)
    _ = _ := by
        rw [lintegral_shift_swap T hm hmt (f := Ψ₁) hΨ₁ (k := fun v => ENNReal.ofReal (k v)) hkm
          (fun v => ENNReal.ofReal_ne_top)]

end

end AnalysisBase.BoundedVariation
