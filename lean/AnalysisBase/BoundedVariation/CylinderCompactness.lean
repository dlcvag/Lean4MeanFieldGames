/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.CylinderMeasureLimit
import AnalysisBase.BoundedVariation.CylinderL1Compactness
import AnalysisBase.BoundedVariation.CylinderSobolevBridge
import AnalysisBase.Lp.VectorWeakCompactness
import AnalysisBase.Lp.CoordinateWeightedPairing

/-!
# Compactness of anisotropic BV on the periodic cylinder

A sequence satisfying `HasAnisotropicBV` with bounded `L¹` norm and bounded total variation of the
time measure, whose spatial gradients are bounded in `Lᵖ`, `1 < p < ∞`, has a subsequence with

* `u` converging in `L¹`,
* the spatial gradients converging weakly in `Lᵖ(Q; ℝᵈ)`,
* the time measures converging against every periodic `C¹` test vanishing at the time faces,

and the limit again satisfies `HasAnisotropicBV`. Bounded BV alone does not control the spatial
gradient by an `Lᵖ` norm: the separate `Lᵖ` bound, `p > 1`, is what keeps the limit gradient an
`Lᵖ` function.

* `AnalysisBase.BoundedVariation.anisotropic_compactness`: the compactness theorem.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- Convergence in `L¹` passes to integrals against a bounded weight. -/
theorem tendsto_integral_mul_of_L1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {un : ℕ → X → ℝ} {v ψ : X → ℝ} (hun : ∀ n, Integrable (un n) μ) (hv : Integrable v μ)
    (hψ : AEStronglyMeasurable ψ μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M)
    (hL1 : Tendsto (fun n => ∫ x, |un n x - v x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, un n x * ψ x ∂μ) atTop (𝓝 (∫ x, v x * ψ x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖(∫ x, un n x * ψ x ∂μ) - ∫ x, v x * ψ x ∂μ‖ ≤
      M * ∫ x, |un n x - v x| ∂μ := fun n => by
    rw [← integral_sub ((hun n).mul_bdd hψ hM) (hv.mul_bdd hψ hM), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => norm_nonneg _)
      ((((hun n).sub hv).abs.const_mul M)) ?_)
    filter_upwards [hM] with x hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  simpa using hL1.const_mul M

theorem exists_integral_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : Lp E p μ, ∫ x, ‖f x‖ ∂μ ≤ c * ‖f‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    have h2 : 1 / p.toReal ≤ 1 := by
      rw [div_le_one (by linarith)]; exact this
    simpa using h2
  have hfin : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  refine ⟨(μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal, ENNReal.toReal_nonneg,
    fun f => ?_⟩
  have hm := (Lp.memLp f).aestronglyMeasurable
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp1 hm
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
  calc (eLpNorm f 1 μ).toReal
      ≤ (eLpNorm f p μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin) h1
    _ = _ := by rw [ENNReal.toReal_mul, Lp.norm_def, mul_comm]

/-- **Compactness of anisotropic BV on the cylinder.** -/
theorem anisotropic_compactness {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpfin : p < ⊤)
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → Lp (EuclideanSpace ℝ (Fin d)) p (cylinderMeasure d T))
    (τ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n))
    (hbound : ∃ C : ℝ, ∀ n,
      (∫ z, |u n z| ∂cylinderMeasure d T) + ‖g n‖ + ((τ n).variation univ).toReal ≤ C) :
    ∃ (k : ℕ → ℕ) (v : ℝ × UnitAddTorus (Fin d) → ℝ)
        (h : Lp (EuclideanSpace ℝ (Fin d)) p (cylinderMeasure d T))
        (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))),
      StrictMono k ∧ HasAnisotropicBV T v h σ ∧
      Tendsto (fun n => ∫ z, |u (k n) z - v z| ∂cylinderMeasure d T) atTop (𝓝 0) ∧
      (∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p (cylinderMeasure d T)),
        Tendsto (fun n => ℓ (g (k n))) atTop (𝓝 (ℓ h))) ∧
      ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•τ (k n)) atTop
          (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)) := by
  obtain ⟨C, hC⟩ := hbound
  have hT : 0 < T := (hBV 0).1
  have hpne : p ≠ ⊤ := hpfin.ne
  have hu_nn : ∀ n, 0 ≤ ∫ z, |u n z| ∂cylinderMeasure d T := fun n =>
    integral_nonneg fun z => abs_nonneg _
  have hτ_nn : ∀ n, 0 ≤ ((τ n).variation univ).toReal := fun n => ENNReal.toReal_nonneg
  have hu_le : ∀ n, ∫ z, ‖u n z‖ ∂cylinderMeasure d T ≤ C := fun n => by
    have := hC n; have := norm_nonneg (g n); have := hτ_nn n
    simpa only [Real.norm_eq_abs] using (by linarith : ∫ z, |u n z| ∂cylinderMeasure d T ≤ C)
  have hg_le : ∀ n, ‖g n‖ ≤ C := fun n => by
    have := hC n; have := hu_nn n; have := hτ_nn n; linarith
  have hτ_le : ∀ n, ((τ n).variation univ).toReal ≤ C := fun n => by
    have := hC n; have := hu_nn n; have := norm_nonneg (g n); linarith
  obtain ⟨c, hc0, hc⟩ := exists_integral_norm_le (μ := cylinderMeasure d T)
    (E := EuclideanSpace ℝ (Fin d)) (p := p) hpne
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hg_le 0)
  have hg1 : ∀ n, ∫ z, ‖g n z‖ ∂cylinderMeasure d T ≤ max C (c * C) := fun n =>
    ((hc (g n)).trans (mul_le_mul_of_nonneg_left (hg_le n) hc0)).trans (le_max_right _ _)
  -- step 1: L¹ limit
  obtain ⟨k₁, v, hk₁, hvm, hvint, hL1⟩ := exists_subseq_L1_limit hT u (fun n z => g n z) τ hBV
    (C := max C (c * C)) (fun n => (hu_le n).trans (le_max_left _ _)) hg1
    (fun n => (hτ_le n).trans (le_max_left _ _))
  -- step 2: weak limit of the gradients
  have hbdd : Bornology.IsBounded (Set.range fun n => g (k₁ n)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hg_le _⟩
  obtain ⟨h, k₂, hk₂, hweak⟩ :=
    AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp_vector hp hpne hbdd
  -- step 3: limit of the time measures
  obtain ⟨k₃, σ, hk₃, hσsupp, hσ⟩ := exists_subseq_measure_limit hT
    (fun n => τ (k₁ (k₂ n))) (C := C) (fun n => (hBV _).2.2.2.1) (fun n => hτ_le _)
  have hk : StrictMono fun n => k₁ (k₂ (k₃ n)) := hk₁.comp (hk₂.comp hk₃)
  have hsub : Tendsto (fun n => k₂ (k₃ n)) atTop atTop := (hk₂.comp hk₃).tendsto_atTop
  have hL1k : Tendsto (fun n => ∫ z, |u (k₁ (k₂ (k₃ n))) z - v z| ∂cylinderMeasure d T)
      atTop (𝓝 0) := hL1.comp hsub
  have hhI : Integrable (fun z => h z) (cylinderMeasure d T) := (Lp.memLp h).integrable Fact.out
  refine ⟨fun n => k₁ (k₂ (k₃ n)), v, h, σ, hk, ?_, hL1k,
    fun ℓ => (hweak ℓ).comp hk₃.tendsto_atTop, fun φ hφ => (hσ φ hφ).2⟩
  refine ⟨hT, hvint, hhI, hσsupp, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨hσI, hσlim⟩ := hσ φ hφ
    obtain ⟨M', hM'⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
    have hint : Integrable (fun z => v z * φ.timeDeriv z) (cylinderMeasure d T) :=
      hvint.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hM'
    refine ⟨hσI, hint, ?_⟩
    have h2 : Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•τ (k₁ (k₂ (k₃ n)))) atTop
        (𝓝 (-∫ z, v z * φ.timeDeriv z ∂cylinderMeasure d T)) := by
      have heq : ∀ n, (∫ᵛ z, φ.toCylinder z ∂•τ (k₁ (k₂ (k₃ n)))) =
          -∫ z, u (k₁ (k₂ (k₃ n))) z * φ.timeDeriv z ∂cylinderMeasure d T :=
        fun n => ((hBV _).2.2.2.2.1 φ hφ).2.2
      simp only [heq]
      exact (tendsto_integral_mul_of_L1 (fun n => (hBV _).2.1) hvint
        (φ.timeDeriv_memLp_top T).aestronglyMeasurable hM' hL1k).neg
    exact tendsto_nhds_unique hσlim h2
  · intro i
    refine ⟨hvint, ?_, fun φ => ?_⟩
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hhI
    · obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
      obtain ⟨M', hM'⟩ := exists_ae_bound_of_memLp_top (φ.spaceDeriv_memLp_top T i)
      have hψ := (φ.toCylinder_memLp_top T).aestronglyMeasurable
      have h1 : Tendsto (fun n => ∫ z, (g (k₁ (k₂ (k₃ n)))) z i * φ.toCylinder z
          ∂cylinderMeasure d T) atTop (𝓝 (∫ z, h z i * φ.toCylinder z ∂cylinderMeasure d T)) := by
        have := (hweak (AnalysisBase.Lp.coordWeightCLM (p := p) φ.toCylinder hψ M hM i)).comp
          hk₃.tendsto_atTop
        simpa only [Function.comp_def, AnalysisBase.Lp.coordWeightCLM_apply] using this
      have h2 : Tendsto (fun n => ∫ z, (g (k₁ (k₂ (k₃ n)))) z i * φ.toCylinder z
          ∂cylinderMeasure d T) atTop
          (𝓝 (-∫ z, v z * φ.spaceDeriv i z ∂cylinderMeasure d T)) := by
        have heq : ∀ n, (∫ z, (g (k₁ (k₂ (k₃ n)))) z i * φ.toCylinder z
            ∂cylinderMeasure d T) =
            -∫ z, u (k₁ (k₂ (k₃ n))) z * φ.spaceDeriv i z ∂cylinderMeasure d T :=
          fun n => ((hBV _).2.2.2.2.2 i).2.2 φ
        simp only [heq]
        exact (tendsto_integral_mul_of_L1 (fun n => (hBV _).2.1) hvint
          (φ.spaceDeriv_memLp_top T i).aestronglyMeasurable hM' hL1k).neg
      exact tendsto_nhds_unique h1 h2

end

end AnalysisBase.BoundedVariation
