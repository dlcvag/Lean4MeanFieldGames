/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Reflexive
import AnalysisBase.Lp.VectorWeakCompactness

/-!
# Tools for the limit passage

Two generic facts used when passing the regularized solutions to the limit
(`main.tex` lines 2047-2068): weak convergence in `Lᵖ` against all dual functionals gives
convergence of the pairings `∫ gₙ f` against `f ∈ Lᵠ`, and the `Lᵖ` norm is controlled by the
integral of the `p`th power.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.GomesUcer2026

noncomputable section

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- Scalar weak convergence in `Lᵖ` gives convergence of the pairing against `f ∈ Lᵠ`. -/
theorem tendsto_pairing_of_weak {g : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → ℝ} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, g n z * f z ∂μ) atTop (𝓝 (∫ z, v z * f z ∂μ)) := by
  set ℓ : StrongDual ℝ (Lp ℝ p μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p (hf.toLp f) with hℓdef
  have hℓ : ∀ h : Lp ℝ p μ, ℓ h = ∫ z, h z * f z ∂μ := by
    intro h
    rw [hℓdef, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    simp [hz, mul_comm]
  simpa only [hℓ] using hweak ℓ

/-- Weak limits of a.e. nonnegative functions are a.e. nonnegative. -/
theorem ae_nonneg_of_weak (q : ℝ≥0∞) [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    [IsFiniteMeasure μ] {g : ℕ → Lp ℝ p μ} {v : Lp ℝ p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    (hg : ∀ n, 0 ≤ᵐ[μ] g n) : 0 ≤ᵐ[μ] v := by
  refine ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp v).integrable Fact.out) ?_
  intro s hs _
  have hf : MemLp (s.indicator (fun _ => (1 : ℝ))) q μ :=
    memLp_indicator_const q hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  have key : ∀ h : Lp ℝ p μ,
      (∫ z, h z * s.indicator (fun _ => (1 : ℝ)) z ∂μ) = ∫ z in s, h z ∂μ := by
    intro h
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ s <;> simp [hz]
  have := tendsto_pairing_of_weak hweak hf
  simp only [key] at this
  refine ge_of_tendsto this (Eventually.of_forall fun n => ?_)
  exact setIntegral_nonneg_of_ae (hg n)
end Pairing

section VectorPairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] {d : ℕ}

/-- Vector-valued version, with the Euclidean inner product. -/
theorem tendsto_inner_pairing_of_weak {g : ℕ → Lp (EuclideanSpace ℝ (Fin d)) p μ}
    {v : Lp (EuclideanSpace ℝ (Fin d)) p μ}
    (hweak : ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ),
      Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f q μ) :
    Tendsto (fun n => ∫ z, inner ℝ (g n z) (f z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (v z) (f z) ∂μ)) := by
  set ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ) :=
    (innerSL ℝ).lpPairing μ q p (hf.toLp f) with hℓdef
  have hℓ : ∀ h : Lp (EuclideanSpace ℝ (Fin d)) p μ, ℓ h = ∫ z, inner ℝ (h z) (f z) ∂μ := by
    intro h
    rw [hℓdef, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz]
    exact (real_inner_comm (f z) ((h : Ω → EuclideanSpace ℝ (Fin d)) z)).symm
  simpa only [hℓ] using hweak ℓ

end VectorPairing

section Norm

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

/-- The `Lᵖ` norm, `p = ofReal r`, is controlled by the integral of the `r`th power. -/
theorem norm_le_of_integral_le {r : ℝ} (hr : 0 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    (f : Lp E (ENNReal.ofReal r) μ) {B : ℝ} (hB : (∫ z, ‖f z‖ ^ r ∂μ) ≤ B) :
    ‖f‖ ≤ B ^ (1 / r) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp0 hptop
  rw [ENNReal.toReal_ofReal hr.le] at h1
  rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (by positivity)]
  simp only [one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hB (by positivity : (0:ℝ) ≤ r⁻¹)

/-- Version with `p` equal to `ofReal r` as a hypothesis. -/
theorem norm_le_of_integral_le' {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r)
    (hp : p = ENNReal.ofReal r) (f : Lp E p μ) {B : ℝ} (hB : (∫ z, ‖f z‖ ^ r ∂μ) ≤ B) :
    ‖f‖ ≤ B ^ (1 / r) := by
  subst hp
  exact norm_le_of_integral_le hr f hB

end Norm

section Weak

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsSeparable μ] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- A bounded sequence in `Lᵖ`, `1 < p < ∞`, has a weakly convergent subsequence (scalar case;
the measure is separable because it is σ-finite). -/
theorem exists_weak_subseq (hp : 1 < p) (hpt : p ≠ ⊤) (f : ℕ → Lp ℝ p μ) {R : ℝ}
    (hR : ∀ n, ‖f n‖ ≤ R) :
    ∃ (k : ℕ → ℕ) (v : Lp ℝ p μ), StrictMono k ∧
      ∀ ℓ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => ℓ (f (k n))) atTop (𝓝 (ℓ v)) := by
  have hb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hR n
  obtain ⟨x, k, hk, hx⟩ := AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp hp hpt hb
  exact ⟨k, x, hk, hx⟩

end Weak

end

end Papers.GomesUcer2026
