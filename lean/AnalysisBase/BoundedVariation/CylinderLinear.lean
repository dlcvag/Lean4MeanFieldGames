/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic

/-!
# The linear structure of anisotropic bounded variation on the cylinder

`HasAnisotropicBV` and `HasTimeTraces` are stable under linear combinations, the spatial gradient,
the time measure and the traces combining linearly.

* `AnalysisBase.BoundedVariation.hasWeakSpaceDeriv_lincomb`: weak spatial derivatives.
* `AnalysisBase.BoundedVariation.HasAnisotropicBV.lincomb`, `.add`, `.smul`, `.neg`.
* `AnalysisBase.BoundedVariation.HasTimeTraces.lincomb`, `.add`, `.smul`, `.neg`.
* `AnalysisBase.BoundedVariation.singularPart_lincomb_nonneg`: a nonnegative combination of
  signed measures with nonnegative singular part has nonnegative singular part.
* `AnalysisBase.BoundedVariation.singularPart_withDensityᵥ`,
  `singularPart_add_withDensityᵥ`: the singular part ignores an absolutely continuous summand.

These lemmas are new and need the owner's approval before they are used by a challenge.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Linear

variable {d : ℕ} {T : ℝ}
  {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g h : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

private theorem integral_lincomb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ : X → ℝ} (c e : ℝ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    ∫ x, (c * f₁ x + e * f₂ x) ∂μ = c * ∫ x, f₁ x ∂μ + e * ∫ x, f₂ x ∂μ := by
  rw [integral_add (h₁.const_mul c) (h₂.const_mul e), integral_const_mul, integral_const_mul]

/-- Weak spatial derivatives are stable under linear combinations. -/
theorem hasWeakSpaceDeriv_lincomb {i : Fin d}
    {f₁ f₂ f₁' f₂' : ℝ × UnitAddTorus (Fin d) → ℝ} (c e : ℝ)
    (h₁ : HasWeakSpaceDeriv (T := T) i f₁ f₁') (h₂ : HasWeakSpaceDeriv (T := T) i f₂ f₂') :
    HasWeakSpaceDeriv (T := T) i (fun z => c * f₁ z + e * f₂ z)
      (fun z => c * f₁' z + e * f₂' z) := by
  obtain ⟨i1, i1', h1⟩ := h₁
  obtain ⟨i2, i2', h2⟩ := h₂
  refine ⟨(i1.const_mul c).add (i2.const_mul e), (i1'.const_mul c).add (i2'.const_mul e),
    fun φ => ?_⟩
  have a1 : Integrable (fun z => f₁' z * φ.toCylinder z) (cylinderMeasure d T) :=
    integrable_mul_test i1' (φ.toCylinder_memLp_top T)
  have a2 : Integrable (fun z => f₂' z * φ.toCylinder z) (cylinderMeasure d T) :=
    integrable_mul_test i2' (φ.toCylinder_memLp_top T)
  have b1 : Integrable (fun z => f₁ z * φ.spaceDeriv i z) (cylinderMeasure d T) :=
    integrable_mul_test i1 (φ.spaceDeriv_memLp_top T i)
  have b2 : Integrable (fun z => f₂ z * φ.spaceDeriv i z) (cylinderMeasure d T) :=
    integrable_mul_test i2 (φ.spaceDeriv_memLp_top T i)
  have e1 : (fun z => (c * f₁' z + e * f₂' z) * φ.toCylinder z) =
      fun z => c * (f₁' z * φ.toCylinder z) + e * (f₂' z * φ.toCylinder z) := by
    funext z; ring
  have e2 : (fun z => (c * f₁ z + e * f₂ z) * φ.spaceDeriv i z) =
      fun z => c * (f₁ z * φ.spaceDeriv i z) + e * (f₂ z * φ.spaceDeriv i z) := by
    funext z; ring
  rw [e1, e2, integral_lincomb c e a1 a2, integral_lincomb c e b1 b2, h1, h2]
  ring

/-- **Anisotropic bounded variation is a linear condition.** The gradient and the time measure of
`c u + e v` are `c g + e h` and `c τ + e σ`. -/
theorem HasAnisotropicBV.lincomb (c e : ℝ) (h₁ : HasAnisotropicBV T u g τ)
    (h₂ : HasAnisotropicBV T v h σ) :
    HasAnisotropicBV T (fun z => c * u z + e * v z) (fun z => c • g z + e • h z)
      (c • τ + e • σ) := by
  obtain ⟨hT, hu, hg, hτ0, htime, hspace⟩ := h₁
  obtain ⟨-, hv, hh, hσ0, htime', hspace'⟩ := h₂
  refine ⟨hT, (hu.const_mul c).add (hv.const_mul e), (hg.smul c).add (hh.smul e), ?_, ?_, ?_⟩
  · have h1 : (c • τ + e • σ).variation ≤ (c • τ).variation + (e • σ).variation :=
      VectorMeasure.variation_add_le
    refine le_antisymm ((h1 _).trans ?_) zero_le
    simp [VectorMeasure.variation_smul, hτ0, hσ0]
  · intro φ hφ
    obtain ⟨i1, i2, i3⟩ := htime φ hφ
    obtain ⟨j1, j2, j3⟩ := htime' φ hφ
    have hint : (c • τ + e • σ).Integrable φ.toCylinder :=
      (i1.smul_vectorMeasure c).add_vectorMeasure (j1.smul_vectorMeasure e)
    have e2 : (fun z => (c * u z + e * v z) * φ.timeDeriv z) =
        fun z => c * (u z * φ.timeDeriv z) + e * (v z * φ.timeDeriv z) := by
      funext z; ring
    refine ⟨hint, ?_, ?_⟩
    · rw [e2]
      exact (i2.const_mul c).add (j2.const_mul e)
    · rw [VectorMeasure.integral_add_vectorMeasure (i1.smul_vectorMeasure c)
        (j1.smul_vectorMeasure e), VectorMeasure.integral_smul_vectorMeasure,
        VectorMeasure.integral_smul_vectorMeasure, i3, j3, e2, integral_lincomb c e i2 j2]
      simp only [smul_eq_mul]
      ring
  · intro i
    have := hasWeakSpaceDeriv_lincomb c e (hspace i) (hspace' i)
    have e1 : (fun z => (c • g z + e • h z) i) = fun z => c * g z i + e * h z i := by
      funext z; simp
    rw [e1]
    exact this

theorem HasAnisotropicBV.add (h₁ : HasAnisotropicBV T u g τ) (h₂ : HasAnisotropicBV T v h σ) :
    HasAnisotropicBV T (fun z => u z + v z) (fun z => g z + h z) (τ + σ) := by
  have := HasAnisotropicBV.lincomb 1 1 h₁ h₂
  simpa using this

theorem HasAnisotropicBV.smul (c : ℝ) (h₁ : HasAnisotropicBV T u g τ) :
    HasAnisotropicBV T (fun z => c * u z) (fun z => c • g z) (c • τ) := by
  have := HasAnisotropicBV.lincomb c 0 h₁ h₁
  simpa using this

theorem HasAnisotropicBV.neg (h₁ : HasAnisotropicBV T u g τ) :
    HasAnisotropicBV T (fun z => -u z) (fun z => -g z) (-τ) := by
  have := h₁.smul (-1)
  simpa using this

end Linear

section Traces

variable {d : ℕ} {T : ℝ}
  {u v : ℝ × UnitAddTorus (Fin d) → ℝ} {a b a' b' : UnitAddTorus (Fin d) → ℝ}

/-- The slice integral of a nonnegative combination is dominated by the combination of the slice
integrals, integrated over a time set inside `(0,T)`. -/
private theorem setIntegral_slice_lincomb_le (c e : ℝ)
    (hu : Integrable u (cylinderMeasure d T)) (hv : Integrable v (cylinderMeasure d T))
    (ha : Integrable a (torusMeasure d)) (ha' : Integrable a' (torusMeasure d))
    {S : Set ℝ} (hS : S ⊆ Ioo 0 T) :
    ∫ t in S, ∫ x, |(c * u (t, x) + e * v (t, x)) - (c * a x + e * a' x)| ∂torusMeasure d ≤
      |c| * (∫ t in S, ∫ x, |u (t, x) - a x| ∂torusMeasure d) +
        |e| * ∫ t in S, ∫ x, |v (t, x) - a' x| ∂torusMeasure d := by
  have hau : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha _
  have hav : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => a' z.2) (cylinderMeasure d T) :=
    Integrable.comp_snd ha' _
  have w1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - a z.2|)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := (hu.sub hau).abs
  have w2 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |v z - a' z.2|)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := (hv.sub hav).abs
  have F1 := w1.integral_prod_left
  have F2 := w2.integral_prod_left
  have hmono : Measure.restrict (volume.restrict (Ioo 0 T)) S ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_le_self
  have hSS : volume.restrict S ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono hS le_rfl
  have G1 : Integrable (fun t => ∫ x, |u (t, x) - a x| ∂torusMeasure d) (volume.restrict S) :=
    F1.mono_measure hSS
  have G2 : Integrable (fun t => ∫ x, |v (t, x) - a' x| ∂torusMeasure d) (volume.restrict S) :=
    F2.mono_measure hSS
  have s1 := w1.prod_right_ae
  have s2 := w2.prod_right_ae
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, |(c * u (t, x) + e * v (t, x)) - (c * a x + e * a' x)| ∂torusMeasure d ≤
        |c| * (∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          |e| * ∫ x, |v (t, x) - a' x| ∂torusMeasure d := by
    filter_upwards [s1, s2] with t t1 t2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (t1.const_mul _)
      (t2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      ((t1.const_mul _).add (t2.const_mul _)) (Eventually.of_forall fun x => ?_)
    have h1 : (c * u (t, x) + e * v (t, x)) - (c * a x + e * a' x) =
        c * (u (t, x) - a x) + e * (v (t, x) - a' x) := by ring
    simp only
    rw [h1]
    calc |c * (u (t, x) - a x) + e * (v (t, x) - a' x)|
        ≤ |c * (u (t, x) - a x)| + |e * (v (t, x) - a' x)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  have hae' := ae_restrict_of_ae_restrict_of_subset hS hae
  calc ∫ t in S, ∫ x, |(c * u (t, x) + e * v (t, x)) - (c * a x + e * a' x)| ∂torusMeasure d
      ≤ ∫ t in S, (|c| * (∫ x, |u (t, x) - a x| ∂torusMeasure d) +
          |e| * ∫ x, |v (t, x) - a' x| ∂torusMeasure d) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _)
          ((G1.const_mul _).add (G2.const_mul _)) hae'
    _ = _ := by rw [integral_add (G1.const_mul _) (G2.const_mul _), integral_const_mul,
          integral_const_mul]

/-- **Time traces are a linear condition.** -/
theorem HasTimeTraces.lincomb (c e : ℝ) (h₁ : HasTimeTraces T u a b)
    (h₂ : HasTimeTraces T v a' b') :
    HasTimeTraces T (fun z => c * u z + e * v z) (fun x => c * a x + e * a' x)
      (fun x => c * b x + e * b' x) := by
  obtain ⟨hT, hu, ha, hb, h0, hT0⟩ := h₁
  obtain ⟨-, hv, ha', hb', h0', hT0'⟩ := h₂
  refine ⟨hT, (hu.const_mul c).add (hv.const_mul e), (ha.const_mul c).add (ha'.const_mul e),
    (hb.const_mul c).add (hb'.const_mul e), ?_, ?_⟩
  · have hlim : Tendsto (fun r : ℝ => |c| * (r⁻¹ *
        ∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d) + |e| * (r⁻¹ *
        ∫ t in Ioo 0 r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h0.const_mul |c|).add (h0'.const_mul |e|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr))
        (integral_nonneg fun t => integral_nonneg fun x => abs_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT hT, self_mem_nhdsWithin] with r hr hr0
      have hS : Ioo 0 r ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hr.2.le
      have := setIntegral_slice_lincomb_le c e hu hv ha ha' hS
      have hr0' : 0 < r := hr0
      calc r⁻¹ * ∫ t in Ioo 0 r, ∫ x, |(c * u (t, x) + e * v (t, x)) - (c * a x + e * a' x)|
            ∂torusMeasure d
          ≤ r⁻¹ * (|c| * (∫ t in Ioo 0 r, ∫ x, |u (t, x) - a x| ∂torusMeasure d) +
            |e| * ∫ t in Ioo 0 r, ∫ x, |v (t, x) - a' x| ∂torusMeasure d) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hr0'.le)
        _ = _ := by ring
  · have hlim : Tendsto (fun r : ℝ => |c| * (r⁻¹ *
        ∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d) + |e| * (r⁻¹ *
        ∫ t in Ioo (T - r) T, ∫ x, |v (t, x) - b' x| ∂torusMeasure d)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hT0.const_mul |c|).add (hT0'.const_mul |e|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr))
        (integral_nonneg fun t => integral_nonneg fun x => abs_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT hT, self_mem_nhdsWithin] with r hr hr0
      have hS : Ioo (T - r) T ⊆ Ioo 0 T := Ioo_subset_Ioo (by linarith [hr.2]) le_rfl
      have := setIntegral_slice_lincomb_le c e hu hv hb hb' hS
      have hr0' : 0 < r := hr0
      calc r⁻¹ * ∫ t in Ioo (T - r) T,
            ∫ x, |(c * u (t, x) + e * v (t, x)) - (c * b x + e * b' x)| ∂torusMeasure d
          ≤ r⁻¹ * (|c| * (∫ t in Ioo (T - r) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d) +
            |e| * ∫ t in Ioo (T - r) T, ∫ x, |v (t, x) - b' x| ∂torusMeasure d) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hr0'.le)
        _ = _ := by ring

theorem HasTimeTraces.add (h₁ : HasTimeTraces T u a b) (h₂ : HasTimeTraces T v a' b') :
    HasTimeTraces T (fun z => u z + v z) (fun x => a x + a' x) (fun x => b x + b' x) := by
  have := HasTimeTraces.lincomb 1 1 h₁ h₂
  simpa using this

theorem HasTimeTraces.smul (c : ℝ) (h₁ : HasTimeTraces T u a b) :
    HasTimeTraces T (fun z => c * u z) (fun x => c * a x) (fun x => c * b x) := by
  have := HasTimeTraces.lincomb c 0 h₁ h₁
  simpa using this

theorem HasTimeTraces.neg (h₁ : HasTimeTraces T u a b) :
    HasTimeTraces T (fun z => -u z) (fun x => -a x) (fun x => -b x) := by
  have := h₁.smul (-1)
  simpa using this

end Traces

section Singular

variable {α : Type*} [MeasurableSpace α]

/-- The singular part of a signed measure with density is zero. -/
theorem singularPart_withDensityᵥ (μ : Measure α) [SigmaFinite μ] (f : α → ℝ) :
    SignedMeasure.singularPart (μ.withDensityᵥ f) μ = 0 := by
  symm
  exact SignedMeasure.eq_singularPart (s := μ.withDensityᵥ f) 0 f
    (VectorMeasure.MutuallySingular.zero_left) (by rw [zero_add])

/-- Adding an absolutely continuous summand does not change the singular part. -/
theorem singularPart_add_withDensityᵥ (μ : Measure α) [SigmaFinite μ]
    (τ : SignedMeasure α) (f : α → ℝ) (ε : ℝ) :
    SignedMeasure.singularPart (τ + ε • μ.withDensityᵥ f) μ = τ.singularPart μ := by
  rw [SignedMeasure.singularPart_add, SignedMeasure.singularPart_smul,
    singularPart_withDensityᵥ μ f]
  simp

/-- A nonnegative linear combination of signed measures with nonnegative singular part has
nonnegative singular part. -/
theorem singularPart_lincomb_nonneg (μ : Measure α) [SigmaFinite μ] (τ σ : SignedMeasure α)
    {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hτ : ∀ A : Set α, MeasurableSet A → 0 ≤ τ.singularPart μ A)
    (hσ : ∀ A : Set α, MeasurableSet A → 0 ≤ σ.singularPart μ A) :
    ∀ A : Set α, MeasurableSet A → 0 ≤ (c • τ + e • σ).singularPart μ A := by
  intro A hA
  rw [SignedMeasure.singularPart_add, SignedMeasure.singularPart_smul,
    SignedMeasure.singularPart_smul, add_apply, smul_apply, smul_apply]
  exact add_nonneg (smul_nonneg hc (hτ A hA)) (smul_nonneg he (hσ A hA))

end Singular

end

end AnalysisBase.BoundedVariation
