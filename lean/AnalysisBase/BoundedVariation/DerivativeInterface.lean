/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.FunctionalAnalysis.VectorRieszOpen

/-! # The finite BV derivative interface

Almost-everywhere changes of a representative preserve the variational supremum, BV
membership, and the distributional derivative relation. A finite representing derivative
implies BV membership, bounds the variational supremum, and is unique on open domains.
Signed-measure Lebesgue decomposition gives canonical density and singular parts for
each gradient coordinate, preserving the zero extension outside the domain.

On open domains, the supremum definition yields a finite derivative with exactly the
variational mass. Hahn–Banach extends the smooth-field functional; its sharp vector
representation is `AnalysisBase.FunctionalAnalysis.vector_riesz_representation`, and uniqueness
is the fundamental lemma `AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test`. Restriction
gives the ambient zero extension.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The variational supremum depends only on the almost-everywhere class on the domain. -/
theorem variation_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) : variation Ω u = variation Ω v := by
  unfold variation
  congr 1
  funext φ
  congr 1
  exact integral_congr_ae (huv.mono fun x hx => congrArg (fun a => a * div φ.val x) hx)

/-- BV membership depends only on the almost-everywhere class on the domain. -/
theorem memBV_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) : MemBV Ω u ↔ MemBV Ω v := by
  unfold MemBV
  rw [integrable_congr huv, variation_congr_ae huv]

/-- The same vector measure differentiates any two almost-everywhere equal representatives. -/
theorem hasBVGradient_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
    {D : VectorMeasure (E d) (E d)} (huv : u =ᵐ[volume.restrict Ω] v) :
    HasBVGradient Ω u D ↔ HasBVGradient Ω v D := by
  have transfer {f g : E d → ℝ} (hfg : f =ᵐ[volume.restrict Ω] g)
      (hf : HasBVGradient Ω f D) : HasBVGradient Ω g D := by
    refine ⟨hf.1.congr hfg, hf.2.1, hf.2.2.1, fun φ => ?_⟩
    refine ⟨(hf.2.2.2 φ).1, fun i => ?_⟩
    have heq : (fun x => f x * coordDeriv φ.val i x) =ᵐ[volume.restrict Ω]
        (fun x => g x * coordDeriv φ.val i x) :=
      hfg.mono fun x hx => congrArg (fun a => a * coordDeriv φ.val i x) hx
    exact ⟨((hf.2.2.2 φ).2 i).1.congr heq,
      (integral_congr_ae heq).symm.trans ((hf.2.2.2 φ).2 i).2⟩
  exact ⟨transfer huv, transfer huv.symm⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem integral_field_pairing {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (φ : UnitField d Ω) :
    (∫ x in Ω, u x * div φ.val x) = -(∫ᵛ x, φ.val x ∂[innerSL ℝ; D]) := by
  classical
  let ψ : Fin d → ScalarTest d Ω := fun i =>
    { val := fun x => φ.val x i
      regular := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular
      compact := φ.compact.comp_left (g := fun x : E d => x i) rfl
      inside := (tsupport_comp_subset (g := fun y : E d => y i) rfl φ.val).trans φ.inside }
  let : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  have hφ : D.Integrable φ.val :=
    φ.regular.continuous.integrable_of_hasCompactSupport φ.compact
  let P : Fin d → E d →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let B : Fin d → E d →L[ℝ] E d →L[ℝ] ℝ := fun i =>
    ((ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d)) ∘L P i
  have hB : ∑ i, B i = (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ) := by
    ext x y
    simp only [sum_apply]
    change ∑ i, B i x y = inner ℝ x y
    simp [B, P, PiLp.inner_apply, mul_comm]
  have hcoord (i : Fin d) :
      (∫ᵛ x, (ψ i).val x ∂•D) i = (∫ᵛ x, φ.val x ∂[B i; D]) := by
    change (P i) (∫ᵛ x, (ψ i).val x ∂•D) = _
    calc
      (P i) (∫ᵛ x, (ψ i).val x ∂•D) =
          ∫ᵛ x, (ψ i).val x ∂[
            (ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
              (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d); D] :=
        VectorMeasure.continuousLinearMap_apply_integral
          (μ := D) (f := (ψ i).val)
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d))
          (C := P i) (hD.2.2.2 (ψ i)).1
      _ = ∫ᵛ x, φ.val x ∂[B i; D] :=
        VectorMeasure.integral_continuousLinearMap_comp
          (μ := D) (f := φ.val) (C := P i)
          (B := (ContinuousLinearMap.compL ℝ (E d) (E d) ℝ (P i)) ∘L
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d)) hφ
  calc
    (∫ x in Ω, u x * div φ.val x) =
        ∑ i, ∫ x in Ω, u x * coordDeriv (ψ i).val i x := by
      simp_rw [div, Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => ((hD.2.2.2 (ψ i)).2 i).1)
    _ = ∑ i, -(∫ᵛ x, φ.val x ∂[B i; D]) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [((hD.2.2.2 (ψ i)).2 i).2, hcoord]
    _ = -(∫ᵛ x, φ.val x ∂[innerSL ℝ; D]) := by
      rw [Finset.sum_neg_distrib, ← VectorMeasure.integral_finsetSum_cbm hφ, hB]

/-- The distributional derivative bounds the isotropic variational supremum. -/
theorem variation_le_gradient_mass {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) :
    variation Ω u ≤ D.variation univ := by
  let : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  apply iSup_le
  intro φ
  rw [ENNReal.ofReal_le_iff_le_toReal hD.2.1.ne, integral_field_pairing hD φ]
  calc
    -(∫ᵛ x, φ.val x ∂[innerSL ℝ; D]) ≤ ‖∫ᵛ x, φ.val x ∂[innerSL ℝ; D]‖ :=
      neg_le_abs _
    _ ≤ 1 * ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ * D.variation.real univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall φ.bound)
    _ ≤ (D.variation univ).toReal := by
      simpa only [one_mul, Measure.real] using
        mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜 := ℝ) (E := E d))
          ENNReal.toReal_nonneg

/-- A finite representing derivative implies bounded variation. -/
theorem memBV_of_hasBVGradient {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) : MemBV Ω u := by
  exact ⟨hD.1, (variation_le_gradient_mass hD).trans_lt hD.2.1⟩

/-- The fundamental lemma for `C¹` scalar tests, from the one for `C^∞` tests. -/
private theorem measure_eq_zero_of_test {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (μ : VectorMeasure (E d) (E d))
    [IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
    (htest : ∀ φ : ScalarTest d Ω, (∫ᵛ x, φ.val x ∂•μ) = 0) : μ = 0 :=
  FunctionalAnalysis.measure_eq_zero_of_test hΩ μ hsupp fun φ hφ hk hs =>
    htest ⟨φ, hφ.of_le (by exact_mod_cast le_top), hk, hs⟩

/-- A finite distributional BV gradient extended by zero outside the domain is unique. -/
theorem gradient_unique {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D D' : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (hD' : HasBVGradient Ω u D') : D = D' := by
  let : IsFiniteMeasure D.variation := ⟨hD.2.1⟩
  let : IsFiniteMeasure D'.variation := ⟨hD'.2.1⟩
  let : IsFiniteMeasure (D - D').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hsupp : (D - D').variation Ωᶜ = 0 := by
    apply le_antisymm _ zero_le
    calc
      (D - D').variation Ωᶜ ≤ (D.variation + D'.variation) Ωᶜ :=
        VectorMeasure.variation_sub_le Ωᶜ
      _ = 0 := by simp [hD.2.2.1, hD'.2.2.1]
  apply sub_eq_zero.mp
  apply measure_eq_zero_of_test hΩ (D - D') hsupp
  intro φ
  rw [VectorMeasure.integral_sub_vectorMeasure (hD.2.2.2 φ).1 (hD'.2.2.2 φ).1]
  apply sub_eq_zero.mpr
  ext i
  have hi := (hD.2.2.2 φ).2 i
  have hi' := (hD'.2.2.2 φ).2 i
  exact neg_injective (hi.2.symm.trans hi'.2)

/-- Canonical Lebesgue decomposition of a finite signed time-derivative measure. -/
theorem signedMeasure_decomposition {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ] :
    Integrable (μ.rnDeriv ρ) ρ ∧
      μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (μ.singularPart ρ).variation ⟂ₘ ρ ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation =
        ρ.withDensity (fun x => ‖μ.rnDeriv ρ x‖ₑ) := by
  refine ⟨μ.integrable_rnDeriv ρ, ?_, ?_,
    Measure.variation_withDensityᵥ (μ.integrable_rnDeriv ρ)⟩
  · simpa [add_comm] using (μ.singularPart_add_withDensity_rnDeriv_eq ρ).symm
  · have h := μ.mutuallySingular_singularPart ρ
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation] at h

/-- A signed-measure density and singular part are uniquely determined. -/
theorem signedMeasure_decomposition_unique {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
    {f : α → ℝ} {ν : SignedMeasure α} (hf : Integrable f ρ)
    (hν : ν.variation ⟂ₘ ρ) (hμ : μ = ρ.withDensityᵥ f + ν) :
    f =ᵐ[ρ] μ.rnDeriv ρ ∧ ν = μ.singularPart ρ := by
  have hν' : ν ⟂ᵥ ρ.toENNRealVectorMeasure := by
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation]
  have hμ' : μ = ν + ρ.withDensityᵥ f := by simpa [add_comm] using hμ
  exact ⟨SignedMeasure.eq_rnDeriv ν f hf hν' hμ',
    SignedMeasure.eq_singularPart ν f hν' hμ'⟩

/-- Both Lebesgue components retain the null sets of the original total variation. -/
theorem signedMeasure_decomposition_null {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
    {s : Set α} (hμ : μ.variation s = 0) :
    (μ.singularPart ρ).variation s = 0 ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation s = 0 := by
  have hle : (μ.singularPart ρ).variation ≤ μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.singularPart_totalVariation, ← SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.totalVariation]
    exact add_le_add (Measure.singularPart_le _ _) (Measure.singularPart_le _ _)
  have hs : (μ.singularPart ρ).variation s = 0 :=
    le_antisymm ((Measure.le_iff'.mp hle s).trans_eq hμ) bot_le
  refine ⟨hs, ?_⟩
  have hac : ρ.withDensityᵥ (μ.rnDeriv ρ) = μ - μ.singularPart ρ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact μ.singularPart_add_withDensity_rnDeriv_eq ρ
  rw [hac]
  apply le_antisymm _ bot_le
  calc
    (μ - μ.singularPart ρ).variation s ≤
        (μ.variation + (μ.singularPart ρ).variation) s :=
      Measure.le_iff'.mp VectorMeasure.variation_sub_le s
    _ = 0 := by simp [hμ, hs]

/-- Each coordinate of the BV gradient has a canonical density and a singular part,
both still extended by zero outside the domain. Coordinate zero is the time component. -/
theorem HasBVGradient.coord_decomposition {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} {D : VectorMeasure (E d) (E d)} (hD : HasBVGradient Ω u D)
    (i : Fin d) :
    let μ : SignedMeasure (E d) := D.mapRange
      (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous
    let ρ : Measure (E d) := volume.restrict Ω
    Integrable (μ.rnDeriv ρ) ρ ∧
      μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
      (μ.singularPart ρ).variation ⟂ₘ ρ ∧
      (μ.singularPart ρ).variation Ωᶜ = 0 ∧
      (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation Ωᶜ = 0 := by
  let μ : SignedMeasure (E d) := D.mapRange
    (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous
  let ρ : Measure (E d) := volume.restrict Ω
  have hμ : μ.variation Ωᶜ = 0 := by
    have hle : μ.variation ≤ D.variation := by
      apply VectorMeasure.variation_le_of_forall_enorm_le
      intro s _
      exact (PiLp.enorm_apply_le (D s) i).trans (D.enorm_measure_le_variation s)
    exact le_antisymm ((hle Ωᶜ).trans_eq hD.2.2.1) bot_le
  obtain ⟨hi, heq, hsing, _⟩ := signedMeasure_decomposition μ ρ
  obtain ⟨hs, ha⟩ := signedMeasure_decomposition_null μ ρ hμ
  exact ⟨hi, heq, hsing, hs, ha⟩


noncomputable section

open Filter
open scoped BoundedContinuousFunction CompactlySupported

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

/- The divergence functional has the sharp sup-norm bound on smooth fields. -/

/-- The subspace of bounded C¹ fields with compact support inside the domain. -/
private def smoothFields (d : ℕ) (Ω : Set (E d)) : Submodule ℝ (E d →ᵇ E d) where
  carrier := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := by
    exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩

private theorem integrable_mul_coord {d : ℕ} {Ω : Set (E d)}
    {u f : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin d) :
    Integrable (fun x => u x * coordDeriv f i x) (volume.restrict Ω) := by
  have hcont : Continuous (coordDeriv f i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcomp : HasCompactSupport (coordDeriv f i) := hc.fderiv_apply ℝ _
  obtain ⟨C, hC⟩ := (hcomp.isCompact_range hcont).isBounded |>.exists_norm_le
  simpa [mul_comm] using hu.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))

private theorem integrable_mul_div {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (f : smoothFields d Ω) :
    Integrable (fun x => u x * div f.val x) (volume.restrict Ω) := by
  simp_rw [div, Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  exact integrable_mul_coord hu
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp f.property.1)
    (f.property.2.1.comp_left (g := fun x : E d => x i) rfl) i

private theorem div_add {d : ℕ} {f g : E d → E d}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    div (fun x => f x + g x) = fun x => div f x + div g x := by
  funext x
  have hfc (i : Fin d) : DifferentiableAt ℝ (fun y => f y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf).differentiable (by simp) x
  have hgc (i : Fin d) : DifferentiableAt ℝ (fun y => g y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg).differentiable (by simp) x
  change (∑ i, (fderiv ℝ (fun y => f y i + g y i) x) _) = _
  simp_rw [fun i => fderiv_fun_add (hfc i) (hgc i)]
  simp [div, coordDeriv, Finset.sum_add_distrib]

private theorem div_smul {d : ℕ} {f : E d → E d}
    (hf : ContDiff ℝ 1 f) (c : ℝ) :
    div (fun x => c • f x) = fun x => c * div f x := by
  funext x
  have hfc (i : Fin d) : DifferentiableAt ℝ (fun y => f y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf).differentiable (by simp) x
  change (∑ i, (fderiv ℝ (fun y => c * f y i) x) _) = _
  simp_rw [fderiv_const_mul (hfc _)]
  simp [div, coordDeriv, Finset.mul_sum]

/-- The negative divergence pairing, defined where its integrals are integrable. -/
private noncomputable def smoothFunctional {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}
    (hu : Integrable u (volume.restrict Ω)) : smoothFields d Ω →ₗ[ℝ] ℝ where
  toFun f := -(∫ x in Ω, u x * div f.val x)
  map_add' f g := by
    change -(∫ x in Ω, u x * div (fun y => f.val y + g.val y) x) = _
    rw [div_add f.property.1 g.property.1]
    simp_rw [mul_add]
    rw [integral_add (integrable_mul_div hu f) (integrable_mul_div hu g)]
    exact neg_add _ _
  map_smul' c f := by
    change -(∫ x in Ω, u x * div (fun y => c • f.val y) x) = _
    rw [div_smul f.property.1 c]
    simp_rw [mul_left_comm (u _) c]
    rw [integral_const_mul]
    simp


private theorem smoothFunctional_bound_one {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}
    (hu : MemBV Ω u) (f : smoothFields d Ω) (hf : ‖f‖ ≤ 1) :
    smoothFunctional (Ω := Ω) (u := u) hu.1 f ≤ (variation Ω u).toReal := by
  let φ : UnitField d Ω :=
    { val := fun x => -f.val x
      regular := f.property.1.neg
      compact := f.property.2.1.neg
      inside := by simpa only [tsupport_fun_neg] using f.property.2.2
      bound := fun x => by
        rw [norm_neg]
        exact (BoundedContinuousFunction.norm_coe_le_norm f.val x).trans hf }
  have h := le_iSup (fun φ : UnitField d Ω =>
    ENNReal.ofReal (∫ x in Ω, u x * div φ.val x)) φ
  have heq : (∫ x in Ω, u x * div φ.val x) = smoothFunctional (Ω := Ω) (u := u) hu.1 f := by
    change (∫ x in Ω, u x * div (fun y => -f.val y) x) = _
    have hd := div_smul f.property.1 (-1)
    simp only [neg_one_smul, neg_one_mul] at hd
    rw [hd]
    simp only [smoothFunctional, mul_neg, integral_neg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [heq] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp h

private theorem smoothFunctional_bound {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}
    (hu : MemBV Ω u) (f : smoothFields d Ω) :
    ‖smoothFunctional (Ω := Ω) (u := u) hu.1 f‖ ≤ (variation Ω u).toReal * ‖f‖ := by
  have h := LinearMap.bound_of_ball_bound' (E := smoothFields d Ω)
    (𝕜 := ℝ) (r := 1) one_pos (variation Ω u).toReal
    (smoothFunctional (Ω := Ω) (u := u) hu.1)
    (fun g hg => by
      have hg' : ‖g‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, smoothFunctional_bound_one (Ω := Ω) (u := u) hu g hg'⟩
      have hneg := smoothFunctional_bound_one (Ω := Ω) (u := u) hu (-g)
        (by simpa only [norm_neg] using hg')
      rw [map_neg] at hneg
      linarith) f
  simpa only [div_one] using h

private theorem exists_bvFunctional {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}
    (hu : MemBV Ω u) :
    ∃ L : (E d →ᵇ E d) →L[ℝ] ℝ,
      ‖L‖ ≤ (variation Ω u).toReal ∧
      ∀ f : smoothFields d Ω, L f.val = -(∫ x in Ω, u x * div f.val x) := by
  let F : smoothFields d Ω →L[ℝ] ℝ := LinearMap.mkContinuous (𝕜 := ℝ)
    (𝕜₂ := ℝ) (E := smoothFields d Ω) (F := ℝ)
    (smoothFunctional (Ω := Ω) (u := u) hu.1) (variation Ω u).toReal
    (smoothFunctional_bound (Ω := Ω) (u := u) hu)
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq (smoothFields d Ω) F
  refine ⟨L, ?_, hL⟩
  rw [hn]
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

private theorem hasBVGradient_restrict {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : MemBV Ω u)
    (D : VectorMeasure (E d) (E d))
    (hD : D.variation univ ≤ variation Ω u)
    (htest : ∀ φ : ScalarTest d Ω, ∀ i : Fin d,
      (∫ᵛ x, φ.val x ∂•D) i = -(∫ x in Ω, u x * coordDeriv φ.val i x)) :
    HasBVGradient Ω u (D.restrict Ω) ∧
      (D.restrict Ω).variation univ ≤ variation Ω u := by
  have hfin : D.variation univ < ⊤ := hD.trans_lt hu.2
  let : IsFiniteMeasure D.variation := ⟨hfin⟩
  have hmass : (D.restrict Ω).variation univ ≤ variation Ω u := by
    rw [VectorMeasure.variation_restrict hΩ.measurableSet, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ Ω)).trans hD
  refine ⟨⟨hu.1, hmass.trans_lt hu.2, ?_, fun φ => ?_⟩, hmass⟩
  · rw [VectorMeasure.variation_restrict hΩ.measurableSet]
    rw [Measure.restrict_apply hΩ.measurableSet.compl]
    simp
  · refine ⟨φ.regular.continuous.integrable_of_hasCompactSupport φ.compact,
      fun i => ⟨integrable_mul_coord hu.1 φ.regular φ.compact i, ?_⟩⟩
    have hzero : ∀ x, x ∉ Ω → φ.val x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))
    rw [VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      hΩ.measurableSet hzero, htest φ i, neg_neg]

private theorem div_scalar_single {d : ℕ} (φ : E d → ℝ)
    (i : Fin d) :
    div (fun x => φ x • EuclideanSpace.single i 1) = coordDeriv φ i := by
  classical
  funext x
  unfold div coordDeriv
  have hi (j : Fin d) :
      (fun y => (φ y • EuclideanSpace.single i (1 : ℝ)) j) =
        if i = j then φ else fun _ => 0 := by
    funext y
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  simp_rw [hi]
  simp only [apply_ite (fun f => fderiv ℝ f x)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private theorem scalar_single_field {d : ℕ} {Ω : Set (E d)}
    (φ : ScalarTest d Ω) (i : Fin d) :
    ∃ f : E d →ᵇ E d,
      (∀ x, f x = φ.val x • EuclideanSpace.single i 1) ∧
      ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω := by
  let g : CompactlySupportedContinuousMap (E d) (E d) :=
    ⟨⟨fun x => φ.val x • EuclideanSpace.single i 1,
      φ.regular.continuous.smul continuous_const⟩, φ.compact.smul_right⟩
  refine ⟨g.toBoundedContinuousFunction, fun _ => rfl, ?_, ?_, ?_⟩
  · exact φ.regular.smul (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
  · exact φ.compact.smul_right
  · exact (tsupport_smul_subset_left φ.val
      (fun _ => EuclideanSpace.single i (1 : ℝ))).trans φ.inside

private theorem exists_sharp_gradient {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ D : VectorMeasure (E d) (E d),
      HasBVGradient Ω u D ∧ D.variation univ ≤ variation Ω u := by
  obtain ⟨L, hL, hrep⟩ := exists_bvFunctional hu
  obtain ⟨D, hD, htest⟩ := FunctionalAnalysis.vector_riesz_representation L ENNReal.toReal_nonneg hL
  rw [ENNReal.ofReal_toReal hu.2.ne] at hD
  refine ⟨D.restrict Ω, hasBVGradient_restrict hΩ hu D hD ?_⟩
  intro φ i
  let ψ : CompactlySupportedContinuousMap (E d) ℝ :=
    ⟨⟨φ.val, φ.regular.continuous⟩, φ.compact⟩
  obtain ⟨f, hf, hfr, hfc, hfs⟩ := scalar_single_field φ i
  calc
    (∫ᵛ x, φ.val x ∂•D) i = L f := htest ψ.toBoundedContinuousFunction f i hfc hf
    _ = -(∫ x in Ω, u x * coordDeriv φ.val i x) := by
      have h := hrep ⟨f, hfr, hfc, hfs⟩
      change L f = -(∫ x in Ω, u x * div f x) at h
      have heq : (f : E d → E d) = fun x => φ.val x • EuclideanSpace.single i 1 :=
        funext hf
      rwa [heq, div_scalar_single] at h

/-- On open sets, finite variational BV is equivalent to a finite vector derivative. -/
theorem memBV_iff_gradient {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (u : E d → ℝ) :
    MemBV Ω u ↔ ∃ D : VectorMeasure (E d) (E d), HasBVGradient Ω u D := by
  refine ⟨fun hu => ?_, fun ⟨D, hD⟩ => memBV_of_hasBVGradient hD⟩
  obtain ⟨D, hD, _⟩ := exists_sharp_gradient hΩ hu
  exact ⟨D, hD⟩

/-- The zero-extended derivative is unique and its Euclidean mass is the variation. -/
theorem gradient_unique_mass {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D D' : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (hD' : HasBVGradient Ω u D') :
    D = D' ∧ D.variation univ = variation Ω u := by
  refine ⟨gradient_unique hΩ hD hD', ?_⟩
  obtain ⟨D₀, hD₀, hm⟩ := exists_sharp_gradient hΩ (memBV_of_hasBVGradient hD)
  have heq : D = D₀ := gradient_unique hΩ hD hD₀
  exact le_antisymm (heq ▸ hm) (variation_le_gradient_mass hD)

end

end AnalysisBase.BoundedVariation
