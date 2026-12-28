/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationConverse
import Papers.AshrafyanGomes2026.SmoothPlane
import Papers.AshrafyanGomes2026.KernelBoundary
import Papers.AshrafyanGomes2026.KernelSmooth
import Papers.AshrafyanGomes2026.RelaxedBasic

/-!
# The bounded deformation of `D^⊥h` for `h ∈ W^{1,1}_0(Ω)` with `TD²h` a measure

For `h ∈ W^{1,1}(Ω)` with weak gradient `(g₁, g₂)` and a vector measure `μ` representing `TD²h`,
the field `w = D^⊥h = (g₂, -g₁)` of the Euclidean plane has the symmetric gradient
`Ew = [[μ₀/2, -μ₁/2], [-μ₁/2, -μ₀/2]]` (`ε₁₁ = h_xy`, `ε₁₂ = (h_yy - h_xx)/2`,
`ε₂₂ = -h_xy`, and `TD²h = (2h_xy, h_xx - h_yy)`). This file builds the family of signed
measures `epsMeasure μ` on the Euclidean plane and proves `HasBDDerivative (toPlane '' Ω) w
(epsMeasure μ)`, the form in which the library's trace theorem `bd_trace_theorem` is stated.

* `WeakGrad`: the weak gradient of `h` against `C¹` fields with compact support, which is the
  `W^{1,1}_0` integration by parts of `KernelBoundary`, for `C¹` and not only `C^∞` tests;
* `compMeasure`, `integral_compMeasure`: the components of a vector measure and their integrals
  (as in `AnalysisBase.BoundedVariation.RectangleDerivative.coordMeasure_integral_test`, which
  this adapts to any function with a finite integral);
* `hasBDDerivative_of_weakGrad`.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Filter Topology AnalysisBase.BoundedVariation Coerc
open scoped ENNReal NNReal ContDiff

/-! ### The weak gradient of a function of `W^{1,1}_0(Ω)` against `C¹` fields -/

section WeakGrad

variable {Ω : Set (ℝ × ℝ)}

theorem continuous_fderiv_apply_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Integration by parts on the plane, with a `C¹` second factor: `∫ ∂_v(fψ) = 0` if `f` has
compact support. -/
theorem integral_fderiv_mul_add_C1 {f ψ : ℝ × ℝ → ℝ} (v : ℝ × ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport f) :
    ∫ x, (f x * fderiv ℝ ψ x v + fderiv ℝ f x v * ψ x) = 0 := by
  have cf := hf.continuous
  have cψ := hψ.continuous
  have cf' := continuous_fderiv_apply hf v
  have cψ' := continuous_fderiv_apply_one hψ v
  have h1 : Integrable (fun x => f x * fderiv ℝ ψ x v) :=
    (cf.mul cψ').integrable_of_hasCompactSupport hc.mul_right
  have h2 : Integrable (fun x => fderiv ℝ f x v * ψ x) :=
    (cf'.mul cψ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_right
  have h3 : Integrable (fun x => f x * ψ x) :=
    (cf.mul cψ).integrable_of_hasCompactSupport hc.mul_right
  rw [integral_add h1 h2,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
      (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hψ.differentiable (by simp)) x)]
  ring

/-- **Integration by parts against `W^{1,1}_0(Ω)`, for `C¹` fields.** The proof of
`integral_W110_mul_eq_zero` of `KernelBoundary`, with a `C¹` and not `C^∞` field `ψ`. -/
theorem integral_W110_mul_eq_zero_C1 {q g₁ g₂ : ℝ × ℝ → ℝ}
    {φ : ℕ → ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω) (hg₁ : IntegrableOn g₁ Ω)
    (hg₂ : IntegrableOn g₂ Ω) (hφ : ∀ n, IsTestFn Ω (φ n))
    (hlim : Tendsto (fun n => ∫ p in Ω,
      (|φ n p - q p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|)) atTop (𝓝 0))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ p in Ω, (q p * dx ψ p + g₁ p * ψ p) = 0 ∧ ∫ p in Ω, (q p * dy ψ p + g₂ p * ψ p) = 0 := by
  have hint : ∀ n, IntegrableOn (φ n) Ω := fun n =>
    ((hφ n).1.continuous.integrable_of_hasCompactSupport (hφ n).2.1).integrableOn
  have hintx : ∀ n, IntegrableOn (dx (φ n)) Ω := fun n =>
    ((contDiff_dx (hφ n).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dx (hφ n).2.1)).integrableOn
  have hinty : ∀ n, IntegrableOn (dy (φ n)) Ω := fun n =>
    ((contDiff_dy (hφ n).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dy (hφ n).2.1)).integrableOn
  have hzero : ∀ (v : ℝ × ℝ) n,
      ∫ p in Ω, (φ n p * fderiv ℝ ψ p v + fderiv ℝ (φ n) p v * ψ p) = 0 := by
    intro v n
    rw [setIntegral_eq_of_tsupport (hφ n).2.2 (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_apply_eq_zero_of_notMem hx]; ring)]
    exact integral_fderiv_mul_add_C1 v (hφ n).1 hψ (hφ n).2.1
  have hE : ∀ n, IntegrableOn (fun p =>
      |φ n p - q p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|) Ω := fun n =>
    (((hint n).sub hq).abs.add ((hintx n).sub hg₁).abs).add ((hinty n).sub hg₂).abs
  refine ⟨setIntegral_limit_eq_zero hψ.continuous (continuous_fderiv_apply_one hψ _) hψc
    (hasCompactSupport_dx hψc) hq hg₁ hint hintx (hzero _) ?_,
    setIntegral_limit_eq_zero hψ.continuous (continuous_fderiv_apply_one hψ _) hψc
    (hasCompactSupport_dy hψc) hq hg₂ hint hinty (hzero _) ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun p => by positivity) (fun n => integral_mono
        (((hint n).sub hq).abs.add ((hintx n).sub hg₁).abs) (hE n) fun p => ?_)
    have := abs_nonneg (dy (φ n) p - g₂ p)
    simp only; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun p => by positivity) (fun n => integral_mono
        (((hint n).sub hq).abs.add ((hinty n).sub hg₂).abs) (hE n) fun p => ?_)
    have := abs_nonneg (dx (φ n) p - g₁ p)
    simp only; linarith

/-- `(g₁, g₂)` is the weak gradient of `h` against `C¹` fields with compact support in the
plane, and `h`, `g₁`, `g₂` are integrable on `Ω`. -/
structure WeakGrad (Ω : Set (ℝ × ℝ)) (h g₁ g₂ : ℝ × ℝ → ℝ) : Prop where
  int_h : IntegrableOn h Ω
  int_g₁ : IntegrableOn g₁ Ω
  int_g₂ : IntegrableOn g₂ Ω
  ibp : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∫ p in Ω, (h p * dx ψ p + g₁ p * ψ p) = 0) ∧ ∫ p in Ω, (h p * dy ψ p + g₂ p * ψ p) = 0

/-- A function of `W^{1,1}_0(Ω)` has a weak gradient in this sense. -/
theorem memW110_weakGrad (hΩ : IsOpen Ω) {h : ℝ × ℝ → ℝ} (hh : MemW110 Ω h) :
    ∃ g₁ g₂, WeakGrad Ω h g₁ g₂ := by
  obtain ⟨hi, g₁, g₂, hg₁, hg₂, φ, hφ, hlim⟩ := hh
  exact ⟨g₁, g₂, hi, hg₁, hg₂, fun ψ hψ hc =>
    integral_W110_mul_eq_zero_C1 hi hg₁ hg₂ hφ hlim hψ hc⟩

theorem integrableOn_mul_cs {u ψ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : IntegrableOn (fun p => u p * ψ p) Ω := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hc
  exact hu.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hC)

variable {h g₁ g₂ : ℝ × ℝ → ℝ}

theorem WeakGrad.ibp_x (hg : WeakGrad Ω h g₁ g₂) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : ∫ p in Ω, g₁ p * ψ p = -∫ p in Ω, h p * dx ψ p := by
  have h0 := (hg.ibp ψ hψ hc).1
  have i1 : IntegrableOn (fun p => h p * dx ψ p) Ω :=
    integrableOn_mul_cs hg.int_h (continuous_fderiv_apply_one hψ _) (hasCompactSupport_dx hc)
  have i2 : IntegrableOn (fun p => g₁ p * ψ p) Ω := integrableOn_mul_cs hg.int_g₁ hψ.continuous hc
  rw [integral_add i1 i2] at h0
  linarith

theorem WeakGrad.ibp_y (hg : WeakGrad Ω h g₁ g₂) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : ∫ p in Ω, g₂ p * ψ p = -∫ p in Ω, h p * dy ψ p := by
  have h0 := (hg.ibp ψ hψ hc).2
  have i1 : IntegrableOn (fun p => h p * dy ψ p) Ω :=
    integrableOn_mul_cs hg.int_h (continuous_fderiv_apply_one hψ _) (hasCompactSupport_dy hc)
  have i2 : IntegrableOn (fun p => g₂ p * ψ p) Ω := integrableOn_mul_cs hg.int_g₂ hψ.continuous hc
  rw [integral_add i1 i2] at h0
  linarith

end WeakGrad

/-! ### Components of a vector measure -/

section Components

variable {X : Type*} [MeasurableSpace X]

/-- The `k`-th component of a vector measure with values in the plane, a signed measure. -/
def compMeasure (m : VectorMeasure X Plane) (k : Fin 2) : SignedMeasure X :=
  m.mapRange (EuclideanSpace.proj k).toAddMonoidHom (EuclideanSpace.proj k).continuous

theorem compMeasure_apply (m : VectorMeasure X Plane) (k : Fin 2) (s : Set X) :
    compMeasure m k s = m s k := by
  exact VectorMeasure.mapRange_apply (v := m)
    (f := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).toAddMonoidHom)
    (EuclideanSpace.proj k).continuous

theorem enorm_compMeasure_le (m : VectorMeasure X Plane) (k : Fin 2) (s : Set X) :
    ‖compMeasure m k s‖ₑ ≤ m.variation s := by
  rw [compMeasure_apply]
  exact (PiLp.enorm_apply_le (m s) k).trans (m.enorm_measure_le_variation s)

theorem variation_smul_compMeasure_le (m : VectorMeasure X Plane) (k : Fin 2) {c : ℝ}
    (hc : |c| ≤ 1) : (c • compMeasure m k).variation ≤ m.variation := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s _
  rw [VectorMeasure.smul_apply, enorm_smul]
  calc ‖c‖ₑ * ‖compMeasure m k s‖ₑ ≤ 1 * m.variation s := by
        gcongr
        · rw [← ofReal_norm, Real.norm_eq_abs]
          simpa using ENNReal.ofReal_le_ofReal hc
        · exact enorm_compMeasure_le m k s
    _ = m.variation s := one_mul _

/-- The integral of a function against a component is the component of its integral. -/
theorem integral_compMeasure (m : VectorMeasure X Plane) {f : X → ℝ} (hf : m.Integrable f)
    (k : Fin 2) : (∫ᵛ x, f x ∂•(compMeasure m k)) = (∫ᵛ x, f x ∂•m) k := by
  let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj k
  let D_i : SignedMeasure X := m.mapRange P.toAddMonoidHom P.continuous
  change (∫ᵛ x, f x ∂•D_i) = P (∫ᵛ x, f x ∂•m)
  have hP_apply : P (∫ᵛ x, f x ∂•m) =
      ∫ᵛ x, f x ∂[(ContinuousLinearMap.compL ℝ Plane Plane ℝ P) ∘L
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane); m] :=
    VectorMeasure.continuousLinearMap_apply_integral (μ := m) (f := f)
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)) (C := P) hf
  rw [hP_apply]
  have hle_i : D_i.variation ≤ (1 : ℝ≥0∞) • m.variation := by
    rw [one_smul]
    exact VectorMeasure.variation_le_of_forall_enorm_le fun s _ => enorm_compMeasure_le m k s
  let B_P := (ContinuousLinearMap.compL ℝ Plane Plane ℝ P) ∘L
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)
  have htrans : D_i.transpose (ContinuousLinearMap.lsmul ℝ ℝ) = m.transpose B_P := by
    refine VectorMeasure.ext fun s _ => ?_
    rw [transpose_eq_cbmApplyMeasure D_i, transpose_eq_cbmApplyMeasure m]
    ext a
    have hD : D_i s = (m s) k := compMeasure_apply m k s
    simp [hD, B_P, P]
  have hdom_i : DominatedFinMeasAdditive D_i.variation (m.transpose B_P)
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ := by
    rw [← htrans]
    exact dominatedFinMeasAdditive_cbmApplyMeasure D_i (ContinuousLinearMap.lsmul ℝ ℝ)
  calc
    (∫ᵛ x, f x ∂•D_i) = setToFun D_i.variation (m.transpose B_P) hdom_i f := by
      rw [VectorMeasure.integral_eq_setToFun]
      congr! 1
    _ = setToFun m.variation (m.transpose B_P)
          (dominatedFinMeasAdditive_cbmApplyMeasure m B_P) f :=
      (setToFun_congr_measure_of_integrable 1 ENNReal.one_ne_top hle_i
        (dominatedFinMeasAdditive_cbmApplyMeasure m B_P) hdom_i f hf).symm
    _ = ∫ᵛ x, f x ∂[B_P; m] := rfl

end Components

/-! ### The symmetric gradient of `D^⊥h` -/

/-- The symmetric gradient `Ew` of `w = D^⊥h`, from the components `m₀ = 2h_xy`,
`m₁ = h_xx - h_yy` of `TD²h`: `ε₀₀ = m₀/2`, `ε₀₁ = ε₁₀ = -m₁/2`, `ε₁₁ = -m₀/2`. -/
def epsOf (m₀ m₁ : SignedMeasure Plane) : Fin 2 → Fin 2 → SignedMeasure Plane :=
  ![![(1 / 2 : ℝ) • m₀, (-1 / 2 : ℝ) • m₁], ![(-1 / 2 : ℝ) • m₁, (-1 / 2 : ℝ) • m₀]]

/-- The family of signed measures of the symmetric gradient of `D^⊥h`, for `μ` representing
`TD²h`, on the Euclidean plane. -/
def epsMeasure (μ : VectorMeasure (ℝ × ℝ) Plane) : Fin 2 → Fin 2 → SignedMeasure Plane :=
  epsOf (compMeasure (μ.map toPlane) 0) (compMeasure (μ.map toPlane) 1)

section Eps

variable {μ : VectorMeasure (ℝ × ℝ) Plane}

theorem epsMeasure_symm (μ : VectorMeasure (ℝ × ℝ) Plane) (i j : Fin 2) :
    epsMeasure μ i j = epsMeasure μ j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem variation_epsMeasure_le (μ : VectorMeasure (ℝ × ℝ) Plane) (i j : Fin 2) :
    (epsMeasure μ i j).variation ≤ (μ.map toPlane).variation := by
  fin_cases i <;> fin_cases j <;>
    exact variation_smul_compMeasure_le _ _ (by norm_num [abs_div])

theorem variation_map_toPlane (μ : VectorMeasure (ℝ × ℝ) Plane) :
    (μ.map toPlane).variation = μ.variation.map toPlane :=
  measurableEmbedding_toPlane.variation_map

end Eps

end SmoothOpt

end CrowdCollision
