/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.NormingField
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Spec.Domains.LipschitzBoundary
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# From the plane `ℝ × ℝ` to the Euclidean plane of the library

The challenge works with functions on `ℝ × ℝ`, while the library's bounded deformation and
Lipschitz domains live on `EuclideanSpace ℝ (Fin 2)`. This file transports the objects along
`toPlane`: it is a measure preserving linear homeomorphism, a Lipschitz boundary of `Ω` gives a
Lipschitz boundary of `toPlane '' Ω` in the sense of `AnalysisBase.Domains`, and the library's
total deformation of the transported field is at most the challenge's `symGradVariation`.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

/-- The inverse of `toPlane`. -/
def ofPlane (y : Plane) : ℝ × ℝ := (y 0, y 1)

@[simp] theorem toPlane_apply_zero (p : ℝ × ℝ) : toPlane p 0 = p.1 := by simp [toPlane]

@[simp] theorem toPlane_apply_one (p : ℝ × ℝ) : toPlane p 1 = p.2 := by simp [toPlane]

@[simp] theorem ofPlane_toPlane (p : ℝ × ℝ) : ofPlane (toPlane p) = p := by simp [ofPlane]

@[simp] theorem toPlane_ofPlane (y : Plane) : toPlane (ofPlane y) = y := by
  ext i; fin_cases i <;> simp [ofPlane]

/-- `toPlane` as a linear equivalence. -/
def toPlaneLE : (ℝ × ℝ) ≃ₗ[ℝ] Plane where
  toFun := toPlane
  invFun := ofPlane
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv := ofPlane_toPlane
  right_inv := toPlane_ofPlane

/-- `toPlane` as a continuous linear equivalence. -/
def toPlaneCE : (ℝ × ℝ) ≃L[ℝ] Plane := toPlaneLE.toContinuousLinearEquiv

theorem toPlaneCE_apply (p : ℝ × ℝ) : toPlaneCE p = toPlane p := rfl

theorem toPlane_eq : toPlane = ⇑toPlaneCE := rfl

theorem toPlane_bijective : Function.Bijective toPlane := toPlaneCE.bijective

theorem toPlane_injective : Function.Injective toPlane := toPlaneCE.injective

theorem contDiff_toPlane : ContDiff ℝ ∞ toPlane := toPlaneCE.contDiff

theorem measurePreserving_toPlane : MeasurePreserving toPlane volume volume := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h3 := h2.comp h1
  convert h3 using 1
  ext p i
  fin_cases i <;> rfl

theorem measurableEmbedding_toPlane : MeasurableEmbedding toPlane :=
  toPlaneCE.toHomeomorph.measurableEmbedding


/-! ### Lipschitz boundaries -/

open AnalysisBase.Domains in
/-- The isometry of the Euclidean plane onto the library's chart space `ℝ × ℝ¹`, which carries the
first coordinate to the normal one and the second to the graph variable. -/
def chartIso : Plane ≃ₗᵢ[ℝ] ChartSpace 1 where
  toFun y := WithLp.toLp 2 (y 0, WithLp.toLp 2 (fun _ => y 1))
  invFun x := !₂[x.fst, x.snd 0]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv x := by
    apply WithLp.ofLp_injective 2
    ext
    · simp
    · rename_i i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  norm_map' y := by
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Fin.isValue]
    simp [Real.sq_sqrt (sq_nonneg _)]

theorem chartIso_symm_apply (x : AnalysisBase.Domains.ChartSpace 1) :
    chartIso.symm x = !₂[x.fst, x.snd 0] := rfl

theorem chartIso_apply (y : Plane) :
    chartIso y = WithLp.toLp 2 (y 0, WithLp.toLp 2 (fun _ : Fin 1 => y 1)) := rfl

open AnalysisBase.Domains in
theorem chartIso_image_graphRegion (φ : ℝ → ℝ) :
    chartIso '' {y : Plane | φ (y 1) < y 0} = graphRegion (fun z : Ambient 1 => φ (z 0)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [graphRegion, chartIso_apply] using hy
  · intro hx
    refine ⟨chartIso.symm x, ?_, chartIso.apply_symm_apply x⟩
    have hx' : φ (x.snd 0) < x.fst := hx
    simpa [chartIso_symm_apply] using hx'

/-- A Lipschitz boundary of `Ω` in the sense of the challenge gives one of `toPlane '' Ω` in the
sense of the library. -/
theorem hasLipschitzBoundary_toPlane {Ω : Set (ℝ × ℝ)} (h : HasLipschitzBoundary Ω) :
    AnalysisBase.Domains.HasLipschitzBoundary (n := 1) (toPlane '' Ω) := by
  intro x hx
  have hΩ' : toPlane '' Ω = toPlaneCE.toHomeomorph '' Ω := rfl
  rw [hΩ', ← toPlaneCE.toHomeomorph.image_frontier] at hx
  obtain ⟨x0, hx0, rfl⟩ := hx
  obtain ⟨e, φ, L, r, hL, hr, hfit⟩ := h x0 hx0
  have hproj : LipschitzWith 1 (fun z : AnalysisBase.Domains.Ambient 1 => z 0) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, EuclideanSpace.dist_eq]
      simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hlip : LipschitzWith (L * 1) (fun z : AnalysisBase.Domains.Ambient 1 => φ (z 0)) :=
    hL.comp hproj
  let c : AnalysisBase.Domains.LipschitzChart 1 :=
    ⟨e.trans chartIso.toAffineIsometryEquiv, fun z => φ (z 0), _, r, hlip, hr⟩
  refine ⟨c, ?_⟩
  have hc : ∀ S : Set Plane, c.motion '' S = chartIso '' (e '' S) := fun S => by
    rw [Set.image_image]
    exact congrArg (· '' S) (funext fun z => rfl)
  unfold AnalysisBase.Domains.LipschitzChart.Fits
  change c.motion '' (toPlane '' Ω ∩ Metric.ball (toPlane x0) r) =
    AnalysisBase.Domains.graphRegion (fun z : AnalysisBase.Domains.Ambient 1 => φ (z 0)) ∩
      c.motion '' Metric.ball (toPlane x0) r
  rw [hc, hc, hfit, Set.image_inter chartIso.injective]
  exact congrArg (· ∩ _) (chartIso_image_graphRegion φ)

/-! ### Integrals over `toPlane '' Ω` -/

theorem restrict_image (Ω : Set (ℝ × ℝ)) :
    volume.restrict (toPlane '' Ω) = (volume.restrict Ω).map toPlane := by
  have h := measurableEmbedding_toPlane.restrict_map (volume : Measure (ℝ × ℝ)) (toPlane '' Ω)
  rw [measurePreserving_toPlane.map_eq, toPlane_injective.preimage_image] at h
  exact h

theorem integral_image (Ω : Set (ℝ × ℝ)) (g : Plane → ℝ) :
    ∫ y in toPlane '' Ω, g y = ∫ p in Ω, g (toPlane p) := by
  rw [restrict_image, measurableEmbedding_toPlane.integral_map]

theorem lintegral_image (Ω : Set (ℝ × ℝ)) (g : Plane → ℝ≥0∞) :
    ∫⁻ y in toPlane '' Ω, g y = ∫⁻ p in Ω, g (toPlane p) := by
  rw [restrict_image, measurableEmbedding_toPlane.lintegral_map]

theorem integrable_image_iff {F : Type*} [NormedAddCommGroup F] (Ω : Set (ℝ × ℝ)) (g : Plane → F) :
    Integrable g (volume.restrict (toPlane '' Ω)) ↔ Integrable (fun p => g (toPlane p))
      (volume.restrict Ω) := by
  rw [restrict_image, measurableEmbedding_toPlane.integrable_map_iff]
  rfl

theorem integrableOn_sqrt {Ω : Set (ℝ × ℝ)} {w₁ w₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn w₁ Ω)
    (h₂ : IntegrableOn w₂ Ω) : IntegrableOn (fun p => √(w₁ p ^ 2 + w₂ p ^ 2)) Ω := by
  refine (h₁.abs.add h₂.abs).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((h₁.aestronglyMeasurable.pow 2).add (h₂.aestronglyMeasurable.pow 2))
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact AnalysisBase.Lp.sqrt_sq_add_sq_le_abs_add_abs _ _

/-- The field `(w₁, w₂)` of the plane as a map of the Euclidean plane. -/
def fieldOf (w₁ w₂ : ℝ × ℝ → ℝ) (y : Plane) : Plane := !₂[w₁ (ofPlane y), w₂ (ofPlane y)]

@[simp] theorem fieldOf_toPlane (w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fieldOf w₁ w₂ (toPlane p) = !₂[w₁ p, w₂ p] := by
  simp [fieldOf]

theorem norm_fieldOf (w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ‖fieldOf w₁ w₂ (toPlane p)‖ = √(w₁ p ^ 2 + w₂ p ^ 2) := by
  rw [fieldOf_toPlane, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

theorem integrable_fieldOf {Ω : Set (ℝ × ℝ)} {w₁ w₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn w₁ Ω)
    (h₂ : IntegrableOn w₂ Ω) :
    Integrable (fieldOf w₁ w₂) (volume.restrict (toPlane '' Ω)) := by
  refine (integrable_image_iff Ω (fieldOf w₁ w₂)).2 ?_
  have hm : AEStronglyMeasurable (fun p => fieldOf w₁ w₂ (toPlane p)) (volume.restrict Ω) := by
    have : (fun p => fieldOf w₁ w₂ (toPlane p)) = fun p => toPlane (w₁ p, w₂ p) := by
      funext p
      rw [fieldOf_toPlane]
      rfl
    rw [this]
    exact toPlaneCE.continuous.comp_aestronglyMeasurable
      (h₁.aestronglyMeasurable.prodMk h₂.aestronglyMeasurable)
  exact (h₁.abs.add h₂.abs).mono' hm
    (Eventually.of_forall fun p => by
      rw [norm_fieldOf]
      exact AnalysisBase.Lp.sqrt_sq_add_sq_le_abs_add_abs _ _)

theorem eLpNorm_fieldOf {Ω : Set (ℝ × ℝ)} {w₁ w₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn w₁ Ω)
    (h₂ : IntegrableOn w₂ Ω) :
    eLpNorm (fieldOf w₁ w₂) 1 (volume.restrict (toPlane '' Ω)) =
      ENNReal.ofReal (∫ p in Ω, √(w₁ p ^ 2 + w₂ p ^ 2)) := by
  rw [eLpNorm_one_eq_lintegral_enorm (integrable_fieldOf h₁ h₂).aestronglyMeasurable,
    lintegral_image]
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt h₁ h₂)
    (Eventually.of_forall fun p => Real.sqrt_nonneg _)]
  refine lintegral_congr fun p => ?_
  rw [← norm_fieldOf w₁ w₂ p, ofReal_norm]


/-! ### The total deformation -/

theorem tsupport_comp_toPlane (f : Plane → ℝ) :
    tsupport (fun p => f (toPlane p)) = toPlane ⁻¹' tsupport f := by
  unfold tsupport
  rw [show (fun p => f (toPlane p)) = f ∘ toPlane from rfl, Function.support_comp_eq_preimage]
  exact (toPlaneCE.toHomeomorph.preimage_closure _).symm

theorem isTestFn_comp {Ω : Set (ℝ × ℝ)} {Φ : Plane → ℝ} (h1 : ContDiff ℝ ∞ Φ)
    (h2 : HasCompactSupport Φ) (h3 : tsupport Φ ⊆ toPlane '' Ω) :
    IsTestFn Ω (fun p => -Φ (toPlane p)) := by
  refine ⟨(h1.comp contDiff_toPlane).neg, ?_, ?_⟩
  · exact (h2.comp_isClosedEmbedding toPlaneCE.toHomeomorph.isClosedEmbedding).comp_left
      (g := fun x : ℝ => -x) neg_zero
  · have : tsupport (fun p => -Φ (toPlane p)) = tsupport (fun p => Φ (toPlane p)) := by
      unfold tsupport
      congr 1
      ext p
      simp
    rw [this, tsupport_comp_toPlane]
    intro p hp
    obtain ⟨q, hq, hqp⟩ := h3 hp
    rwa [← toPlane_injective hqp]

theorem fderiv_comp_toPlane {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => -Φ (toPlane q)) p v = -fderiv ℝ Φ (toPlane p) (toPlane v) := by
  have h : HasFDerivAt (fun q => Φ (toPlane q))
      ((fderiv ℝ Φ (toPlane p)).comp (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane)) p :=
    (hΦ (toPlane p)).hasFDerivAt.comp p toPlaneCE.hasFDerivAt
  have h2 : HasFDerivAt (fun q => -Φ (toPlane q))
      (-((fderiv ℝ Φ (toPlane p)).comp (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane))) p := h.neg
  rw [h2.fderiv]
  rfl

theorem toPlane_one_zero : toPlane (1, 0) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [toPlane]

theorem toPlane_zero_one : toPlane (0, 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [toPlane]

theorem dx_comp_toPlane {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p : ℝ × ℝ) :
    dx (fun q => -Φ (toPlane q)) p = -AnalysisBase.BoundedVariation.coordDeriv Φ 0 (toPlane p) := by
  unfold dx AnalysisBase.BoundedVariation.coordDeriv
  rw [fderiv_comp_toPlane hΦ, toPlane_one_zero]

theorem dy_comp_toPlane {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p : ℝ × ℝ) :
    dy (fun q => -Φ (toPlane q)) p = -AnalysisBase.BoundedVariation.coordDeriv Φ 1 (toPlane p) := by
  unfold dy AnalysisBase.BoundedVariation.coordDeriv
  rw [fderiv_comp_toPlane hΦ, toPlane_zero_one]

open AnalysisBase.BoundedVariation in
/-- The library's total deformation of the transported field is at most the challenge's
`symGradVariation`. -/
theorem deformationVariation_le (Ω : Set (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ → ℝ) :
    deformationVariation (toPlane '' Ω) (fieldOf w₁ w₂) ≤ symGradVariation Ω w₁ w₂ := by
  refine iSup_le fun Φ => ?_
  have t : ∀ i j, IsTestFn Ω (fun p => -Φ.val i j (toPlane p)) := fun i j =>
    isTestFn_comp (Φ.smooth i j) (Φ.compact i j) (Φ.inside i j)
  have hd : ∀ i j, Differentiable ℝ (Φ.val i j) := fun i j =>
    (Φ.smooth i j).differentiable (by simp)
  have hs : Φ.val 1 0 = Φ.val 0 1 := Φ.symm 1 0
  have hb : ∀ p, (-Φ.val 0 0 (toPlane p)) ^ 2 + 2 * (-Φ.val 0 1 (toPlane p)) ^ 2 +
      (-Φ.val 1 1 (toPlane p)) ^ 2 ≤ 1 := by
    intro p
    have := Φ.bound (toPlane p)
    simp only [Fin.sum_univ_two, hs] at this
    nlinarith
  unfold symGradVariation
  refine le_iSup_of_le (fun p => -Φ.val 0 0 (toPlane p)) (le_iSup_of_le
    (fun p => -Φ.val 0 1 (toPlane p)) (le_iSup_of_le (fun p => -Φ.val 1 1 (toPlane p))
    (le_iSup_of_le (t 0 0) (le_iSup_of_le (t 0 1) (le_iSup_of_le (t 1 1)
    (le_iSup_of_le hb ?_))))))
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_image]
  unfold symGradPairing
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [dx_comp_toPlane (hd _ _), dy_comp_toPlane (hd _ _), fieldOf_toPlane, Fin.sum_univ_two,
    hs]
  simp
  ring

end Coerc

end CrowdCollision
