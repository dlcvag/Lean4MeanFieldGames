/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.VectorRieszOpen
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedRiesz

/-!
# The Riesz representation of `TD²ψ` (the reading of `TD²ψ ∈ 𝓜(Ω; ℝ²)`)

For `ψ ∈ L¹(Ω)`, the supremum `|TD²ψ|(Ω)` is finite exactly when a finite vector measure
represents the distribution `TD²ψ`; the measure is unique and its total variation is
`|TD²ψ|(Ω)`. The proof follows the library's `DerivativeInterface`, for the gradient of a BV
function: the pairing is a linear functional on the test fields, bounded for the sup norm by
`|TD²ψ|(Ω)`; Hahn–Banach extends it to all bounded continuous fields with the same norm, the
vector Riesz theorem (`RelaxedRiesz`) represents it by a vector measure of the same mass, and
the restriction to `Ω` is the representing measure. Uniqueness is the library's fundamental lemma
for vector measures, carried to `ℝ × ℝ` by `toPlane`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported ContDiff

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Set (ℝ × ℝ)}

/-! ### Fields of the plane -/

/-- The field `x ↦ (Φ₁ x, Φ₂ x)` with values in the Euclidean plane. -/
def fld (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Plane :=
  Φ₁ x • EuclideanSpace.single 0 1 + Φ₂ x • EuclideanSpace.single 1 1

@[simp] theorem fld_zero (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : fld Φ₁ Φ₂ x 0 = Φ₁ x := by
  simp [fld, PiLp.single_apply]

@[simp] theorem fld_one (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : fld Φ₁ Φ₂ x 1 = Φ₂ x := by
  simp [fld, PiLp.single_apply]

theorem norm_fld_sq (Φ₁ Φ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ‖fld Φ₁ Φ₂ x‖ ^ 2 = Φ₁ x ^ 2 + Φ₂ x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, fld_zero, fld_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

theorem continuous_fld {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Φ₁) (c₂ : Continuous Φ₂) :
    Continuous (fld Φ₁ Φ₂) := by
  unfold fld
  fun_prop

theorem hasCompactSupport_fld {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (k₁ : HasCompactSupport Φ₁)
    (k₂ : HasCompactSupport Φ₂) : HasCompactSupport (fld Φ₁ Φ₂) :=
  (k₁.smul_right (f' := fun _ => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane))).add
    (k₂.smul_right (f' := fun _ => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane)))

/-- The total mass bound of a vector measure on a field: `|⟨μ, Φ⟩| ≤ sup|Φ| · |μ|`. -/
theorem measurePairing_eq_integral (μ : VectorMeasure (ℝ × ℝ) Plane)
    [IsFiniteMeasure μ.variation] {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Φ₁)
    (k₁ : HasCompactSupport Φ₁) (c₂ : Continuous Φ₂) (k₂ : HasCompactSupport Φ₂) :
    measurePairing μ Φ₁ Φ₂ = ∫ᵛ x, fld Φ₁ Φ₂ x ∂[innerSL ℝ; μ] := by
  classical
  let ψ : Fin 2 → ℝ × ℝ → ℝ := fun i x => fld Φ₁ Φ₂ x i
  have hψ0 : ψ 0 = Φ₁ := funext fun x => fld_zero _ _ x
  have hψ1 : ψ 1 = Φ₂ := funext fun x => fld_one _ _ x
  have hφ : μ.Integrable (fld Φ₁ Φ₂) :=
    (continuous_fld c₁ c₂).integrable_of_hasCompactSupport (hasCompactSupport_fld k₁ k₂)
  have hψi (i : Fin 2) : μ.Integrable (ψ i) := by
    fin_cases i
    · change μ.Integrable (ψ 0)
      rw [hψ0]; exact c₁.integrable_of_hasCompactSupport k₁
    · change μ.Integrable (ψ 1)
      rw [hψ1]; exact c₂.integrable_of_hasCompactSupport k₂
  let P : Fin 2 → Plane →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let B : Fin 2 → Plane →L[ℝ] Plane →L[ℝ] ℝ := fun i =>
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ (P i)) ∘L
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)) ∘L P i
  have hB : ∑ i, B i = (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) := by
    ext x y
    simp only [sum_apply]
    change ∑ i, B i x y = inner ℝ x y
    simp [B, P, PiLp.inner_apply, mul_comm]
  have hcoord (i : Fin 2) :
      (∫ᵛ x, ψ i x ∂•μ) i = (∫ᵛ x, fld Φ₁ Φ₂ x ∂[B i; μ]) := by
    change (P i) (∫ᵛ x, ψ i x ∂•μ) = _
    calc
      (P i) (∫ᵛ x, ψ i x ∂•μ) =
          ∫ᵛ x, ψ i x ∂[
            (ContinuousLinearMap.compL ℝ Plane Plane ℝ (P i)) ∘L
              (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane); μ] :=
        VectorMeasure.continuousLinearMap_apply_integral
          (μ := μ) (f := ψ i)
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane))
          (C := P i) (hψi i)
      _ = ∫ᵛ x, fld Φ₁ Φ₂ x ∂[B i; μ] :=
        VectorMeasure.integral_continuousLinearMap_comp
          (μ := μ) (f := fld Φ₁ Φ₂) (C := P i)
          (B := (ContinuousLinearMap.compL ℝ Plane Plane ℝ (P i)) ∘L
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)) hφ
  calc
    measurePairing μ Φ₁ Φ₂ = (∫ᵛ x, ψ 0 x ∂•μ) 0 + (∫ᵛ x, ψ 1 x ∂•μ) 1 := by
      rw [hψ0, hψ1]; rfl
    _ = ∑ i, (∫ᵛ x, fld Φ₁ Φ₂ x ∂[B i; μ]) := by
      rw [Fin.sum_univ_two, hcoord, hcoord]
    _ = ∫ᵛ x, fld Φ₁ Φ₂ x ∂[innerSL ℝ; μ] := by
      rw [← hB, VectorMeasure.integral_finsetSum_cbm hφ]

/-- A vector measure is bounded on continuous fields by the sup norm times the mass. -/
theorem abs_measurePairing_le (μ : VectorMeasure (ℝ × ℝ) Plane)
    [IsFiniteMeasure μ.variation] {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Φ₁)
    (k₁ : HasCompactSupport Φ₁) (c₂ : Continuous Φ₂) (k₂ : HasCompactSupport Φ₂) {C : ℝ}
    (hC : ∀ x, Φ₁ x ^ 2 + Φ₂ x ^ 2 ≤ C ^ 2) (hC0 : 0 ≤ C) :
    |measurePairing μ Φ₁ Φ₂| ≤ C * (μ.variation univ).toReal := by
  rw [measurePairing_eq_integral μ c₁ k₁ c₂ k₂, ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂μ.variation, ‖fld Φ₁ Φ₂ x‖ ≤ C := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h : ‖fld Φ₁ Φ₂ x‖ ^ 2 ≤ C ^ 2 := by rw [norm_fld_sq]; exact hC x
    exact (abs_norm _).symm.le.trans (abs_le_of_sq_le_sq h hC0)
  have := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)) (f := fld Φ₁ Φ₂) hb
  refine this.trans ?_
  have h1 : ‖(innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)‖ ≤ 1 := (norm_innerSL_le ℝ)
  calc C * ‖(innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)‖ * μ.variation.real univ
      ≤ C * 1 * μ.variation.real univ := by gcongr
    _ = C * (μ.variation univ).toReal := by simp [Measure.real]

/-! ### The mass of a representing measure bounds `|TD²ψ|(Ω)` -/

theorem TD2Variation_le_of_represents {ψ : ℝ × ℝ → ℝ} {μ : VectorMeasure (ℝ × ℝ) Plane}
    (hμ : RepresentsTD2 Ω ψ μ) : TD2Variation Ω ψ ≤ μ.variation univ := by
  haveI : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  unfold TD2Variation
  refine iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
    iSup_le fun hn => ?_
  rw [hμ.2.2 Φ₁ Φ₂ h1 h2, ENNReal.ofReal_le_iff_le_toReal hμ.1.ne]
  have := abs_measurePairing_le μ h1.1.continuous h1.2.1 h2.1.continuous h2.2.1
    (C := 1) (by simpa using hn) zero_le_one
  simpa using (le_abs_self _).trans this

/-! ### Uniqueness of the representing measure -/

/-- A compact subset of an open set of the plane has a smooth cutoff supported in the open set:
the library's `exists_contDiff_cutoff`, carried to `ℝ × ℝ` by `toPlane`. -/
theorem compact_cutoff {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) := by
  let e := Coerc.toPlaneCE
  obtain ⟨f, hf, hfc, hfs, hfb, hfK⟩ := AnalysisBase.FunctionalAnalysis.exists_contDiff_cutoff
    (hK.image e.continuous) (e.toHomeomorph.isOpenMap U hU) (image_mono hKU)
  refine ⟨f ∘ e, hf.comp e.contDiff, hfc.comp_homeomorph e.toHomeomorph, fun x hx => ?_,
    fun x => hfb (e x), fun x hx => hfK (e x) (mem_image_of_mem e hx)⟩
  obtain ⟨y, hy, hyx⟩ := hfs (tsupport_comp_subset_preimage f e.continuous hx)
  exact e.injective hyx ▸ hy

/-- A finite vector measure without mass outside the open set `Ω`, which integrates every
`C_c^∞(Ω)` function to `0`, is `0`: the library's `measure_eq_zero_of_test`, carried to `ℝ × ℝ`
by `toPlane`. -/
theorem measure_eq_zero_of_test (hΩ : IsOpen Ω) (μ : VectorMeasure (ℝ × ℝ) Plane)
    [IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
    (htest : ∀ φ, IsTestFn Ω φ → (∫ᵛ x, φ x ∂•μ) = 0) : μ = 0 := by
  let e := Coerc.toPlaneCE
  let m : ℝ × ℝ ≃ᵐ Plane := e.toHomeomorph.toMeasurableEquiv
  have hpre : ∀ A : Set (ℝ × ℝ), m ⁻¹' (e.symm ⁻¹' A) = A := fun A => by
    ext x
    exact iff_of_eq (congrArg (· ∈ A) (e.symm_apply_apply x))
  have hΩ' : IsOpen (e.symm ⁻¹' Ω) := hΩ.preimage e.symm.continuous
  haveI : IsFiniteMeasure (μ.map m).variation :=
    isFiniteMeasure_of_le (μ.variation.map m) VectorMeasure.variation_map_le
  have hzero : μ.map m = 0 := by
    refine AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test hΩ' (μ.map m)
      (le_antisymm ?_ zero_le) fun φ hφ hφc hφs => ?_
    · refine (VectorMeasure.variation_map_le _).trans ?_
      rw [Measure.map_apply m.measurable hΩ'.measurableSet.compl, preimage_compl, hpre, hsupp]
    · rw [VectorMeasure.integral_map_equiv m φ]
      refine htest (φ ∘ e) ⟨hφ.comp e.contDiff, hφc.comp_homeomorph e.toHomeomorph, fun x hx => ?_⟩
      have hx' : e.symm (e x) ∈ Ω := hφs (tsupport_comp_subset_preimage φ e.continuous hx)
      rwa [e.symm_apply_apply] at hx'
  ext A hA : 1
  have h := congrArg (fun ν : VectorMeasure Plane Plane => ν (e.symm ⁻¹' A)) hzero
  simp only [VectorMeasure.map_apply μ m.measurable (e.symm.continuous.measurable hA), hpre] at h
  exact h

/-- The measure representing `TD²ψ` is unique. -/
theorem represents_unique (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} {μ ν : VectorMeasure (ℝ × ℝ) Plane}
    (hμ : RepresentsTD2 Ω ψ μ) (hν : RepresentsTD2 Ω ψ ν) : μ = ν := by
  haveI : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  haveI : IsFiniteMeasure ν.variation := ⟨hν.1⟩
  haveI : IsFiniteMeasure (μ - ν).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hsupp : (μ - ν).variation Ωᶜ = 0 := by
    apply le_antisymm _ zero_le
    calc
      (μ - ν).variation Ωᶜ ≤ (μ.variation + ν.variation) Ωᶜ :=
        VectorMeasure.variation_sub_le Ωᶜ
      _ = 0 := by simp [hμ.2.1, hν.2.1]
  apply sub_eq_zero.mp
  apply measure_eq_zero_of_test hΩ (μ - ν) hsupp
  intro φ hφ
  have hiμ : μ.Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hiν : ν.Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  rw [VectorMeasure.integral_sub_vectorMeasure hiμ hiν]
  apply sub_eq_zero.mpr
  have hz : (∫ᵛ x, (fun _ : ℝ × ℝ => (0 : ℝ)) x ∂•μ) = 0 := by simp
  have hz' : (∫ᵛ x, (fun _ : ℝ × ℝ => (0 : ℝ)) x ∂•ν) = 0 := by simp
  have e0 := (hμ.2.2 φ (fun _ => 0) hφ isTestFn_zero).symm.trans
    (hν.2.2 φ (fun _ => 0) hφ isTestFn_zero)
  have e1 := (hμ.2.2 (fun _ => 0) φ isTestFn_zero hφ).symm.trans
    (hν.2.2 (fun _ => 0) φ isTestFn_zero hφ)
  unfold measurePairing at e0 e1
  rw [hz, hz'] at e0 e1
  simp only [PiLp.zero_apply, add_zero, zero_add] at e0 e1
  ext i
  fin_cases i
  · exact e0
  · exact e1

/-! ### Existence: Hahn–Banach and the vector Riesz theorem -/

/-- The test fields, as a subspace of the bounded continuous fields of the plane. -/
def testFields (Ω : Set (ℝ × ℝ)) : Submodule ℝ ((ℝ × ℝ) →ᵇ Plane) where
  carrier := {f | IsTestFn Ω (fun p => f p 0) ∧ IsTestFn Ω (fun p => f p 1)}
  zero_mem' := ⟨isTestFn_zero, isTestFn_zero⟩
  add_mem' := fun {f g} hf hg => ⟨isTestFn_add hf.1 hg.1, isTestFn_add hf.2 hg.2⟩
  smul_mem' := fun c f hf => ⟨isTestFn_const_mul hf.1 c, isTestFn_const_mul hf.2 c⟩

variable {ψ : ℝ × ℝ → ℝ}

/-- The pairing `⟨TD²ψ, ·⟩` as a linear functional on the test fields. -/
def pairingLin (hψ : IntegrableOn ψ Ω) : testFields Ω →ₗ[ℝ] ℝ where
  toFun f := TD2Pairing Ω ψ (fun p => (f : (ℝ × ℝ) →ᵇ Plane) p 0)
    (fun p => (f : (ℝ × ℝ) →ᵇ Plane) p 1)
  map_add' f g := TD2Pairing_add hψ f.2.1 f.2.2 g.2.1 g.2.2
  map_smul' c f := TD2Pairing_cmul f.2.1 f.2.2 c

theorem pairingLin_le_one (hψ : IntegrableOn ψ Ω) (hfin : TD2Variation Ω ψ < ⊤)
    (f : testFields Ω) (hf : ‖f‖ ≤ 1) : pairingLin hψ f ≤ (TD2Variation Ω ψ).toReal := by
  have hn : ∀ p, (f.1 p 0) ^ 2 + (f.1 p 1) ^ 2 ≤ 1 := fun p => by
    have h1 : ‖f.1 p‖ ≤ 1 := (f.1.norm_coe_le_norm p).trans hf
    have h2 : ‖f.1 p‖ ^ 2 = (f.1 p 0) ^ 2 + (f.1 p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [← h2]
    exact pow_le_one₀ (norm_nonneg _) h1
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne]
  exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le f.2.1 (le_iSup_of_le f.2.2
    (le_iSup_of_le hn le_rfl))))

theorem pairingLin_bound (hψ : IntegrableOn ψ Ω) (hfin : TD2Variation Ω ψ < ⊤)
    (f : testFields Ω) : ‖pairingLin hψ f‖ ≤ (TD2Variation Ω ψ).toReal * ‖f‖ := by
  have h := LinearMap.bound_of_ball_bound' (E := testFields Ω) (𝕜 := ℝ) (r := 1) one_pos
    (TD2Variation Ω ψ).toReal (pairingLin hψ)
    (fun g hg => by
      have hg' : ‖g‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, pairingLin_le_one hψ hfin g hg'⟩
      have hneg := pairingLin_le_one hψ hfin (-g) (by simpa only [norm_neg] using hg')
      rw [map_neg] at hneg
      linarith) f
  simpa only [div_one] using h

theorem exists_extension (hψ : IntegrableOn ψ Ω) (hfin : TD2Variation Ω ψ < ⊤) :
    ∃ L : ((ℝ × ℝ) →ᵇ Plane) →L[ℝ] ℝ, ‖L‖ ≤ (TD2Variation Ω ψ).toReal ∧
      ∀ f : testFields Ω, L f = pairingLin hψ f := by
  let F : testFields Ω →L[ℝ] ℝ := LinearMap.mkContinuous (pairingLin hψ)
    (TD2Variation Ω ψ).toReal (pairingLin_bound hψ hfin)
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq (testFields Ω) F
  refine ⟨L, ?_, hL⟩
  rw [hn]
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- The bounded continuous field `x ↦ Φ x • eᵢ` of a compactly supported continuous `Φ`. -/
def fieldBCF {Φ : ℝ × ℝ → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ) (i : Fin 2) :
    (ℝ × ℝ) →ᵇ Plane :=
  (⟨⟨fun x => Φ x • EuclideanSpace.single i (1 : ℝ), c.smul continuous_const⟩,
    k.smul_right⟩ : C_c(ℝ × ℝ, Plane)).toBoundedContinuousFunction

/-- A compactly supported continuous function, as a bounded continuous function. -/
def scalarBCF {Φ : ℝ × ℝ → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ) : (ℝ × ℝ) →ᵇ ℝ :=
  (⟨⟨Φ, c⟩, k⟩ : C_c(ℝ × ℝ, ℝ)).toBoundedContinuousFunction

theorem fieldBCF_apply {Φ : ℝ × ℝ → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ) (i : Fin 2)
    (x : ℝ × ℝ) : fieldBCF c k i x = Φ x • EuclideanSpace.single i (1 : ℝ) := rfl

theorem scalarBCF_apply {Φ : ℝ × ℝ → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ)
    (x : ℝ × ℝ) : scalarBCF c k x = Φ x := rfl

/-- **Existence of the representing measure.** If `|TD²ψ|(Ω) < ∞` there is a finite vector
measure representing `TD²ψ`, of total variation at most `|TD²ψ|(Ω)`. -/
theorem exists_represents (hΩ : IsOpen Ω) (hψ : IntegrableOn ψ Ω)
    (hfin : TD2Variation Ω ψ < ⊤) :
    ∃ μ, RepresentsTD2 Ω ψ μ ∧ μ.variation univ ≤ TD2Variation Ω ψ := by
  obtain ⟨L, hL, hrep⟩ := exists_extension hψ hfin
  obtain ⟨D, hD, hDrep⟩ := vector_riesz_plane L ENNReal.toReal_nonneg hL
  rw [ENNReal.ofReal_toReal hfin.ne] at hD
  haveI : IsFiniteMeasure D.variation := ⟨hD.trans_lt hfin⟩
  have hcoord : ∀ (i : Fin 2) (Φ : ℝ × ℝ → ℝ) (hΦ : IsTestFn Ω Φ),
      (∫ᵛ x, Φ x ∂•D) i = L (fieldBCF hΦ.1.continuous hΦ.2.1 i) := fun i Φ hΦ =>
    hDrep (scalarBCF hΦ.1.continuous hΦ.2.1) (fieldBCF hΦ.1.continuous hΦ.2.1 i) i
      (hΦ.2.1.smul_right) (fun x => rfl)
  have e0 : ∀ Φ, IsTestFn Ω Φ → (∫ᵛ x, Φ x ∂•D) 0 = TD2Pairing Ω ψ Φ (fun _ => 0) := by
    intro Φ hΦ
    have h0 : (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 0) p 0) = Φ := by
      funext p; simp [fieldBCF_apply, PiLp.single_apply]
    have h1 : (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 0) p 1) = fun _ => 0 := by
      funext p; simp [fieldBCF_apply, PiLp.single_apply]
    have hmem : fieldBCF hΦ.1.continuous hΦ.2.1 0 ∈ testFields Ω :=
      ⟨by rw [h0]; exact hΦ, by rw [h1]; exact isTestFn_zero⟩
    rw [hcoord 0 Φ hΦ, hrep ⟨_, hmem⟩]
    change TD2Pairing Ω ψ (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 0) p 0)
      (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 0) p 1) = _
    rw [h0, h1]
  have e1 : ∀ Φ, IsTestFn Ω Φ → (∫ᵛ x, Φ x ∂•D) 1 = TD2Pairing Ω ψ (fun _ => 0) Φ := by
    intro Φ hΦ
    have h0 : (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 1) p 0) = fun _ => 0 := by
      funext p; simp [fieldBCF_apply, PiLp.single_apply]
    have h1 : (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 1) p 1) = Φ := by
      funext p; simp [fieldBCF_apply, PiLp.single_apply]
    have hmem : fieldBCF hΦ.1.continuous hΦ.2.1 1 ∈ testFields Ω :=
      ⟨by rw [h0]; exact isTestFn_zero, by rw [h1]; exact hΦ⟩
    rw [hcoord 1 Φ hΦ, hrep ⟨_, hmem⟩]
    change TD2Pairing Ω ψ (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 1) p 0)
      (fun p => (fieldBCF hΦ.1.continuous hΦ.2.1 1) p 1) = _
    rw [h0, h1]
  have hres : ∀ Φ, IsTestFn Ω Φ → (∫ᵛ x, Φ x ∂•(D.restrict Ω)) = ∫ᵛ x, Φ x ∂•D :=
    fun Φ hΦ => VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      hΩ.measurableSet (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hΦ.2.2 h))
  have hmass : (D.restrict Ω).variation univ ≤ D.variation univ := by
    rw [VectorMeasure.variation_restrict hΩ.measurableSet, Measure.restrict_apply_univ]
    exact measure_mono (subset_univ Ω)
  refine ⟨D.restrict Ω, ⟨hmass.trans_lt (hD.trans_lt hfin), ?_, ?_⟩, hmass.trans hD⟩
  · rw [VectorMeasure.variation_restrict hΩ.measurableSet,
      Measure.restrict_apply hΩ.measurableSet.compl]
    simp
  · intro Φ₁ Φ₂ h1 h2
    unfold measurePairing
    rw [hres Φ₁ h1, hres Φ₂ h2, e0 Φ₁ h1, e1 Φ₂ h2]
    have := TD2Pairing_add hψ h1 isTestFn_zero isTestFn_zero h2
    simpa using this

/-! ### The Riesz representation of `TD²ψ` -/

theorem represents_variation_eq (hΩ : IsOpen Ω) (hψ : IntegrableOn ψ Ω)
    {μ : VectorMeasure (ℝ × ℝ) Plane} (hμ : RepresentsTD2 Ω ψ μ) :
    μ.variation univ = TD2Variation Ω ψ := by
  refine le_antisymm ?_ (TD2Variation_le_of_represents hμ)
  have hfin : TD2Variation Ω ψ < ⊤ := (TD2Variation_le_of_represents hμ).trans_lt hμ.1
  obtain ⟨ν, hν, hνle⟩ := exists_represents hΩ hψ hfin
  rw [represents_unique hΩ hμ hν]
  exact hνle

end Relaxed

end CrowdCollision
