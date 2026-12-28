/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevTimeTrace
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# The lateral trace of `HasBoxBV` is the Sobolev trace of the slices

If `u` satisfies `HasBoxBV` with gradient `g` and both lie in `L^s(Q_T)`, `1 ≤ s < ∞` (always true
for `s = 1`), then the pair `(u, g)` is an element of `L^s(0,T; W^{1,s}(Ω))`
(`BoxCylW1p a b T s`) and the lateral witness `uLat` is the lateral trace `cylTrace` of that
element, `dt ⊗ σ`-almost everywhere.

* `boxBV_integral_lateral_normal`: the integral against `φ νᵢ` over the lateral boundary is the
  difference of the integrals over the two faces `{xᵢ = bᵢ}`, `{xᵢ = aᵢ}`.
* `cylTrace_green`: **Green's formula for the Sobolev trace of the cylinder**,
  `∫∫ (v ∂ᵢφ + ∂ᵢv φ) = ∫ tr v φ d(dt⊗σ_{xᵢ=bᵢ}) - ∫ tr v φ d(dt⊗σ_{xᵢ=aᵢ})`, for
  `v ∈ L^s(0,T; W^{1,s}(Ω))` and `φ` of class `C¹`.
* `HasBoxBV.exists_cylW1p`: the element `(u, g)` of `BoxCylW1p a b T s`.
* `HasBoxBV.uLat_ae_eq_cylTrace`: `uLat = cylTrace (u, g)` almost everywhere.
* `HasBoxBV.uLat_ae_eq_cylTrace_one`: for `s = 1` no extra hypothesis is needed.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

set_option linter.unusedSectionVars false

section Normal

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- On the lateral face `{xⱼ = bⱼ}` (`upper`) or `{xⱼ = aⱼ}`, the `i`-th component of the normal is
`±δᵢⱼ`, almost everywhere. -/
theorem boxBV_normal_ae_face (hab : ∀ i, a i < b i) (i j : Fin (n + 1)) (upper : Bool) :
    ∀ᵐ z ∂boxLateralFaceMeasure a b T j upper,
      boxNormal a b z.2 i = if i = j then (if upper then 1 else -1) else 0 := by
  have hs : MeasurableSet {z : ℝ × (Fin (n + 1) → ℝ) |
      boxNormal a b z.2 i = if i = j then (if upper then 1 else -1) else 0} :=
    measurableSet_eq_fun ((measurable_boxNormal a b i).comp measurable_snd) measurable_const
  unfold boxLateralFaceMeasure
  refine (Measure.ae_prod_mem_iff_ae_ae_mem (μ := volume.restrict (Ioo 0 T))
    (ν := faceMeasure a b j (if upper then b j else a j)) hs).2
    (Eventually.of_forall fun t => ?_)
  cases upper
  · filter_upwards [boxNormal_ae_lower a b hab j] with x hx
    exact hx i
  · filter_upwards [boxNormal_ae_upper a b hab j] with x hx
    exact hx i

/-- **The integral against `φ νᵢ` over the lateral boundary** is the difference of the integrals
over the two faces orthogonal to `eᵢ`. -/
theorem boxBV_integral_lateral_normal (hab : ∀ i, a i < b i) {F φ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hF : Integrable F (boxLateralMeasure a b T)) (hφ : Continuous φ) (i : Fin (n + 1)) :
    ∫ z, F z * (φ z * boxNormal a b z.2 i) ∂boxLateralMeasure a b T =
      (∫ z, F z * φ z ∂boxLateralFaceMeasure a b T i true) -
        ∫ z, F z * φ z ∂boxLateralFaceMeasure a b T i false := by
  have hle : a ≤ b := fun j => (hab j).le
  have hw : Integrable (fun z => F z * (φ z * boxNormal a b z.2 i)) (boxLateralMeasure a b T) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hφ.continuousOn
    refine hF.mul_bdd (hφ.aestronglyMeasurable.mul
      ((measurable_boxNormal a b i).comp measurable_snd).aestronglyMeasurable) (c := C) ?_
    filter_upwards [boxLateralMeasure_ae_mem a b T hle] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ z| * |boxNormal a b z.2 i| ≤ C * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hC z hz) (abs_boxNormal_le hab z.2 i)
            (abs_nonneg _) ((norm_nonneg _).trans (hC z hz))
      _ = C := mul_one C
  rw [boxLateralMeasure_eq_sum] at hw ⊢
  have hws := integrable_finsetSum_measure.1 hw
  rw [integral_finsetSum_measure hws]
  have hterm : ∀ j : Fin (n + 1),
      ∫ z, F z * (φ z * boxNormal a b z.2 i)
          ∂(boxLateralFaceMeasure a b T j false + boxLateralFaceMeasure a b T j true) =
        if j = i then (∫ z, F z * φ z ∂boxLateralFaceMeasure a b T i true) -
          ∫ z, F z * φ z ∂boxLateralFaceMeasure a b T i false else 0 := by
    intro j
    obtain ⟨hl, hu⟩ := integrable_add_measure.1 (hws j (Finset.mem_univ j))
    rw [integral_add_measure hl hu]
    have eL : ∫ z, F z * (φ z * boxNormal a b z.2 i) ∂boxLateralFaceMeasure a b T j false =
        ∫ z, F z * (φ z * (if i = j then -1 else 0)) ∂boxLateralFaceMeasure a b T j false :=
      integral_congr_ae ((boxBV_normal_ae_face hab i j false).mono fun z hz => by
        simp only [hz]; simp)
    have eU : ∫ z, F z * (φ z * boxNormal a b z.2 i) ∂boxLateralFaceMeasure a b T j true =
        ∫ z, F z * (φ z * (if i = j then 1 else 0)) ∂boxLateralFaceMeasure a b T j true :=
      integral_congr_ae ((boxBV_normal_ae_face hab i j true).mono fun z hz => by
        simp only [hz]; simp)
    rw [eL, eU]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      have : ∀ (μ : Measure (ℝ × (Fin (n + 1) → ℝ))) (c : ℝ),
          ∫ z, F z * (φ z * c) ∂μ = c * ∫ z, F z * φ z ∂μ := fun μ c => by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
      rw [this, this]; ring
    · have hij : i ≠ j := fun h => hj h.symm
      simp [hj, hij]
  simp_rw [hterm]
  simp

end Normal

section Green

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- **Green's formula for the Sobolev trace of the cylinder.** For `v ∈ L^s(0,T; W^{1,s}(Ω))`,
`1 ≤ s < ∞`, and `φ` of class `C¹` on `ℝ × ℝⁿ⁺¹`:
`∫∫ (v ∂ᵢφ + ∂ᵢv φ) = ∫ tr v φ d(dt ⊗ σ_{xᵢ = bᵢ}) - ∫ tr v φ d(dt ⊗ σ_{xᵢ = aᵢ})`. -/
theorem cylTrace_green (hlt : ∀ i, a i < b i) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (v : BoxCylW1p a b T s) {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin (n + 1)) :
    (∫ z, cylValue v z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T) +
        (∫ z, cylGradient i v z * φ z ∂boxCylinderMeasure a b T) =
      (∫ z, cylTrace hlt T hs_top v z * φ z ∂boxLateralFaceMeasure a b T i true) -
        ∫ z, cylTrace hlt T hs_top v z * φ z ∂boxLateralFaceMeasure a b T i false := by
  have hle : a ≤ b := fun j => (hlt j).le
  have hφc : Continuous φ := hφ.continuous
  have hdφc : Continuous (fun z => fderiv ℝ φ z (0, Pi.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm1 : MemLp φ ⊤ (boxCylinderMeasure a b T) := memLp_cyl_of_continuous hφc
  have hm2 : MemLp (fun z => fderiv ℝ φ z (0, Pi.single i 1)) ⊤ (boxCylinderMeasure a b T) :=
    memLp_cyl_of_continuous hdφc
  have hm3 : MemLp (fun z => φ z * boxNormal a b z.2 i) ⊤ (boxLateralMeasure a b T) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hφc.continuousOn
    refine MemLp.of_bound (hφc.aestronglyMeasurable.mul
      ((measurable_boxNormal a b i).comp measurable_snd).aestronglyMeasurable) C ?_
    filter_upwards [boxLateralMeasure_ae_mem a b T hle] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ z| * |boxNormal a b z.2 i| ≤ C * 1 :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hC z hz) (abs_boxNormal_le hlt z.2 i)
            (abs_nonneg _) ((norm_nonneg _).trans (hC z hz))
      _ = C := mul_one C
  let Λ₁ : BoxCylW1p a b T s →L[ℝ] ℝ :=
    (lpPairingTop (boxCylinderMeasure a b T) hm2).comp cylValue +
      (lpPairingTop (boxCylinderMeasure a b T) hm1).comp (cylGradient i)
  let Λ₂ : BoxCylW1p a b T s →L[ℝ] ℝ :=
    (lpPairingTop (boxLateralMeasure a b T) hm3).comp (cylTrace hlt T hs_top)
  have hΛ₁ : ∀ w, Λ₁ w = (∫ z, cylValue w z * fderiv ℝ φ z (0, Pi.single i 1)
      ∂boxCylinderMeasure a b T) + ∫ z, cylGradient i w z * φ z ∂boxCylinderMeasure a b T := by
    intro w
    simp only [Λ₁, add_apply, ContinuousLinearMap.comp_apply,
      lpPairingTop_apply]
  have hΛ₂ : ∀ w, Λ₂ w = ∫ z, cylTrace hlt T hs_top w z * (φ z * boxNormal a b z.2 i)
      ∂boxLateralMeasure a b T := by
    intro w
    simp only [Λ₂, ContinuousLinearMap.comp_apply, lpPairingTop_apply]
  have hint : ∀ w : BoxCylW1p a b T s,
      Integrable (⇑(cylTrace hlt T hs_top w)) (boxLateralMeasure a b T) := fun w =>
    (Lp.memLp _).integrable Fact.out
  have hfaces : ∀ w, Λ₂ w = (∫ z, cylTrace hlt T hs_top w z * φ z
        ∂boxLateralFaceMeasure a b T i true) -
      ∫ z, cylTrace hlt T hs_top w z * φ z ∂boxLateralFaceMeasure a b T i false := by
    intro w
    rw [hΛ₂, boxBV_integral_lateral_normal hlt (hint w) hφc i]
  rw [← hΛ₁, ← hfaces]
  refine (denseRange_smoothToCyl hs_top).induction_on v
    (isClosed_eq Λ₁.continuous Λ₂.continuous) fun ψ => ?_
  have hψ : ContDiff ℝ 1 ψ.1 := (contDiff_smoothSubCyl ψ).of_le (by simp)
  have hψc : Continuous ψ.1 := hψ.continuous
  have hdψc : Continuous (fun z => fderiv ℝ ψ.1 z (spatialDir i)) :=
    continuous_partial_cyl (contDiff_smoothSubCyl ψ) i
  rw [hΛ₁, hΛ₂, cylTrace_smooth]
  have e1 : ∫ z, cylValue (smoothToCyl a b T s ψ) z * fderiv ℝ φ z (0, Pi.single i 1)
        ∂boxCylinderMeasure a b T =
      ∫ z, ψ.1 z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T :=
    integral_congr_ae ((cylValue_cylOfSmooth (a := a) (b := b) (T := T) s ψ).mono
      fun z hz => by simp [smoothToCyl, hz])
  have e2 : ∫ z, cylGradient i (smoothToCyl a b T s ψ) z * φ z ∂boxCylinderMeasure a b T =
      ∫ z, fderiv ℝ ψ.1 z (spatialDir i) * φ z ∂boxCylinderMeasure a b T :=
    integral_congr_ae ((cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s ψ i).mono
      fun z hz => by simp [smoothToCyl, hz])
  have e3 : ∫ z, lateralSmooth hlt T s ψ z * (φ z * boxNormal a b z.2 i)
        ∂boxLateralMeasure a b T =
      ∫ z, ψ.1 z * (φ z * boxNormal a b z.2 i) ∂boxLateralMeasure a b T :=
    integral_congr_ae ((lateralSmooth_apply hlt T s ψ).mono fun z hz => by simp [hz])
  have hψint : Integrable ψ.1 (boxLateralMeasure a b T) :=
    (memLp_lateral_of_continuous hle hψc (s := 1)).integrable le_rfl
  rw [e1, e2, e3, boxBV_integral_lateral_normal hlt hψint hφc i]
  have hg := boxCylinder_space_green_lateral (a := a) (b := b) (T := T) hlt (hψ.mul hφ) i
  have hmul : ∀ z, fderiv ℝ (fun y => ψ.1 y * φ y) z (0, Pi.single i 1) =
      ψ.1 z * fderiv ℝ φ z (0, Pi.single i 1) + φ z * fderiv ℝ ψ.1 z (0, Pi.single i 1) := by
    intro z
    rw [fderiv_fun_mul (hψ.differentiable one_ne_zero z) (hφ.differentiable one_ne_zero z)]
    simp
  simp_rw [hmul] at hg
  have i1 : Integrable (fun z => ψ.1 z * fderiv ℝ φ z (0, Pi.single i 1))
      (boxCylinderMeasure a b T) := boxBV_integrable_cylinder_of_continuousOn a b T
    (hψc.mul hdφc).continuousOn
  have i2 : Integrable (fun z => φ z * fderiv ℝ ψ.1 z (0, Pi.single i 1))
      (boxCylinderMeasure a b T) := boxBV_integrable_cylinder_of_continuousOn a b T
    (hφc.mul hdψc).continuousOn
  rw [integral_add i1 i2] at hg
  have : ∀ z, φ z * fderiv ℝ ψ.1 z (0, Pi.single i 1) =
      fderiv ℝ ψ.1 z (spatialDir i) * φ z := fun z => by simp only [spatialDir]; ring
  simp_rw [this] at hg
  rw [hg]

end Green

section Identify

/-- Lebesgue measure on `ℝ × (Fin N → ℝ)` is an additive Haar measure (as a product). -/
local instance boxBV_isAddHaarMeasure_volume_prod' (N : ℕ) :
    (volume : Measure (ℝ × (Fin N → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ} {u : ℝ × (Fin (n + 1) → ℝ) → ℝ}
  {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {u0 uEnd : (Fin (n + 1) → ℝ) → ℝ} {uLat : ℝ × (Fin (n + 1) → ℝ) → ℝ}

/-- **A function of `HasBoxBV` with `u`, `g ∈ L^s` is an element of `L^s(0,T; W^{1,s}(Ω))`.** The
spatial weak derivative is tested against smooth functions with compact support in the open
cylinder, which vanish on the lateral boundary. -/
theorem HasBoxBV.exists_cylW1p (h : HasBoxBV a b T u g τ u0 uEnd uLat) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hu : MemLp u s (boxCylinderMeasure a b T))
    (hg : ∀ i, MemLp (fun z => g z i) s (boxCylinderMeasure a b T)) :
    ∃ w : BoxCylW1p a b T s, ⇑(cylValue w) =ᵐ[boxCylinderMeasure a b T] u ∧
      ∀ i, ⇑(cylGradient i w) =ᵐ[boxCylinderMeasure a b T] fun z => g z i := by
  have hweak : ∀ i, HasWeakDerivOn (volume : Measure (ℝ × (Fin (n + 1) → ℝ)))
      (boxCylinder a b T) (spatialDir i) u (fun z => g z i) := by
    intro i ψ hψ hc hs
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have := h.space_weak hψ1 i (boxBV_test_lateral_zero hs i)
    change ∫ z, g z i * ψ z ∂boxCylinderMeasure a b T =
      -∫ z, u z * fderiv ℝ ψ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T
    rw [this]; simp
  refine ⟨⟨(hu.toLp u, fun i => (hg i).toLp _), (mem_cylSpatialGraph_iff _).2 fun i => ?_⟩,
    MemLp.coeFn_toLp hu, fun i => MemLp.coeFn_toLp (hg i)⟩
  exact (hweak i).congr_ae (MemLp.coeFn_toLp hu).symm (MemLp.coeFn_toLp (hg i)).symm

/-- **The lateral witness is the Sobolev trace of the slices.** If `u` and its spatial gradient
`g` of a `HasBoxBV` function are in `L^s(Q_T)`, `1 ≤ s < ∞`, then `uLat` is the lateral trace
`cylTrace` of the element `(u, g)` of `L^s(0,T; W^{1,s}(Ω))`, `dt ⊗ σ`-almost everywhere. -/
theorem HasBoxBV.uLat_ae_eq_cylTrace (hlt : ∀ i, a i < b i)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (hu : MemLp u s (boxCylinderMeasure a b T))
    (hg : ∀ i, MemLp (fun z => g z i) s (boxCylinderMeasure a b T)) :
    ∃ w : BoxCylW1p a b T s, ⇑(cylValue w) =ᵐ[boxCylinderMeasure a b T] u ∧
      (∀ i, ⇑(cylGradient i w) =ᵐ[boxCylinderMeasure a b T] fun z => g z i) ∧
      uLat =ᵐ[boxLateralMeasure a b T] ⇑(cylTrace hlt T hs_top w) := by
  obtain ⟨w, hwu, hwg⟩ := h.exists_cylW1p hu hg
  refine ⟨w, hwu, hwg, ?_⟩
  have h' : HasBoxBV a b T u g τ u0 uEnd ⇑(cylTrace hlt T hs_top w) :=
    { h with
      integrable_uLat := (Lp.memLp _).integrable Fact.out
      green_space := fun φ hφ i => by
        have key := cylTrace_green hlt hs_top w hφ i
        have e1 : ∫ z, cylValue w z * fderiv ℝ φ z (0, Pi.single i 1)
              ∂boxCylinderMeasure a b T =
            ∫ z, u z * fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T :=
          integral_congr_ae (hwu.mono fun z hz => by simp [hz])
        have e2 : ∫ z, cylGradient i w z * φ z ∂boxCylinderMeasure a b T =
            ∫ z, g z i * φ z ∂boxCylinderMeasure a b T :=
          integral_congr_ae ((hwg i).mono fun z hz => by simp [hz])
        have i1 := h.integrable_u_mul_fderiv hφ (0, Pi.single i 1)
        have i2 := boxBV_integrable_mul_continuous a b T (h.integrable_g i) hφ.continuous
        rw [integral_add i1 i2, ← e1, ← e2]
        exact key }
  exact h.lateralTrace_unique hlt h'

/-- **The lateral witness is the `L¹` Sobolev trace.** No further hypothesis is needed for
`s = 1`: `u ∈ L¹(Q_T)` and `g ∈ L¹(Q_T)` always. -/
theorem HasBoxBV.uLat_ae_eq_cylTrace_one (hlt : ∀ i, a i < b i)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    ∃ w : BoxCylW1p a b T 1, ⇑(cylValue w) =ᵐ[boxCylinderMeasure a b T] u ∧
      (∀ i, ⇑(cylGradient i w) =ᵐ[boxCylinderMeasure a b T] fun z => g z i) ∧
      uLat =ᵐ[boxLateralMeasure a b T] ⇑(cylTrace hlt T ENNReal.one_ne_top w) :=
  h.uLat_ae_eq_cylTrace hlt ENNReal.one_ne_top (memLp_one_iff_integrable.2 h.integrable_u)
    fun i => memLp_one_iff_integrable.2 (h.integrable_g i)

end Identify

end

end AnalysisBase.BoundedVariation
