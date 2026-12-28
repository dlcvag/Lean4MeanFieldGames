/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak
import AnalysisBase.Sobolev.OpenWeakBoxBridge

/-!
# Classical derivatives as weak derivatives on open sets and affine test pullbacks

This module develops integration-by-parts identities and test-function pullback rules for `C¹`
functions on an open subset `U` of a real normed or inner-product space `E`:

1. **Classical `C¹` functions on `U` have weak derivatives** (`hasWeakDirDerivOn_of_contDiffOn`,
   `boxHasWeakDerivOn_of_contDiffOn`), wrapping `OpenWeak.hasWeakDerivOn_of_contDiffOn` (which
   proves the full `HasWeakDerivOn` statement on `U`) and strengthening
   `BoxSobolev.hasWeakDerivOn_of_contDiff` from global `C^∞` regularity to `ContDiffOn ℝ 1 · U`.
2. **Bilinear and inner-product integration by parts on `U`**
   (`setIntegral_bilinear_fderiv_left_eq_neg_right_of_contDiffOn`,
   `setIntegral_inner_fderiv_left_eq_neg_right_of_contDiffOn`) for `X` of class `C¹` on `U` and a
   `C¹` field `Y` with compact support contained in `U`, together with explicit `IntegrableOn`
   lemmas for both sides.
3. **Gradient integration by parts on `U`** (`setIntegral_smul_gradient_eq_neg_of_contDiffOn`,
   `setIntegral_smul_gradient_eq_neg_of_isTestOn`) and `IntegrableOn` certificates.
4. **Vanishing integral of a derivative** (`integral_fderiv_eq_zero_of_hasCompactSupport`,
   `integral_gradient_eq_zero_of_hasCompactSupport`) for compactly supported `C¹` functions.
5. **Affine and dilation pullbacks of test functions** (`contDiff_comp_affineInv`,
   `hasCompactSupport_comp_affineInv`, `tsupport_comp_affineInv`, `isTestOn_comp_affineInv`,
   `fderiv_comp_affineInv`, `fderiv_eq_fderiv_comp_affineInv`,
   `gradient_eq_adjoint_gradient_comp_affineInv`, and the dilation specializations
   `isTestOn_comp_dilation`, `tsupport_comp_dilation`, `fderiv_comp_dilation`,
   `gradient_eq_smul_gradient_comp_dilation`).

Sources: L. C. Evans, *Partial Differential Equations* (2nd ed.), Section 5.2.1
(`evansPartialDifferentialEquations2010`); D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Section 7.3 (`GilTru`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open MeasureTheory Filter Set Topology ContinuousLinearMap InnerProductSpace

open scoped ENNReal ContDiff RealInnerProductSpace Gradient

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

/-! ### 0. Extension from compact support in an open set and gradient support -/

section Support

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function of class `Cⁿ` on an open set `U` whose `tsupport` is contained in `U` is
globally of class `Cⁿ` on `E`. -/
theorem contDiff_of_contDiffOn_of_tsupport_subset {n : WithTop ℕ∞} {U : Set E}
    (hU : IsOpen U) {φ : E → F} (hφ : ContDiffOn ℝ n φ U) (hφs : tsupport φ ⊆ U) :
    ContDiff ℝ n φ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt (hU.mem_nhds hx)
  · have hxt : x ∉ tsupport φ := fun h => hx (hφs h)
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hev

/-- The `tsupport` of `fderiv ℝ φ` is contained in `tsupport φ`. -/
theorem tsupport_fderiv_subset (φ : E → F) : tsupport (fderiv ℝ φ) ⊆ tsupport φ :=
  closure_minimal (support_fderiv_subset ℝ) (isClosed_tsupport φ)

/-- The `tsupport` of `fun x => fderiv ℝ φ x e` is contained in `tsupport φ`. -/
theorem tsupport_fderiv_apply_subset (φ : E → F) (e : E) :
    tsupport (fun x => fderiv ℝ φ x e) ⊆ tsupport φ := by
  refine closure_minimal (fun _ hx => ?_) (isClosed_tsupport φ)
  by_contra h0
  exact hx (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ h0, zero_apply])

end Support

section GradientSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Outside `tsupport φ`, the gradient `∇ φ` vanishes. -/
theorem gradient_eq_zero_of_notMem_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    ∇ φ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

/-- The `tsupport` of `∇ φ` is contained in `tsupport φ`. -/
theorem tsupport_gradient_subset (φ : E → ℝ) : tsupport (∇ φ) ⊆ tsupport φ := by
  refine closure_minimal (fun _ hx => ?_) (isClosed_tsupport φ)
  by_contra h0
  exact hx (gradient_eq_zero_of_notMem_tsupport h0)

/-- The gradient of a compactly supported function has compact support. -/
theorem hasCompactSupport_gradient {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (∇ φ) :=
  hφ.of_isClosed_subset (isClosed_tsupport (∇ φ)) (tsupport_gradient_subset φ)

end GradientSupport

/-! ### 1. Classical `C¹` functions on an open set have weak derivatives -/

section ClassicalWeak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A function `u : E → ℝ` of class `C¹` on an open set `U` has `fun x => fderiv ℝ u x e` as its
`OpenWeak.HasWeakDirDerivOn` directional weak derivative in every direction `e`. Thin wrapper around
`OpenWeak.hasWeakDerivOn_of_contDiffOn`. -/
theorem hasWeakDirDerivOn_of_contDiffOn {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (e : E) :
    HasWeakDirDerivOn μ U e u (fun x => fderiv ℝ u x e) :=
  (hasWeakDerivOn_of_contDiffOn hU hu).dir e

/-- A function `u : E → ℝ` of class `C¹` on an open set `U` satisfies `BoxSobolev.HasWeakDerivOn`
with classical directional derivative `fun x => fderiv ℝ u x e`, strengthening
`BoxSobolev.hasWeakDerivOn_of_contDiff` from global `C^∞` regularity to `ContDiffOn ℝ 1` on `U`. -/
theorem boxHasWeakDerivOn_of_contDiffOn {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (e : E) :
    BoxSobolev.HasWeakDerivOn μ U e u (fun x => fderiv ℝ u x e) :=
  (hasWeakDirDerivOn_of_contDiffOn hU hu e).hasWeakDerivOn

end ClassicalWeak

/-! ### 2. Integration by parts for bilinear pairings and vector fields on `U` -/

private lemma continuous_bilinear_of_tsupport_subset {E F G W : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : F →L[ℝ] G →L[ℝ] W) {U : Set E} (hU : IsOpen U) {f : E → F} {g : E → G}
    (hf : ContinuousOn f U) (hg : Continuous g) (hgs : tsupport g ⊆ U) :
    Continuous fun x => B (f x) (g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (B.continuous₂.continuousAt).comp_of_eq ((hf.continuousAt (hU.mem_nhds hx)).prodMk
      hg.continuousAt) rfl
  · have hxt : x ∉ tsupport g := fun h => hx (hgs h)
    have hev : (fun y => B (f y) (g y)) =ᶠ[𝓝 x] fun _ => (0 : W) := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hxt] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

private lemma hasCompactSupport_bilinear_of_tsupport_subset {E F G W : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : F →L[ℝ] G →L[ℝ] W) {f : E → F} {g : E → G} (hgc : HasCompactSupport g) :
    HasCompactSupport fun x => B (f x) (g x) :=
  hgc.mono' fun _ hx => subset_tsupport _ fun h0 => hx (by simp [h0])

private lemma integrable_bilinear_of_tsupport_subset {E F G W : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : F →L[ℝ] G →L[ℝ] W) {U : Set E} (hU : IsOpen U) {f : E → F} {g : E → G}
    (hf : ContinuousOn f U) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U) :
    Integrable (fun x => B (f x) (g x)) μ :=
  (continuous_bilinear_of_tsupport_subset B hU hf hg hgs).integrable_of_hasCompactSupport
    (hasCompactSupport_bilinear_of_tsupport_subset B hgc)

section BilinearIntegrable

variable {E F G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Integrability on `U` of `B (fderiv ℝ X x e) (Y x)` when `X` and `Y` are `C¹` on `U` and `Y`
has compact support in `U`. -/
theorem integrableOn_bilinear_fderiv_left_of_contDiffOn (B : F →L[ℝ] G →L[ℝ] W) {U : Set E}
    (hU : IsOpen U) {X : E → F} {Y : E → G} (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hYc : HasCompactSupport Y) (hYs : tsupport Y ⊆ U) (e : E) :
    IntegrableOn (fun x => B (fderiv ℝ X x e) (Y x)) U μ := by
  have hXg : ContinuousOn (fun x => fderiv ℝ X x e) U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact (integrable_bilinear_of_tsupport_subset B hU hXg
    (contDiff_of_contDiffOn_of_tsupport_subset hU hY hYs).continuous hYc hYs).integrableOn

/-- Integrability on `U` of `B (X x) (fderiv ℝ Y x e)` when `X` and `Y` are `C¹` on `U` and `Y`
has compact support in `U`. -/
theorem integrableOn_bilinear_fderiv_right_of_contDiffOn (B : F →L[ℝ] G →L[ℝ] W) {U : Set E}
    (hU : IsOpen U) {X : E → F} {Y : E → G} (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hYc : HasCompactSupport Y) (hYs : tsupport Y ⊆ U) (e : E) :
    IntegrableOn (fun x => B (X x) (fderiv ℝ Y x e)) U μ := by
  have hYg := contDiff_of_contDiffOn_of_tsupport_subset hU hY hYs
  have hY'cont : Continuous fun x => fderiv ℝ Y x e :=
    (hYg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (integrable_bilinear_of_tsupport_subset B hU hX.continuousOn hY'cont
    (hYc.fderiv_apply (𝕜 := ℝ) e) ((tsupport_fderiv_apply_subset Y e).trans hYs)).integrableOn

end BilinearIntegrable

section BilinearIBP

variable {E F G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Integration by parts on an open set for a continuous bilinear pairing**
(`evansPartialDifferentialEquations2010`, §5.2.1; `GilTru`, §7.3): for `X : E → F` of class `C¹`
on open `U` and `Y : E → G` of class `C¹` on `U` with compact support contained in `U`,
`∫ x in U, B (fderiv ℝ X x e) (Y x) ∂μ = -∫ x in U, B (X x) (fderiv ℝ Y x e) ∂μ`. -/
theorem setIntegral_bilinear_fderiv_left_eq_neg_right_of_contDiffOn (B : F →L[ℝ] G →L[ℝ] W)
    {U : Set E} (hU : IsOpen U) {X : E → F} {Y : E → G} (hX : ContDiffOn ℝ 1 X U)
    (hY : ContDiffOn ℝ 1 Y U) (hYc : HasCompactSupport Y) (hYs : tsupport Y ⊆ U) (e : E) :
    ∫ x in U, B (fderiv ℝ X x e) (Y x) ∂μ = -∫ x in U, B (X x) (fderiv ℝ Y x e) ∂μ := by
  have hYg := contDiff_of_contDiffOn_of_tsupport_subset hU hY hYs
  have hXg : ContinuousOn (fun x => fderiv ℝ X x e) U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hY'cont : Continuous fun x => fderiv ℝ Y x e :=
    (hYg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hY'supp : HasCompactSupport fun x => fderiv ℝ Y x e := hYc.fderiv_apply (𝕜 := ℝ) e
  have hY'sub : tsupport (fun x => fderiv ℝ Y x e) ⊆ U :=
    (tsupport_fderiv_apply_subset Y e).trans hYs
  have i1 : Integrable (fun x => B (fderiv ℝ X x e) (Y x)) μ :=
    integrable_bilinear_of_tsupport_subset B hU hXg hYg.continuous hYc hYs
  have i2 : Integrable (fun x => B (X x) (fderiv ℝ Y x e)) μ :=
    integrable_bilinear_of_tsupport_subset B hU hX.continuousOn hY'cont hY'supp hY'sub
  have i3 : Integrable (fun x => B (X x) (Y x)) μ :=
    integrable_bilinear_of_tsupport_subset B hU hX.continuousOn hYg.continuous hYc hYs
  have hkey := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := μ) (v := e) i1 i2 i3
    (fun x hx => (hX.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hYs hx)))
    (fun x _ => hYg.differentiable one_ne_zero x)
  have hz1 : ∀ x, x ∉ U → B (fderiv ℝ X x e) (Y x) = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hx (hYs h)]
  have hz2 : ∀ x, x ∉ U → B (X x) (fderiv ℝ Y x e) = 0 := fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hYs h)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact neg_eq_iff_eq_neg.mp hkey.symm

/-- **Integration by parts on an open set for real inner-product vector fields**:
for `X Y : E → F` with `F` a real inner product space, `X` of class `C¹` on open `U`, and `Y` of
class `C¹` on `U` with compact support contained in `U`,
`∫ x in U, ⟪fderiv ℝ X x e, Y x⟫_ℝ ∂μ = -∫ x in U, ⟪X x, fderiv ℝ Y x e⟫_ℝ ∂μ`. -/
theorem setIntegral_inner_fderiv_left_eq_neg_right_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : Set E} (hU : IsOpen U) {X Y : E → F}
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U) (hYc : HasCompactSupport Y)
    (hYs : tsupport Y ⊆ U) (e : E) :
    ∫ x in U, ⟪fderiv ℝ X x e, Y x⟫_ℝ ∂μ = -∫ x in U, ⟪X x, fderiv ℝ Y x e⟫_ℝ ∂μ :=
  setIntegral_bilinear_fderiv_left_eq_neg_right_of_contDiffOn (μ := μ) (innerSL ℝ (E := F))
    hU hX hY hYc hYs e

end BilinearIBP

/-! ### 3. Gradient integration by parts on `U` -/

section GradientIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- Integrability on `U` of `u x • ∇ φ x` when `u` and `φ` are `C¹` on `U` and `φ` has compact
support contained in `U`. -/
theorem integrableOn_smul_gradient_of_contDiffOn {U : Set E} (hU : IsOpen U) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hφ : ContDiffOn ℝ 1 φ U) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) : IntegrableOn (fun x => u x • ∇ φ x) U μ := by
  have hφg := contDiff_of_contDiffOn_of_tsupport_subset hU hφ hφs
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφg.continuous_fderiv one_ne_zero)
  exact (integrable_bilinear_of_tsupport_subset (ContinuousLinearMap.lsmul ℝ ℝ) hU hu.continuousOn
    hgrad_cont (hasCompactSupport_gradient hφc)
    ((tsupport_gradient_subset φ).trans hφs)).integrableOn

/-- Integrability on `U` of `φ x • ∇ u x` when `u` and `φ` are `C¹` on `U` and `φ` has compact
support contained in `U`. -/
theorem integrableOn_gradient_smul_of_contDiffOn {U : Set E} (hU : IsOpen U) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hφ : ContDiffOn ℝ 1 φ U) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) : IntegrableOn (fun x => φ x • ∇ u x) U μ := by
  have hφg := contDiff_of_contDiffOn_of_tsupport_subset hU hφ hφs
  have hgrad_cont : ContinuousOn (∇ u) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact (integrable_bilinear_of_tsupport_subset (ContinuousLinearMap.lsmul ℝ ℝ).flip hU
    hgrad_cont hφg.continuous hφc hφs).integrableOn

end GradientIntegrable

section GradientIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Gradient integration by parts on an open set** (`evansPartialDifferentialEquations2010`,
§5.2.1; `GilTru`, §7.3): for `u` and `φ` of class `C¹` on open `U` with `φ` compactly supported in
`U`, `∫ x in U, u x • ∇ φ x ∂μ = -∫ x in U, φ x • ∇ u x ∂μ`. -/
theorem setIntegral_smul_gradient_eq_neg_of_contDiffOn {U : Set E} (hU : IsOpen U) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hφ : ContDiffOn ℝ 1 φ U) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) :
    ∫ x in U, u x • ∇ φ x ∂μ = -∫ x in U, φ x • ∇ u x ∂μ := by
  have hi1 := integrableOn_smul_gradient_of_contDiffOn (μ := μ) hU hu hφ hφc hφs
  have hi2 := integrableOn_gradient_smul_of_contDiffOn (μ := μ) hU hu hφ hφc hφs
  refine ext_inner_right ℝ fun v => ?_
  have hL1 : ⟪∫ x in U, u x • ∇ φ x ∂μ, v⟫_ℝ = ∫ x in U, ⟪u x • ∇ φ x, v⟫_ℝ ∂μ :=
    (((innerSL ℝ (E := E)).flip v).integral_comp_comm hi1).symm
  have hL2 : ⟪-∫ x in U, φ x • ∇ u x ∂μ, v⟫_ℝ = -∫ x in U, ⟪φ x • ∇ u x, v⟫_ℝ ∂μ := by
    rw [inner_neg_left]
    exact congrArg Neg.neg (((innerSL ℝ (E := E)).flip v).integral_comp_comm hi2).symm
  rw [hL1, hL2]
  simp only [real_inner_smul_left, inner_gradient_left]
  have hkey := setIntegral_bilinear_fderiv_left_eq_neg_right_of_contDiffOn (μ := μ)
    (ContinuousLinearMap.mul ℝ ℝ) hU hu hφ hφc hφs v
  simp only [ContinuousLinearMap.mul_apply'] at hkey
  have hcomm : ∫ x in U, φ x * fderiv ℝ u x v ∂μ = ∫ x in U, fderiv ℝ u x v * φ x ∂μ :=
    setIntegral_congr_fun hU.measurableSet fun x _ => mul_comm _ _
  rw [hcomm, hkey, neg_neg]

/-- **Gradient integration by parts against a test function**: for `u` of class `C¹` on open `U`
and `φ : IsTestOn U φ`, `∫ x in U, u x • ∇ φ x ∂μ = -∫ x in U, φ x • ∇ u x ∂μ`. -/
theorem setIntegral_smul_gradient_eq_neg_of_isTestOn {U : Set E} (hU : IsOpen U) {u φ : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hφ : IsTestOn U φ) :
    ∫ x in U, u x • ∇ φ x ∂μ = -∫ x in U, φ x • ∇ u x ∂μ :=
  setIntegral_smul_gradient_eq_neg_of_contDiffOn hU hu (hφ.1.of_le (by simp)).contDiffOn hφ.2.1
    hφ.2.2

end GradientIBP

/-! ### 4. Integral of a derivative vanishes for compactly supported `C¹` functions -/

section IntegralZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The integral over `E` of the directional derivative `fderiv ℝ φ x e` vanishes for every
compactly supported `C¹` function `φ : E → F` into an arbitrary real normed space `F`. -/
theorem integral_fderiv_eq_zero_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (e : E) :
    ∫ x, fderiv ℝ φ x e ∂μ = 0 := by
  have hi1 : Integrable (fun x => fderiv ℝ (fun _ => (1 : ℝ)) x e • φ x) μ := by simp
  have hi2 : Integrable (fun x => (1 : ℝ) • fderiv ℝ φ x e) μ := by
    have hcont : Continuous fun x => fderiv ℝ φ x e :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    simpa only [one_smul] using
      hcont.integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) e)
  have hi3 : Integrable (fun x => (1 : ℝ) • φ x) μ := by
    simpa only [one_smul] using hφ.continuous.integrable_of_hasCompactSupport hφc
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (v := e) hi1 hi2 hi3
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable one_ne_zero x)
  simpa using key

end IntegralZero

section GradientIntegralZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The integral over `E` of the gradient `∇ φ` vanishes for every compactly supported `C¹` function
`φ : E → ℝ` on a finite-dimensional real inner product space `E`. -/
theorem integral_gradient_eq_zero_of_hasCompactSupport {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) : ∫ x, ∇ φ x ∂μ = 0 := by
  have key := setIntegral_smul_gradient_eq_neg_of_contDiffOn (μ := μ) isOpen_univ
    (contDiffOn_const (c := (1 : ℝ))) hφ.contDiffOn hφc (subset_univ _)
  simpa [gradient_const] using key

end GradientIntegralZero

/-! ### 5. Affine and dilation pullbacks of test functions -/

section AffinePullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def affineInvHomeomorph (x₀ : E) (A : E ≃L[ℝ] E) : E ≃ₜ E where
  toFun y := A.symm (y - x₀)
  invFun x := x₀ + A x
  left_inv y := by simp
  right_inv x := by simp
  continuous_toFun := A.symm.continuous.comp (continuous_id.sub continuous_const)
  continuous_invFun := continuous_const.add A.continuous

/-- Composing a `Cⁿ` function `φ : E → F` with the inverse affine map `y ↦ A.symm (y - x₀)`
preserves `Cⁿ` regularity. -/
theorem contDiff_comp_affineInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {φ : E → F} (hφ : ContDiff ℝ n φ) (x₀ : E) (A : E ≃L[ℝ] E) :
    ContDiff ℝ n fun y => φ (A.symm (y - x₀)) :=
  hφ.comp ((A.symm : E →L[ℝ] E).contDiff.comp (contDiff_id.sub contDiff_const))

/-- Composing a compactly supported function `φ : E → F` with `y ↦ A.symm (y - x₀)` preserves
compact support. -/
theorem hasCompactSupport_comp_affineInv {F : Type*} [Zero F] {φ : E → F}
    (hφ : HasCompactSupport φ) (x₀ : E) (A : E ≃L[ℝ] E) :
    HasCompactSupport fun y => φ (A.symm (y - x₀)) :=
  hφ.comp_homeomorph (affineInvHomeomorph x₀ A)

/-- The `tsupport` of `y ↦ φ (A.symm (y - x₀))` is `(fun x => x₀ + A x) '' tsupport φ`. -/
theorem tsupport_comp_affineInv {F : Type*} [Zero F] (φ : E → F) (x₀ : E) (A : E ≃L[ℝ] E) :
    tsupport (fun y => φ (A.symm (y - x₀))) = (fun x => x₀ + A x) '' tsupport φ := by
  change tsupport (φ ∘ affineInvHomeomorph x₀ A) = (fun x => x₀ + A x) '' tsupport φ
  rw [tsupport_comp_eq_preimage]
  ext y
  constructor
  · intro hy
    exact ⟨A.symm (y - x₀), hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [affineInvHomeomorph] using hx

/-- If `tsupport φ ⊆ {x | x₀ + A x ∈ Ω}`, then `tsupport (fun y => φ (A.symm (y - x₀))) ⊆ Ω`. -/
theorem tsupport_comp_affineInv_subset {F : Type*} [Zero F] {Ω : Set E} {φ : E → F}
    (x₀ : E) (A : E ≃L[ℝ] E) (hφ : tsupport φ ⊆ {x | x₀ + A x ∈ Ω}) :
    tsupport (fun y => φ (A.symm (y - x₀))) ⊆ Ω := by
  rw [tsupport_comp_affineInv]
  rintro y ⟨x, hx, rfl⟩
  exact hφ hx

/-- If `φ` is a test function on `{x | x₀ + A x ∈ Ω}`, then `y ↦ φ (A.symm (y - x₀))` is a test
function on `Ω`. -/
theorem isTestOn_comp_affineInv {Ω : Set E} {φ : E → ℝ} (x₀ : E) (A : E ≃L[ℝ] E)
    (hφ : IsTestOn {x | x₀ + A x ∈ Ω} φ) : IsTestOn Ω fun y => φ (A.symm (y - x₀)) :=
  ⟨contDiff_comp_affineInv hφ.1 x₀ A, hasCompactSupport_comp_affineInv hφ.2.1 x₀ A,
    tsupport_comp_affineInv_subset x₀ A hφ.2.2⟩

/-- Chain rule for `y ↦ φ (A.symm (y - x₀))`. -/
theorem fderiv_comp_affineInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (x₀ : E) (A : E ≃L[ℝ] E) {y : E}
    (hφ : DifferentiableAt ℝ φ (A.symm (y - x₀))) :
    fderiv ℝ (fun z => φ (A.symm (z - x₀))) y =
      (fderiv ℝ φ (A.symm (y - x₀))).comp (A.symm : E →L[ℝ] E) := by
  have hSub : HasFDerivAt (fun z : E => z - x₀) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hAff : HasFDerivAt (fun z : E => A.symm (z - x₀)) (A.symm : E →L[ℝ] E) y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id,
      ContinuousLinearEquiv.coe_coe] using
      ((A.symm : E →L[ℝ] E).hasFDerivAt).comp y hSub
  exact (hφ.hasFDerivAt.comp y hAff).fderiv

/-- Recovering `fderiv ℝ φ x` from `fderiv ℝ (fun z => φ (A.symm (z - x₀))) (x₀ + A x)`. -/
theorem fderiv_eq_fderiv_comp_affineInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (x₀ : E) (A : E ≃L[ℝ] E) {x : E} (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x =
      (fderiv ℝ (fun z => φ (A.symm (z - x₀))) (x₀ + A x)).comp (A : E →L[ℝ] E) := by
  have hx : A.symm ((x₀ + A x) - x₀) = x := by simp
  rw [fderiv_comp_affineInv x₀ A (by simpa [hx] using hφ), hx, ContinuousLinearMap.comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.comp_id]

private def dilationEquiv (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)

/-- If `φ` is a test function on `{x | x₀ + r • x ∈ Ω}` (`r ≠ 0`), then `y ↦ φ (r⁻¹ • (y - x₀))`
is a test function on `Ω`. -/
theorem isTestOn_comp_dilation {Ω : Set E} {φ : E → ℝ} (x₀ : E) {r : ℝ} (hr : r ≠ 0)
    (hφ : IsTestOn {x | x₀ + r • x ∈ Ω} φ) : IsTestOn Ω fun y => φ (r⁻¹ • (y - x₀)) :=
  isTestOn_comp_affineInv x₀ (dilationEquiv r hr) hφ

/-- The `tsupport` of `y ↦ φ (r⁻¹ • (y - x₀))` (`r ≠ 0`) is
`(fun x => x₀ + r • x) '' tsupport φ`. -/
theorem tsupport_comp_dilation {F : Type*} [Zero F] (φ : E → F) (x₀ : E) {r : ℝ} (hr : r ≠ 0) :
    tsupport (fun y => φ (r⁻¹ • (y - x₀))) = (fun x => x₀ + r • x) '' tsupport φ :=
  tsupport_comp_affineInv φ x₀ (dilationEquiv r hr)

/-- Chain rule for the rescaled translate `y ↦ φ (r⁻¹ • (y - x₀))`. -/
theorem fderiv_comp_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (x₀ : E) (r : ℝ) {y : E}
    (hφ : DifferentiableAt ℝ φ (r⁻¹ • (y - x₀))) :
    fderiv ℝ (fun z => φ (r⁻¹ • (z - x₀))) y = r⁻¹ • fderiv ℝ φ (r⁻¹ • (y - x₀)) := by
  have hSub : HasFDerivAt (fun z : E => z - x₀) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hDil : HasFDerivAt (fun z : E => r⁻¹ • (z - x₀)) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    hSub.const_smul r⁻¹
  have hComp : HasFDerivAt (fun z : E => φ (r⁻¹ • (z - x₀)))
      ((fderiv ℝ φ (r⁻¹ • (y - x₀))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    hφ.hasFDerivAt.comp y hDil
  rw [hComp.fderiv]
  ext v
  simp

end AffinePullback

section GradientAffinePullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Recovering `∇ φ x` from `∇ (fun z => φ (A.symm (z - x₀))) (x₀ + A x)` via `A†`. -/
theorem gradient_eq_adjoint_gradient_comp_affineInv {φ : E → ℝ} (x₀ : E) (A : E ≃L[ℝ] E) {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    ∇ φ x =
      ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
        (∇ (fun z => φ (A.symm (z - x₀))) (x₀ + A x)) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left, inner_gradient_left]
  exact DFunLike.congr_fun (fderiv_eq_fderiv_comp_affineInv x₀ A hφ) v

/-- Gradient rescaling rule under dilation (`r ≠ 0`):
`∇ φ x = r • ∇ (fun z => φ (r⁻¹ • (z - x₀))) (x₀ + r • x)`. -/
theorem gradient_eq_smul_gradient_comp_dilation {φ : E → ℝ} (x₀ : E) {r : ℝ} (hr : r ≠ 0)
    {x : E} (hφ : DifferentiableAt ℝ φ x) :
    ∇ φ x = r • ∇ (fun z => φ (r⁻¹ • (z - x₀))) (x₀ + r • x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  have hx : r⁻¹ • (x₀ + r • x - x₀) = x := by simp [hr]
  rw [fderiv_comp_dilation x₀ r (by rwa [hx]), hx, smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

end GradientAffinePullback

end

end AnalysisBase.Sobolev.OpenWeak
