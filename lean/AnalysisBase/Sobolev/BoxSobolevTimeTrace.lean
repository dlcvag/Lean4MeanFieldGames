/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevTrace
import AnalysisBase.Domains.BoxCylinder

/-!
# The lateral trace of `L^s(0,T; W^{1,s}(Ω))`

The space of functions `v(t, x)` on the cylinder `Q_T = (0,T) × Ω` (`Ω` a box) that are in
`L^s(Q_T)` and have weak *spatial* derivatives `∂ᵢv ∈ L^s(Q_T)`, no assumption on the time
derivative. This is `L^s(0,T; W^{1,s}(Ω))` of the paper (the weak derivative is tested against
smooth functions of `(t, x)` with compact support in the open cylinder, which is equivalent to
asking for the slices to be Sobolev for almost every `t`).

* `CylTest a b T`, `HasCylSpatialDeriv a b T i f g`, `cylSpatialGraph`, `BoxCylW1p a b T s`: the
  space, as a closed subspace of `L^s(Q_T) × L^s(Q_T)^N` (a Banach space).
* `cylTrace`: the bounded linear lateral trace `L^s(0,T; W^{1,s}(Ω)) → L^s(dt ⊗ σ)` which
  restricts smooth functions of `(t, x)` (paper, `eq:convJ` 1776–1784 and `u:lateral-weak`
  1979–1993).
* `lateralFunctional`: `z ↦ ∫∫ j z` for `j ∈ L^∞(dt ⊗ σ)`, an element of the dual, hence weakly
  continuous.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

/-- Lebesgue measure on `ℝ × (Fin N → ℝ)` is an additive Haar measure (as a product). -/
local instance isAddHaarMeasure_volume_prod (N : ℕ) :
    (volume : Measure (ℝ × (Fin N → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### The space -/

section Space

variable {N : ℕ} (a b : Fin N → ℝ) (T : ℝ)

/-- The unit vector of the spatial direction `i` in `ℝ × (Fin N → ℝ)`. -/
def spatialDir (i : Fin N) : ℝ × (Fin N → ℝ) := (0, Pi.single i 1)

/-- Test functions of the open cylinder: smooth with compact support inside `(0,T) × Ω`. -/
structure CylTest where
  /-- the underlying function -/
  toFun : ℝ × (Fin N → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compactSupport : HasCompactSupport toFun
  support_subset : tsupport toFun ⊆ boxCylinder a b T

variable {a b T}

instance : CoeFun (CylTest a b T) fun _ => ℝ × (Fin N → ℝ) → ℝ := ⟨CylTest.toFun⟩

namespace CylTest

/-- The `i`-th spatial derivative of a test function. -/
def dx (φ : CylTest a b T) (i : Fin N) (z : ℝ × (Fin N → ℝ)) : ℝ :=
  fderiv ℝ φ.toFun z (spatialDir i)

theorem continuous (φ : CylTest a b T) : Continuous φ.toFun := φ.smooth.continuous

theorem continuous_dx (φ : CylTest a b T) (i : Fin N) : Continuous (φ.dx i) :=
  (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_dx (φ : CylTest a b T) (i : Fin N) : HasCompactSupport (φ.dx i) :=
  φ.compactSupport.fderiv_apply (𝕜 := ℝ) (spatialDir i)

theorem memLp_top (φ : CylTest a b T) : MemLp φ.toFun ⊤ (boxCylinderMeasure a b T) :=
  φ.continuous.memLp_top_of_hasCompactSupport φ.compactSupport _

theorem memLp_top_dx (φ : CylTest a b T) (i : Fin N) :
    MemLp (φ.dx i) ⊤ (boxCylinderMeasure a b T) :=
  (φ.continuous_dx i).memLp_top_of_hasCompactSupport (φ.hasCompactSupport_dx i) _

end CylTest

/-- Function and spatial-gradient classes in `L^s(Q_T)`, with the maximum norm. -/
abbrev CylAmbient (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) :=
  Lp ℝ s (boxCylinderMeasure a b T) × (Fin N → Lp ℝ s (boxCylinderMeasure a b T))

/-- The weak equation for a coordinate and a test: `(v, g) ↦ ∫∫ gᵢ φ + ∫∫ v ∂ᵢφ`. -/
def cylWeakTest {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin N) (φ : CylTest a b T) :
    CylAmbient a b T s →L[ℝ] ℝ :=
  (lpPairingTop _ φ.memLp_top).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (lpPairingTop _ (φ.memLp_top_dx i)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- **`L^s(0,T; W^{1,s}(Ω))`**: the weak spatial-gradient graph, the intersection of the kernels of
all weak tests. -/
def cylSpatialGraph (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    Submodule ℝ (CylAmbient a b T s) :=
  ⨅ (i : Fin N) (φ : CylTest a b T), (cylWeakTest i φ).ker

/-- The space of functions of `L^s(Q_T)` with weak spatial gradient in `L^s(Q_T)`. -/
abbrev BoxCylW1p (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] := cylSpatialGraph a b T s

theorem cylSpatialGraph_closed (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    IsClosed (cylSpatialGraph a b T s : Set (CylAmbient a b T s)) := by
  simp only [cylSpatialGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (cylWeakTest i φ).isClosed_ker

/-- `L^s(0,T; W^{1,s}(Ω))` is a Banach space. -/
instance (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    CompleteSpace (BoxCylW1p a b T s) :=
  (cylSpatialGraph_closed a b T s).completeSpace_coe

/-- The function class of an element. -/
def cylValue {s : ℝ≥0∞} [Fact (1 ≤ s)] :
    BoxCylW1p a b T s →L[ℝ] Lp ℝ s (boxCylinderMeasure a b T) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (cylSpatialGraph a b T s).subtypeL

/-- The `i`-th spatial weak derivative class of an element. -/
def cylGradient {s : ℝ≥0∞} [Fact (1 ≤ s)] (i : Fin N) :
    BoxCylW1p a b T s →L[ℝ] Lp ℝ s (boxCylinderMeasure a b T) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (cylSpatialGraph a b T s).subtypeL)

/-- Membership in the graph is the weak-derivative relation on the open cylinder. -/
theorem mem_cylSpatialGraph_iff {s : ℝ≥0∞} [Fact (1 ≤ s)] (u : CylAmbient a b T s) :
    u ∈ cylSpatialGraph a b T s ↔
      ∀ i, HasWeakDerivOn (volume : Measure (ℝ × (Fin N → ℝ))) (boxCylinder a b T)
        (spatialDir i) u.1 (u.2 i) := by
  simp only [cylSpatialGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ i φ, lpPairingTop _ φ.memLp_top (u.2 i) +
    lpPairingTop _ (φ.memLp_top_dx i) u.1 = 0) ↔ _
  simp only [lpPairingTop_apply]
  constructor
  · intro h i ψ hψ hψc hψs
    have := h i ⟨ψ, hψ, hψc, hψs⟩
    change (∫ x, (u.2 i) x * ψ x ∂(boxCylinderMeasure a b T)) +
      ∫ x, u.1 x * fderiv ℝ ψ x (spatialDir i) ∂(boxCylinderMeasure a b T) = 0 at this
    change ∫ x, (u.2 i) x * ψ x ∂(boxCylinderMeasure a b T) =
      -∫ x, u.1 x * fderiv ℝ ψ x (spatialDir i) ∂(boxCylinderMeasure a b T)
    linarith
  · intro h i φ
    have := h i φ.toFun φ.smooth φ.compactSupport φ.support_subset
    change (∫ x, (u.2 i) x * φ.toFun x ∂(boxCylinderMeasure a b T)) +
      ∫ x, u.1 x * fderiv ℝ φ.toFun x (spatialDir i) ∂(boxCylinderMeasure a b T) = 0
    change ∫ x in boxCylinder a b T, (u.2 i) x * φ.toFun x = -∫ x in boxCylinder a b T,
      u.1 x * fderiv ℝ φ.toFun x (spatialDir i) at this
    linarith

theorem cylValue_hasWeakDeriv {s : ℝ≥0∞} [Fact (1 ≤ s)] (u : BoxCylW1p a b T s) (i : Fin N) :
    HasWeakDerivOn (volume : Measure (ℝ × (Fin N → ℝ))) (boxCylinder a b T) (spatialDir i)
      (cylValue u) (cylGradient i u) :=
  (mem_cylSpatialGraph_iff u.val).1 u.property i

theorem cylValue_hasWeakDerivOn {s : ℝ≥0∞} [Fact (1 ≤ s)] (u : BoxCylW1p a b T s) (i : Fin N) :
    HasWeakDerivOn (volume : Measure (ℝ × (Fin N → ℝ))) (boxCylinder a b T) (spatialDir i)
      (cylValue u) (cylGradient i u) :=
  (mem_cylSpatialGraph_iff u.val).1 u.property i

/-- The norm of an element is the maximum of the norms of the function and of the spatial
derivatives. -/
theorem norm_cylW1p_le_iff {s : ℝ≥0∞} [Fact (1 ≤ s)] (w : BoxCylW1p a b T s) {r : ℝ}
    (hr : 0 ≤ r) : ‖w‖ ≤ r ↔ ‖cylValue w‖ ≤ r ∧ ∀ i, ‖cylGradient i w‖ ≤ r := by
  change ‖w.val‖ ≤ r ↔ _
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr]
  rfl

end Space

/-! ### Smooth functions -/

section Smooth

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The vector space of functions of class `C^∞` on `ℝ × (Fin N → ℝ)`. -/
def smoothSubCyl (N : ℕ) : Submodule ℝ (ℝ × (Fin N → ℝ) → ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ}
  add_mem' := fun {f g} (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ g) =>
    (h1.add h2 : ContDiff ℝ ∞ (f + g))
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (0 : ℝ × (Fin N → ℝ) → ℝ))
  smul_mem' := fun c ψ (h : ContDiff ℝ ∞ ψ) => (h.const_smul c : ContDiff ℝ ∞ (c • ψ))

theorem mem_smoothSubCyl_iff {ψ : ℝ × (Fin N → ℝ) → ℝ} : ψ ∈ smoothSubCyl N ↔ ContDiff ℝ ∞ ψ :=
  Iff.rfl

theorem contDiff_smoothSubCyl (ψ : smoothSubCyl N) : ContDiff ℝ ∞ ψ.1 :=
  mem_smoothSubCyl_iff.1 ψ.2

theorem continuous_partial_cyl {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin N) :
    Continuous (fun z => fderiv ℝ ψ z (spatialDir i)) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem boxCylinder_subset_Icc (a b : Fin N → ℝ) (T : ℝ) :
    boxCylinder a b T ⊆ Icc (0, a) (T, b) := fun z hz => by
  obtain ⟨h1, h2⟩ := hz
  exact ⟨⟨h1.1.le, (boxOpen_subset_Icc a b h2).1⟩, ⟨h1.2.le, (boxOpen_subset_Icc a b h2).2⟩⟩

/-- A continuous function is in every `L^s` of the cylinder. -/
theorem memLp_cyl_of_continuous {s : ℝ≥0∞} {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : Continuous ψ) :
    MemLp ψ s (boxCylinderMeasure a b T) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc ((0 : ℝ), a) (T, b))).exists_bound_of_continuousOn
    hψ.continuousOn
  exact MemLp.of_bound hψ.aestronglyMeasurable C
    ((ae_restrict_mem (measurableSet_boxCylinder a b T)).mono fun z hz =>
      hC z (boxCylinder_subset_Icc a b T hz))

/-- A smooth function has its classical derivative as weak derivative on every open set. -/
theorem hasWeakDerivOn_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Set E} {e : E} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakDerivOn μ U e ψ (fun x => fderiv ℝ ψ x e) := by
  intro φ hφ hφc hφs
  have hψd : ∀ x, DifferentiableAt ℝ ψ x := fun x => hψ.differentiable (by simp) x
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable (by simp) x
  have hdψ : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ ψ x e * φ x) μ :=
    (hdψ.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left)
  have i2 : Integrable (fun x => ψ x * fderiv ℝ φ x e) μ :=
    (hψ.continuous.mul hdφ).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply (𝕜 := ℝ) e).mul_left)
  have i3 : Integrable (fun x => ψ x * φ x) μ :=
    (hψ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := e) i1 i2 i3
    (fun x _ => hψd x) (fun x _ => hφd x)
  have hz1 : ∀ x ∉ U, fderiv ℝ ψ x e * φ x = 0 := fun x hx => by
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
    simp [this]
  have hz2 : ∀ x ∉ U, ψ x * fderiv ℝ φ x e = 0 := fun x hx => by
    have : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs h))
    simp [this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2, key, neg_neg]

theorem HasWeakDerivOn.congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Set E} {e : E} {f f' g g' : E → ℝ}
    (hf : f =ᵐ[μ.restrict U] f') (hg : g =ᵐ[μ.restrict U] g')
    (h : HasWeakDerivOn μ U e f g) : HasWeakDerivOn μ U e f' g' := by
  intro φ hφ hφc hφs
  have e1 : ∫ x in U, g' x * φ x ∂μ = ∫ x in U, g x * φ x ∂μ :=
    integral_congr_ae (hg.symm.mono fun x hx => by simp [hx])
  have e2 : ∫ x in U, f' x * fderiv ℝ φ x e ∂μ = ∫ x in U, f x * fderiv ℝ φ x e ∂μ :=
    integral_congr_ae (hf.symm.mono fun x hx => by simp [hx])
  rw [e1, e2]
  exact h φ hφ hφc hφs

/-- The element of `L^s(0,T; W^{1,s}(Ω))` given by a smooth function. -/
def cylOfSmooth (a b : Fin N → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] (ψ : smoothSubCyl N) :
    BoxCylW1p a b T s :=
  ⟨((memLp_cyl_of_continuous (contDiff_smoothSubCyl ψ).continuous).toLp ψ.1,
    fun i => (memLp_cyl_of_continuous
      (continuous_partial_cyl (contDiff_smoothSubCyl ψ) i)).toLp _),
    (mem_cylSpatialGraph_iff _).2 fun i =>
      (hasWeakDerivOn_of_contDiff (contDiff_smoothSubCyl ψ)).congr_ae
        (MemLp.coeFn_toLp (memLp_cyl_of_continuous (contDiff_smoothSubCyl ψ).continuous)).symm
        (MemLp.coeFn_toLp (memLp_cyl_of_continuous
          (continuous_partial_cyl (contDiff_smoothSubCyl ψ) i))).symm⟩

end Smooth



/-! ### Slices and Fubini -/

section Fubini

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- Minkowski's inequality for a finite sum of `ℝ≥0∞`-valued functions. -/
theorem lintegral_rpow_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 1 ≤ q) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction s using Finset.induction_on with
  | empty => simp [hq0]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have h := ENNReal.lintegral_Lp_add_le (hf j) (Finset.aemeasurable_sum s fun i _ => hf i) hq
    refine le_trans ?_ (add_le_add le_rfl ih)
    simpa using h

/-- The `q`-th power of the `L^s` norm of the slice at time `t`. -/
def slicePow (a b : Fin (n + 1) → ℝ) (q : ℝ) (F : ℝ × (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖F (t, x)‖ₑ ^ q ∂boxMeasure a b

theorem measurable_slicePow (q : ℝ) {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hF : Continuous F) :
    Measurable (slicePow a b q F) :=
  Measurable.lintegral_prod_right' (f := fun z => ‖F z‖ₑ ^ q) (by fun_prop)

/-- The `L^s` norm over the cylinder, computed by slices. -/
theorem lintegral_slicePow {s : ℝ≥0∞} (hs : 1 ≤ s) (hs_top : s ≠ ⊤)
    {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hF : Continuous F) :
    (∫⁻ t in Ioo 0 T, slicePow a b s.toReal F t) ^ (1 / s.toReal) =
      eLpNorm F s (boxCylinderMeasure a b T) := by
  have hp0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hs_top hF.aestronglyMeasurable,
    boxCylinderMeasure_eq_prod, lintegral_prod _ (by fun_prop)]
  rfl

/-- The `L^s` norm over the lateral measure, computed by slices. -/
theorem lintegral_lateral {s : ℝ≥0∞} (hs : 1 ≤ s) (hs_top : s ≠ ⊤)
    {F : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hF : Continuous F) :
    (∫⁻ t in Ioo 0 T, ∫⁻ x, ‖F (t, x)‖ₑ ^ s.toReal ∂surfaceMeasure a b) ^ (1 / s.toReal) =
      eLpNorm F s (boxLateralMeasure a b T) := by
  have hp0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hs_top hF.aestronglyMeasurable,
    boxLateralMeasure, lintegral_prod _ (by fun_prop)]

theorem contDiff_slice {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => ψ (t, x)) :=
  hψ.comp (contDiff_const.prodMk contDiff_id)

theorem fderiv_slice {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    fderiv ℝ (fun x => ψ (t, x)) x (Pi.single i 1) = fderiv ℝ ψ (t, x) (spatialDir i) := by
  have h := ((hψ.differentiable (by simp)).differentiableAt (x := (t, x))).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  have h' : HasFDerivAt (fun x => ψ (t, x))
      ((fderiv ℝ ψ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin (n + 1) → ℝ))) x := h
  rw [h'.fderiv]
  simp [spatialDir]

/-- **The slice inequality**: for each `t`, the `q`-th power of the lateral norm of the slice
is controlled by the box trace inequality. -/
theorem lintegral_surface_slice_le (hlt : ∀ i, a i < b i) {s : ℝ≥0∞} (hs : 1 ≤ s)
    (hs_top : s ≠ ⊤) {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ∫⁻ x, ‖ψ (t, x)‖ₑ ^ s.toReal ∂surfaceMeasure a b ≤
      (traceConst a b s * ((slicePow a b s.toReal ψ t) ^ (1 / s.toReal) +
        ∑ i, (slicePow a b s.toReal (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^
          (1 / s.toReal))) ^ s.toReal := by
  have hp0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hq0 : 0 < s.toReal := ENNReal.toReal_pos hp0 hs_top
  have hnorm : ∀ {F : (Fin (n + 1) → ℝ) → ℝ} {μ : Measure (Fin (n + 1) → ℝ)}, Continuous F →
      eLpNorm F s μ = (∫⁻ x, ‖F x‖ₑ ^ s.toReal ∂μ) ^ (1 / s.toReal) := fun hF =>
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hs_top hF.aestronglyMeasurable
  set m : ℝ≥0∞ := (slicePow a b s.toReal ψ t) ^ (1 / s.toReal) +
    ∑ i, (slicePow a b s.toReal (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^ (1 / s.toReal)
    with hm
  have hu : ContDiff ℝ 1 (fun x => ψ (t, x)) := (contDiff_slice hψ t).of_le (by simp)
  have h0 : eLpNorm (fun x => ψ (t, x)) s (boxMeasure a b) ≤ m := by
    rw [hnorm hu.continuous]
    exact le_self_add
  have h1 : ∀ i, eLpNorm (fun x => fderiv ℝ (fun x => ψ (t, x)) x (Pi.single i 1)) s
      (boxMeasure a b) ≤ m := by
    intro i
    have hc : Continuous (fun z => fderiv ℝ ψ z (spatialDir i)) :=
      continuous_partial_cyl hψ i
    have : (fun x => fderiv ℝ (fun x => ψ (t, x)) x (Pi.single i 1)) =
        fun x => fderiv ℝ ψ (t, x) (spatialDir i) := funext fun x => fderiv_slice hψ t x i
    have hc' : Continuous (fun x => fderiv ℝ ψ (t, x) (spatialDir i)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    rw [this, hnorm hc']
    exact le_trans (Finset.single_le_sum (f := fun i => (slicePow a b s.toReal
      (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^ (1 / s.toReal)) (fun _ _ => zero_le)
      (Finset.mem_univ i)) le_add_self
  have key := eLpNorm_surface_le_of_bounds hlt hs hs_top hu h0 h1
  rw [hnorm hu.continuous] at key
  calc ∫⁻ x, ‖ψ (t, x)‖ₑ ^ s.toReal ∂surfaceMeasure a b
      = ((∫⁻ x, ‖ψ (t, x)‖ₑ ^ s.toReal ∂surfaceMeasure a b) ^ (1 / s.toReal)) ^ s.toReal := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    _ ≤ (traceConst a b s * m) ^ s.toReal := ENNReal.rpow_le_rpow key hq0.le

/-- **The lateral trace inequality for smooth functions of `(t, x)`**: the `L^s` norm of `ψ` on
`(0,T) × ∂Ω` is at most a constant times the sum of the `L^s(Q_T)` norms of `ψ` and of its
spatial derivatives. -/
theorem eLpNorm_lateral_le (hlt : ∀ i, a i < b i) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    eLpNorm ψ s (boxLateralMeasure a b T) ≤ traceConst a b s *
      (eLpNorm ψ s (boxCylinderMeasure a b T) +
        ∑ i, eLpNorm (fun z => fderiv ℝ ψ z (spatialDir i)) s (boxCylinderMeasure a b T)) := by
  have hs : 1 ≤ s := Fact.out
  have hp0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hq1 : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono hs_top hs
  have hq0 : 0 < s.toReal := zero_lt_one.trans_le hq1
  set q := s.toReal with hq
  set K := traceConst a b s with hK
  have hKt : K ≠ ⊤ := traceConst_ne_top hs_top
  have hcd : ∀ i, Continuous (fun z : ℝ × (Fin (n + 1) → ℝ) => fderiv ℝ ψ z (spatialDir i)) :=
    fun i => continuous_partial_cyl hψ i
  have hA : ∀ {F : ℝ × (Fin (n + 1) → ℝ) → ℝ}, Continuous F →
      (∫⁻ t in Ioo 0 T, ((slicePow a b q F t) ^ (1 / q)) ^ q) ^ (1 / q) =
        eLpNorm F s (boxCylinderMeasure a b T) := by
    intro F hF
    rw [← lintegral_slicePow (T := T) hs hs_top hF]
    congr 1
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  have hAm : ∀ {F : ℝ × (Fin (n + 1) → ℝ) → ℝ}, Continuous F →
      AEMeasurable (fun t => (slicePow a b q F t) ^ (1 / q)) (volume.restrict (Ioo 0 T)) :=
    fun hF => ((measurable_slicePow q hF).pow_const _).aemeasurable
  rw [← lintegral_lateral hs hs_top hψ.continuous]
  calc (∫⁻ t in Ioo 0 T, ∫⁻ x, ‖ψ (t, x)‖ₑ ^ q ∂surfaceMeasure a b) ^ (1 / q)
      ≤ (∫⁻ t in Ioo 0 T, (K * ((slicePow a b q ψ t) ^ (1 / q) +
          ∑ i, (slicePow a b q (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^ (1 / q))) ^ q) ^
            (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun t => lintegral_surface_slice_le hlt hs hs_top hψ t)
          (by positivity)
    _ = K * (∫⁻ t in Ioo 0 T, ((slicePow a b q ψ t) ^ (1 / q) +
          ∑ i, (slicePow a b q (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^ (1 / q)) ^ q) ^
            (1 / q) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le hKt),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel
            hq0.ne', ENNReal.rpow_one]
    _ ≤ K * ((∫⁻ t in Ioo 0 T, ((slicePow a b q ψ t) ^ (1 / q)) ^ q) ^ (1 / q) +
          ∑ i, (∫⁻ t in Ioo 0 T, ((slicePow a b q (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^
            (1 / q)) ^ q) ^ (1 / q)) := by
        gcongr
        have h1 := ENNReal.lintegral_Lp_add_le (μ := volume.restrict (Ioo 0 T)) (p := q)
          (f := fun t => (slicePow a b q ψ t) ^ (1 / q))
          (g := fun t => ∑ i, (slicePow a b q (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^
            (1 / q)) (hAm hψ.continuous)
          (Finset.aemeasurable_fun_sum _ fun i _ => hAm (hcd i)) hq1
        have h2 := lintegral_rpow_sum_le (μ := volume.restrict (Ioo 0 T)) hq1 Finset.univ
          (fun i t => (slicePow a b q (fun z => fderiv ℝ ψ z (spatialDir i)) t) ^ (1 / q))
          (fun i => hAm (hcd i))
        refine le_trans (le_of_eq ?_) (h1.trans (add_le_add le_rfl h2))
        rfl
    _ = _ := by
        rw [hA hψ.continuous]
        congr 2
        exact Finset.sum_congr rfl fun i _ => hA (hcd i)

end Fubini

/-! ### Density and the lateral trace -/

section Trace

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

theorem cylValue_cylOfSmooth (s : ℝ≥0∞) [Fact (1 ≤ s)] (ψ : smoothSubCyl (n + 1)) :
    ⇑(cylValue (cylOfSmooth a b T s ψ)) =ᵐ[boxCylinderMeasure a b T] ψ.1 :=
  MemLp.coeFn_toLp (memLp_cyl_of_continuous (contDiff_smoothSubCyl ψ).continuous)

theorem cylGradient_cylOfSmooth (s : ℝ≥0∞) [Fact (1 ≤ s)] (ψ : smoothSubCyl (n + 1))
    (i : Fin (n + 1)) :
    ⇑(cylGradient i (cylOfSmooth a b T s ψ)) =ᵐ[boxCylinderMeasure a b T]
      fun z => fderiv ℝ ψ.1 z (spatialDir i) :=
  MemLp.coeFn_toLp (memLp_cyl_of_continuous (continuous_partial_cyl (contDiff_smoothSubCyl ψ) i))

/-- The Sobolev element of a smooth function, as a linear map. -/
def smoothToCyl (a b : Fin (n + 1) → ℝ) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    smoothSubCyl (n + 1) →ₗ[ℝ] BoxCylW1p a b T s where
  toFun := cylOfSmooth a b T s
  map_add' ψ φ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      have e0 := cylValue_cylOfSmooth (a := a) (b := b) (T := T) s (ψ + φ)
      have e1 := cylValue_cylOfSmooth (a := a) (b := b) (T := T) s ψ
      have e2 := cylValue_cylOfSmooth (a := a) (b := b) (T := T) s φ
      filter_upwards [e0, e1, e2, Lp.coeFn_add (cylValue (cylOfSmooth a b T s ψ))
        (cylValue (cylOfSmooth a b T s φ))] with z h0 h1 h2 h3
      change (cylValue (cylOfSmooth a b T s (ψ + φ))) z = (cylValue (cylOfSmooth a b T s ψ) +
        cylValue (cylOfSmooth a b T s φ)) z
      rw [h3, Pi.add_apply, h0, h1, h2]; rfl
    · funext i
      apply Lp.ext
      have e0 := cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s (ψ + φ) i
      have e1 := cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s ψ i
      have e2 := cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s φ i
      filter_upwards [e0, e1, e2, Lp.coeFn_add (cylGradient i (cylOfSmooth a b T s ψ))
        (cylGradient i (cylOfSmooth a b T s φ))] with z h0 h1 h2 h3
      change (cylGradient i (cylOfSmooth a b T s (ψ + φ))) z = (cylGradient i
        (cylOfSmooth a b T s ψ) + cylGradient i (cylOfSmooth a b T s φ)) z
      rw [h3, Pi.add_apply, h0, h1, h2]
      have hd1 := (contDiff_smoothSubCyl ψ).differentiable (by simp) z
      have hd2 := (contDiff_smoothSubCyl φ).differentiable (by simp) z
      change fderiv ℝ (ψ.1 + φ.1) z (spatialDir i) = _
      rw [fderiv_add hd1 hd2]; rfl
  map_smul' c ψ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      have e0 := cylValue_cylOfSmooth (a := a) (b := b) (T := T) s (c • ψ)
      have e1 := cylValue_cylOfSmooth (a := a) (b := b) (T := T) s ψ
      filter_upwards [e0, e1, Lp.coeFn_smul c (cylValue (cylOfSmooth a b T s ψ))]
        with z h0 h1 h3
      change (cylValue (cylOfSmooth a b T s (c • ψ))) z =
        (c • cylValue (cylOfSmooth a b T s ψ)) z
      rw [h3, Pi.smul_apply, h0, h1]; rfl
    · funext i
      apply Lp.ext
      have e0 := cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s (c • ψ) i
      have e1 := cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s ψ i
      filter_upwards [e0, e1, Lp.coeFn_smul c (cylGradient i (cylOfSmooth a b T s ψ))]
        with z h0 h1 h3
      change (cylGradient i (cylOfSmooth a b T s (c • ψ))) z =
        (c • cylGradient i (cylOfSmooth a b T s ψ)) z
      rw [h3, Pi.smul_apply, h0, h1]
      have hd1 := (contDiff_smoothSubCyl ψ).differentiable (by simp) z
      change fderiv ℝ (c • ψ.1) z (spatialDir i) = _
      rw [fderiv_const_smul hd1]; rfl

theorem isOpen_boxCylinder (a b : Fin (n + 1) → ℝ) (T : ℝ) : IsOpen (boxCylinder a b T) :=
  isOpen_Ioo.prod (isOpen_boxOpen a b)

theorem convex_boxCylinder (a b : Fin (n + 1) → ℝ) (T : ℝ) :
    Convex ℝ (boxCylinder a b T) := by
  unfold boxCylinder
  exact (convex_Ioo 0 T).prod (convex_boxOpen a b)

theorem isBounded_boxCylinder (a b : Fin (n + 1) → ℝ) (T : ℝ) :
    Bornology.IsBounded (boxCylinder a b T) :=
  (Metric.isBounded_Icc ((0 : ℝ), a) (T, b)).subset (boxCylinder_subset_Icc a b T)

theorem denseRange_smoothToCyl {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) :
    DenseRange (smoothToCyl a b T s) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simp [hε]
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_smooth_approx_of_convex
    (μ := (volume : Measure (ℝ × (Fin (n + 1) → ℝ)))) (ι := Fin (n + 1)) Fact.out hs_top
    (isOpen_boxCylinder a b T) (convex_boxCylinder a b T) (isBounded_boxCylinder a b T)
    (f := ⇑(cylValue u)) (e := spatialDir) (g := fun i => ⇑(cylGradient i u))
    (Lp.memLp _) (fun i => Lp.memLp _) (fun i => cylValue_hasWeakDerivOn u i) hε2
  refine ⟨⟨ψ, mem_smoothSubCyl_iff.2 hψ⟩, ?_⟩
  have hr : 0 ≤ ε / 2 := by positivity
  set v := cylOfSmooth a b T s ⟨ψ, mem_smoothSubCyl_iff.2 hψ⟩ with hv
  have hnorm : ‖v - u‖ ≤ ε / 2 := by
    rw [norm_cylW1p_le_iff _ hr]
    refine ⟨?_, fun i => ?_⟩
    · rw [map_sub, Lp.norm_def, eLpNorm_congr_ae (g := fun x => ψ x - (cylValue u) x)]
      · exact ENNReal.toReal_le_of_le_ofReal hr h1
      · filter_upwards [Lp.coeFn_sub (cylValue v) (cylValue u),
          cylValue_cylOfSmooth (a := a) (b := b) (T := T) s ⟨ψ, mem_smoothSubCyl_iff.2 hψ⟩]
          with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
    · rw [map_sub, Lp.norm_def,
        eLpNorm_congr_ae (g := fun x => fderiv ℝ ψ x (spatialDir i) - (cylGradient i u) x)]
      · exact ENNReal.toReal_le_of_le_ofReal hr (h2 i)
      · filter_upwards [Lp.coeFn_sub (cylGradient i v) (cylGradient i u),
          cylGradient_cylOfSmooth (a := a) (b := b) (T := T) s
            ⟨ψ, mem_smoothSubCyl_iff.2 hψ⟩ i] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
  rw [dist_comm, dist_eq_norm]
  have : (smoothToCyl a b T s) ⟨ψ, mem_smoothSubCyl_iff.2 hψ⟩ = v := rfl
  rw [this]
  linarith

theorem boxLateralMeasure_ae_mem (a b : Fin (n + 1) → ℝ) (T : ℝ) (hab : a ≤ b) :
    ∀ᵐ z ∂boxLateralMeasure a b T, z ∈ Icc 0 T ×ˢ Icc a b := by
  unfold boxLateralMeasure
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T))] with t ht
  filter_upwards [surfaceMeasure_ae_mem_Icc a b hab] with x hx
  exact ⟨Ioo_subset_Icc_self ht, hx⟩

theorem memLp_lateral_of_continuous (hle : a ≤ b) {s : ℝ≥0∞}
    {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : Continuous ψ) :
    MemLp ψ s (boxLateralMeasure a b T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b))
    |>.exists_bound_of_continuousOn hψ.continuousOn
  exact MemLp.of_bound hψ.aestronglyMeasurable C
    ((boxLateralMeasure_ae_mem a b T hle).mono fun z hz => hC z hz)

/-- The restriction to the lateral boundary of a smooth function, as an element of `L^s`. -/
def lateralSmooth (hlt : ∀ i, a i < b i) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    smoothSubCyl (n + 1) →ₗ[ℝ] Lp ℝ s (boxLateralMeasure a b T) where
  toFun ψ := (memLp_lateral_of_continuous (fun i => (hlt i).le)
    (contDiff_smoothSubCyl ψ).continuous).toLp ψ.1
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T)
        (s := s) (fun i => (hlt i).le) (contDiff_smoothSubCyl (ψ + φ)).continuous),
      MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s)
        (fun i => (hlt i).le) (contDiff_smoothSubCyl ψ).continuous),
      MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s)
        (fun i => (hlt i).le) (contDiff_smoothSubCyl φ).continuous),
      Lp.coeFn_add
        ((memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s) (fun i => (hlt i).le)
          (contDiff_smoothSubCyl ψ).continuous).toLp ψ.1)
        ((memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s) (fun i => (hlt i).le)
          (contDiff_smoothSubCyl φ).continuous).toLp φ.1)] with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h2, h3]
    exact h1
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T)
        (s := s) (fun i => (hlt i).le) (contDiff_smoothSubCyl (c • ψ)).continuous),
      MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s)
        (fun i => (hlt i).le) (contDiff_smoothSubCyl ψ).continuous),
      Lp.coeFn_smul c
        ((memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s) (fun i => (hlt i).le)
          (contDiff_smoothSubCyl ψ).continuous).toLp ψ.1)] with x h1 h2 h3
    rw [RingHom.id_apply, h3, Pi.smul_apply, h2]
    exact h1

theorem lateralSmooth_apply (hlt : ∀ i, a i < b i) (T : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (ψ : smoothSubCyl (n + 1)) :
    lateralSmooth hlt T s ψ =ᵐ[boxLateralMeasure a b T] ψ.1 :=
  MemLp.coeFn_toLp (memLp_lateral_of_continuous (a := a) (b := b) (T := T) (s := s)
    (fun i => (hlt i).le) (contDiff_smoothSubCyl ψ).continuous)

/-- The norm of the Sobolev element of a smooth function controls the `L^s(Q_T)` norms of the
function and of its spatial derivatives. -/
theorem eLpNorm_cyl_smooth_le_norm (s : ℝ≥0∞) [Fact (1 ≤ s)] (ψ : smoothSubCyl (n + 1)) :
    eLpNorm ψ.1 s (boxCylinderMeasure a b T) ≤
      ENNReal.ofReal ‖smoothToCyl a b T s ψ‖ := by
  have h : eLpNorm (⇑(cylValue (smoothToCyl a b T s ψ))) s (boxCylinderMeasure a b T) =
      ENNReal.ofReal ‖cylValue (smoothToCyl a b T s ψ)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h2 : eLpNorm (⇑(cylValue (smoothToCyl a b T s ψ))) s (boxCylinderMeasure a b T) =
      eLpNorm ψ.1 s (boxCylinderMeasure a b T) :=
    eLpNorm_congr_ae (cylValue_cylOfSmooth s ψ)
  rw [← h2, h]
  exact ENNReal.ofReal_le_ofReal
    (((norm_cylW1p_le_iff (smoothToCyl a b T s ψ) (norm_nonneg _)).1 le_rfl).1)

theorem eLpNorm_cylPartial_smooth_le_norm (s : ℝ≥0∞) [Fact (1 ≤ s)] (ψ : smoothSubCyl (n + 1))
    (i : Fin (n + 1)) :
    eLpNorm (fun z => fderiv ℝ ψ.1 z (spatialDir i)) s (boxCylinderMeasure a b T) ≤
      ENNReal.ofReal ‖smoothToCyl a b T s ψ‖ := by
  have h : eLpNorm (⇑(cylGradient i (smoothToCyl a b T s ψ))) s (boxCylinderMeasure a b T) =
      ENNReal.ofReal ‖cylGradient i (smoothToCyl a b T s ψ)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h2 : eLpNorm (⇑(cylGradient i (smoothToCyl a b T s ψ))) s (boxCylinderMeasure a b T) =
      eLpNorm (fun z => fderiv ℝ ψ.1 z (spatialDir i)) s (boxCylinderMeasure a b T) :=
    eLpNorm_congr_ae (cylGradient_cylOfSmooth s ψ i)
  rw [← h2, h]
  exact ENNReal.ofReal_le_ofReal
    (((norm_cylW1p_le_iff (smoothToCyl a b T s ψ) (norm_nonneg _)).1 le_rfl).2 i)

/-- The constant of the lateral trace inequality. -/
def lateralConst (a b : Fin (n + 1) → ℝ) (s : ℝ≥0∞) : ℝ≥0∞ :=
  traceConst a b s * ((n + 2 : ℕ) : ℝ≥0∞)

theorem norm_lateralSmooth_le (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) (ψ : smoothSubCyl (n + 1)) :
    ‖lateralSmooth hlt T s ψ‖ ≤ (lateralConst a b s).toReal * ‖smoothToCyl a b T s ψ‖ := by
  have hK : traceConst a b s ≠ ⊤ := traceConst_ne_top hs_top
  have hL : lateralConst a b s ≠ ⊤ := ENNReal.mul_ne_top hK (by simp)
  have h := eLpNorm_lateral_le (T := T) hlt hs_top (contDiff_smoothSubCyl ψ)
  have h1 := eLpNorm_cyl_smooth_le_norm (a := a) (b := b) (T := T) s ψ
  have h2 := eLpNorm_cylPartial_smooth_le_norm (a := a) (b := b) (T := T) s ψ
  set m := ENNReal.ofReal ‖smoothToCyl a b T s ψ‖ with hm
  have hsum : eLpNorm ψ.1 s (boxCylinderMeasure a b T) +
      ∑ i, eLpNorm (fun z => fderiv ℝ ψ.1 z (spatialDir i)) s (boxCylinderMeasure a b T) ≤
        ((n + 2 : ℕ) : ℝ≥0∞) * m := by
    calc _ ≤ m + ∑ _i : Fin (n + 1), m := add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = ((n + 2 : ℕ) : ℝ≥0∞) * m := by
        simp [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
  rw [Lp.norm_def, eLpNorm_congr_ae (lateralSmooth_apply hlt T s ψ)]
  calc (eLpNorm ψ.1 s (boxLateralMeasure a b T)).toReal
      ≤ (lateralConst a b s * m).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top) ?_
        calc _ ≤ _ := h
          _ ≤ traceConst a b s * (((n + 2 : ℕ) : ℝ≥0∞) * m) := by gcongr
          _ = lateralConst a b s * m := by unfold lateralConst; ring
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- **The lateral trace** `L^s(0,T; W^{1,s}(Ω)) → L^s((0,T) × ∂Ω)`, `1 ≤ s < ∞`: the bounded
linear extension of the restriction of smooth functions of `(t, x)` to the lateral boundary. -/
theorem exists_cylTrace (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) :
    ∃ L : BoxCylW1p a b T s →L[ℝ] Lp ℝ s (boxLateralMeasure a b T),
      (∀ ψ : smoothSubCyl (n + 1), L (smoothToCyl a b T s ψ) = lateralSmooth hlt T s ψ) ∧
        ∀ u, ‖L u‖ ≤ (lateralConst a b s).toReal * ‖u‖ :=
  exists_continuousLinearMap_extension (smoothToCyl a b T s) (denseRange_smoothToCyl hs_top)
    (lateralSmooth hlt T s) ENNReal.toReal_nonneg (norm_lateralSmooth_le hlt T hs_top)

/-- **The lateral trace of `L^s(0,T; W^{1,s}(Ω))`.** -/
def cylTrace (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) :
    BoxCylW1p a b T s →L[ℝ] Lp ℝ s (boxLateralMeasure a b T) :=
  (exists_cylTrace hlt T hs_top).choose

theorem cylTrace_smooth (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) (ψ : smoothSubCyl (n + 1)) :
    cylTrace hlt T hs_top (smoothToCyl a b T s ψ) = lateralSmooth hlt T s ψ :=
  (exists_cylTrace hlt T hs_top).choose_spec.1 ψ

/-- **The trace inequality in `L^s(0,T; W^{1,s}(Ω))`.** -/
theorem norm_cylTrace_le (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) (u : BoxCylW1p a b T s) :
    ‖cylTrace hlt T hs_top u‖ ≤ (lateralConst a b s).toReal * ‖u‖ :=
  (exists_cylTrace hlt T hs_top).choose_spec.2 u

/-- **The functional `z ↦ ∫∫ j z` on the lateral boundary** of the paper (`u:lateral-weak`,
1979–1993) for a bounded weight `j`: an element of the dual of `L^s(0,T; W^{1,s}(Ω))`. -/
def lateralFunctional (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) {j : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hj : MemLp j ⊤ (boxLateralMeasure a b T)) :
    StrongDual ℝ (BoxCylW1p a b T s) :=
  (lpPairingTop (boxLateralMeasure a b T) hj).comp (cylTrace hlt T hs_top)

theorem lateralFunctional_apply (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) {j : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hj : MemLp j ⊤ (boxLateralMeasure a b T))
    (u : BoxCylW1p a b T s) :
    lateralFunctional hlt T hs_top hj u = ∫ z, cylTrace hlt T hs_top u z * j z
      ∂boxLateralMeasure a b T := by
  simp only [lateralFunctional, ContinuousLinearMap.comp_apply, lpPairingTop_apply]

/-- **Weak continuity of the lateral functional** (paper, `u:lateral-weak`): if `uₖ ⇀ u` weakly in
`L^s(0,T; W^{1,s}(Ω))` then `∫∫ j tr(uₖ) → ∫∫ j tr(u)`, for every bounded `j`. -/
theorem tendsto_lateral_of_weak (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) {j : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hj : MemLp j ⊤ (boxLateralMeasure a b T))
    {ι : Type*} {l : Filter ι} {u : ι → BoxCylW1p a b T s} {v : BoxCylW1p a b T s}
    (h : ∀ F : StrongDual ℝ (BoxCylW1p a b T s), Tendsto (fun k => F (u k)) l (𝓝 (F v))) :
    Tendsto (fun k => ∫ z, cylTrace hlt T hs_top (u k) z * j z ∂boxLateralMeasure a b T) l
      (𝓝 (∫ z, cylTrace hlt T hs_top v z * j z ∂boxLateralMeasure a b T)) := by
  simpa only [lateralFunctional_apply] using h (lateralFunctional hlt T hs_top hj)

/-- **Strong convergence of the traces** (paper, `eq:convJ`, 1776–1784): if `uₖ → u` in
`L^s(0,T; W^{1,s}(Ω))`, then `∫∫ j tr(uₖ) → ∫∫ j tr(u)` for bounded `j`, and the traces converge in
`L^s((0,T) × ∂Ω)`. -/
theorem tendsto_cylTrace_of_tendsto (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) {ι : Type*} {l : Filter ι} {u : ι → BoxCylW1p a b T s}
    {v : BoxCylW1p a b T s} (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun k => cylTrace hlt T hs_top (u k)) l (𝓝 (cylTrace hlt T hs_top v)) :=
  ((cylTrace hlt T hs_top).continuous.tendsto v).comp h

theorem tendsto_lateral_of_tendsto (hlt : ∀ i, a i < b i) (T : ℝ) {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ⊤) {j : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hj : MemLp j ⊤ (boxLateralMeasure a b T))
    {ι : Type*} {l : Filter ι} {u : ι → BoxCylW1p a b T s} {v : BoxCylW1p a b T s}
    (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun k => ∫ z, cylTrace hlt T hs_top (u k) z * j z ∂boxLateralMeasure a b T) l
      (𝓝 (∫ z, cylTrace hlt T hs_top v z * j z ∂boxLateralMeasure a b T)) :=
  tendsto_lateral_of_weak hlt T hs_top hj fun F => (F.continuous.tendsto v).comp h

end Trace

end

end AnalysisBase.Sobolev.BoxSobolev
