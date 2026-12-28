/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak
import AnalysisBase.Sobolev.OpenClassicalWeak
import AnalysisBase.Domains.CollarRamp
import PDEBase.Elliptic.PLaplaceFlux

/-!
# Weak `p`-harmonic functions on open sets

We define weak `p`-harmonicity (`PDEBase.Elliptic.IsPHarmonic` and
`PDEBase.Elliptic.IsPHarmonicFun`) on open subsets `Ω` of a finite-dimensional real inner product
space `E` using the Riesz weak gradient `HasWeakGradOn` (`AnalysisBase.Sobolev.OpenWeak`) and
`pFlux p` (`PDEBase.Elliptic.PLaplaceFlux`), without building continuity into the definition:

1. **Definitions, uniqueness, and non-vacuity of integrals** (`HasWeakGradOn`, `IsPHarmonic`,
   `IsPHarmonicFun`, `HasWeakGradOn.unique`, `IsPHarmonic.locallyIntegrableOn_pFlux`,
   `IsPHarmonic.integrableOn_inner_pFlux_gradient` for `1 < p`).
2. **Non-vacuity** (`isPHarmonic_affine`, `isPHarmonic_const`).
3. **Locality** (`IsPHarmonic.mono`, `IsPHarmonic.congr`, `IsPHarmonic.congr_eqOn` and
   `IsPHarmonicFun` variants).
4. **Gluing** (`IsPHarmonic.iUnion_of_monotone`, `IsPHarmonic.iUnion`, `IsPHarmonicFun.iUnion` via
   smooth partitions of unity).
5. **Invariances** (`IsPHarmonic.affine_value`, `IsPHarmonic.comp_similarity`, translations
   `comp_add_left`, nonzero dilations `comp_dilation`, and linear isometry equivalences
   `comp_linearIsometryEquiv`).
6. **Classical `C¹` and `C²` cases** (`IsPHarmonic.ae_eq_gradient_of_contDiffOn`,
   `IsPHarmonic.of_contDiffOn_one`, `setIntegral_inner_gradient_eq_neg_divergence`, and
   `isPHarmonic_of_contDiffOn_two_divergence_eq_zero`).

Everything holds in an arbitrary finite-dimensional real inner product space `E`, and results that
do not invoke continuity of `pFlux` at `0` hold for every `p : ℝ`.

Sources: P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation* (SpringerBriefs, 2019),
Chapter 2 (`lindqvistNotesStationaryPLaplace2019`); J. Heinonen, T. Kilpeläinen, and O. Martio,
*Nonlinear Potential Theory of Degenerate Elliptic Equations*, Chapter 3
(`heinonenNonlinearPotentialTheory2006`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology AnalysisBase.Sobolev.OpenWeak AnalysisBase.Domains
open scoped ENNReal ContDiff RealInnerProductSpace Gradient Manifold

namespace PDEBase.Elliptic

/-! ### 0. Weak gradients, weak `p`-harmonicity, and flux integrability -/

private noncomputable def toDualCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : E →L[ℝ] StrongDual ℝ E where
  toFun := InnerProductSpace.toDual ℝ E
  map_add' := map_add _
  map_smul' c x := (map_smulₛₗ _ c x).trans (by simp)
  cont := (InnerProductSpace.toDual ℝ E).continuous

private noncomputable def fromDualCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' := map_add _
  map_smul' c x := (map_smulₛₗ _ c x).trans (by simp)
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

/-- Weak gradient `g : E → E` of `u : E → ℝ` on `Ω`, expressed via `OpenWeak.HasWeakDerivOn`
and the Riesz isomorphism `InnerProductSpace.toDual ℝ E`. -/
def HasWeakGradOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (u : E → ℝ) (g : E → E) : Prop :=
  HasWeakDerivOn (volume : Measure E) Ω u fun x => InnerProductSpace.toDual ℝ E (g x)

theorem HasWeakGradOn.locallyIntegrableOn_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u : E → ℝ} {g : E → E} (h : HasWeakGradOn Ω u g) :
    LocallyIntegrableOn g Ω volume := by
  have h1 := (fromDualCLM E).locallyIntegrableOn_comp h.2.1
  simpa [Function.comp_def, fromDualCLM] using h1

theorem HasWeakGradOn.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g₁ g₂ : E → E} (h₁ : HasWeakGradOn Ω u g₁) (h₂ : HasWeakGradOn Ω u g₂) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → g₁ x = g₂ x := by
  filter_upwards [HasWeakDerivOn.unique hΩ h₁ h₂] with x hx hxΩ
  exact (InnerProductSpace.toDual ℝ E).injective (hx hxΩ)

theorem HasWeakGradOn.unique_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g₁ g₂ : E → E} (h₁ : HasWeakGradOn Ω u g₁) (h₂ : HasWeakGradOn Ω u g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  exact h₁.unique hΩ h₂

theorem hasWeakGradOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) : HasWeakGradOn Ω u (∇ u) := by
  have h0 := hasWeakDerivOn_of_contDiffOn (μ := (volume : Measure E)) hΩ hu
  have hEq : (fun x => InnerProductSpace.toDual ℝ E (∇ u x)) = fun x => fderiv ℝ u x := by
    ext x v
    rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left]
  unfold HasWeakGradOn
  rwa [hEq]

/-- Weak `p`-harmonicity of `u` on `Ω` with weak gradient `g`: `g` is a weak gradient of `u` on
`Ω`, `‖g ·‖ ^ p` is locally integrable on `Ω`, and `∫_Ω ⟪pFlux p (g x), ∇ φ x⟫ = 0` for every
smooth compactly supported test function `φ` in `Ω`. Continuity of `u` is not assumed. -/
structure IsPHarmonic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) (Ω : Set E) (u : E → ℝ) (g : E → E) : Prop where
  hasWeakGrad : HasWeakGradOn Ω u g
  locallyIntegrableOn_norm_rpow : LocallyIntegrableOn (fun x => ‖g x‖ ^ p) Ω volume
  integral_pFlux_inner_gradient_eq_zero :
    ∀ φ : E → ℝ, IsTestOn Ω φ → ∫ x in Ω, ⟪pFlux p (g x), ∇ φ x⟫ = 0

/-- Existential weak `p`-harmonicity of `u` on `Ω` (`∃ g, IsPHarmonic p Ω u g`). -/
def IsPHarmonicFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∃ g : E → E, IsPHarmonic p Ω u g

theorem IsPHarmonic.isPHarmonicFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E} {u : E → ℝ}
    {g : E → E} (h : IsPHarmonic p Ω u g) : IsPHarmonicFun p Ω u :=
  ⟨g, h⟩

theorem IsPHarmonic.weakGrad_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : IsPHarmonic p Ω u g₁) (h₂ : IsPHarmonic p Ω u g₂) :
    g₁ =ᵐ[volume.restrict Ω] g₂ :=
  h₁.hasWeakGrad.unique_restrict hΩ h₂.hasWeakGrad

private lemma norm_pFlux_le_one_add_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (ξ : E) : ‖pFlux p ξ‖ ≤ 1 + ‖ξ‖ ^ p := by
  rw [norm_pFlux hp]
  by_cases h1 : ‖ξ‖ ≤ 1
  · have hle : ‖ξ‖ ^ (p - 1) ≤ 1 := Real.rpow_le_one (norm_nonneg ξ) h1 (by linarith)
    have hnn : 0 ≤ ‖ξ‖ ^ p := Real.rpow_nonneg (norm_nonneg ξ) p
    linarith
  · have hge : 1 ≤ ‖ξ‖ := le_of_not_ge h1
    have hle : ‖ξ‖ ^ (p - 1) ≤ ‖ξ‖ ^ p := Real.rpow_le_rpow_of_exponent_le hge (by linarith)
    linarith

theorem IsPHarmonic.locallyIntegrableOn_pFlux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E}
    (h : IsPHarmonic p Ω u g) : LocallyIntegrableOn (fun x => pFlux p (g x)) Ω volume := by
  intro x hx
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hΩ hx
  have hK_mem : K ∈ 𝓝[Ω] x := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hK_int)
  refine ⟨K, hK_mem, ?_⟩
  have hgK : IntegrableOn g K volume :=
    h.hasWeakGrad.locallyIntegrableOn_grad.integrableOn_compact_subset hK_sub hK_comp
  have hpK : IntegrableOn (fun y => ‖g y‖ ^ p) K volume :=
    h.locallyIntegrableOn_norm_rpow.integrableOn_compact_subset hK_sub hK_comp
  have hdom : IntegrableOn (fun y => (1 : ℝ) + ‖g y‖ ^ p) K volume :=
    (continuousOn_const.integrableOn_compact hK_comp).add hpK
  have hae : AEStronglyMeasurable (fun y => pFlux p (g y)) (volume.restrict K) :=
    (continuous_pFlux hp).comp_aestronglyMeasurable hgK.aestronglyMeasurable
  exact hdom.mono' hae (ae_of_all _ fun y => norm_pFlux_le_one_add_rpow hp (g y))

theorem IsPHarmonic.integrableOn_inner_pFlux_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E}
    (h : IsPHarmonic p Ω u g) {φ : E → ℝ} (hφ : IsTestOn Ω φ) :
    IntegrableOn (fun x => ⟪pFlux p (g x), ∇ φ x⟫) Ω volume := by
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  have hpF : IntegrableOn (fun x => pFlux p (g x)) (tsupport φ) volume :=
    (h.locallyIntegrableOn_pFlux hp hΩ).integrableOn_compact_subset hφ.2.2 hφ.2.1
  obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hK : IntegrableOn (fun x => ⟪pFlux p (g x), ∇ φ x⟫) (tsupport φ) volume := by
    have hdom : IntegrableOn (fun x => max M 0 * ‖pFlux p (g x)‖) (tsupport φ) volume :=
      hpF.norm.const_mul (max M 0)
    have hae : AEStronglyMeasurable (fun x => ⟪pFlux p (g x), ∇ φ x⟫)
        (volume.restrict (tsupport φ)) :=
      continuous_inner.comp_aestronglyMeasurable
        (hpF.aestronglyMeasurable.prodMk hgrad_cont.aestronglyMeasurable)
    refine hdom.mono' hae ?_
    refine (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).2 (ae_of_all _ fun x hx => ?_)
    calc ‖⟪pFlux p (g x), ∇ φ x⟫‖
        ≤ ‖pFlux p (g x)‖ * ‖∇ φ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖pFlux p (g x)‖ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M 0 * ‖pFlux p (g x)‖ := mul_comm _ _
  refine hK.of_forall_sdiff_eq_zero hΩ.measurableSet fun x hx => ?_
  simp [gradient_eq_zero_of_notMem_tsupport hx.2]

/-! ### 1. Non-vacuity: affine functions -/

/-- Every affine function `x ↦ ⟪a, x⟫ + b` is weakly `p`-harmonic on every open set `Ω`, with
constant weak gradient `fun _ => a`. -/
theorem isPHarmonic_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) {Ω : Set E} (hΩ : IsOpen Ω) (a : E) (b : ℝ) :
    IsPHarmonic p Ω (fun x => ⟪a, x⟫ + b) (fun _ => a) := by
  have hcd : ContDiff ℝ 1 fun x : E => ⟪a, x⟫ + b :=
    (innerSL ℝ a).contDiff.add contDiff_const
  have hgrad : (∇ fun x : E => ⟪a, x⟫ + b) = fun _ => a := by
    ext x
    refine ext_inner_right ℝ fun v => ?_
    have hd : HasFDerivAt (fun z : E => ⟪a, z⟫ + b) (innerSL ℝ a) x :=
      (innerSL ℝ a).hasFDerivAt.add_const b
    rw [inner_gradient_left, hd.fderiv, innerSL_apply_apply]
  refine ⟨?_, locallyIntegrableOn_const _, fun φ hφ => ?_⟩
  · simpa only [hgrad] using hasWeakGradOn_of_contDiffOn hΩ hcd.contDiffOn
  · have hout : ∀ x, x ∉ Ω → ⟪pFlux p a, ∇ φ x⟫ = 0 := fun x hx => by
      have hx' : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp [gradient_eq_zero_of_notMem_tsupport hx']
    have hint : Integrable (∇ φ) volume :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hφ.1.continuous_fderiv (by simp))).integrable_of_hasCompactSupport
        (hasCompactSupport_gradient hφ.2.1)
    have hzero : ∫ x, ∇ φ x ∂volume = 0 :=
      integral_gradient_eq_zero_of_hasCompactSupport (hφ.1.of_le (by simp)) hφ.2.1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    change ∫ x, innerSL ℝ (pFlux p a) (∇ φ x) ∂volume = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint, hzero, map_zero]

theorem isPHarmonicFun_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) {Ω : Set E} (hΩ : IsOpen Ω) (a : E) (b : ℝ) :
    IsPHarmonicFun p Ω (fun x => ⟪a, x⟫ + b) :=
  (isPHarmonic_affine p hΩ a b).isPHarmonicFun

theorem isPHarmonic_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) {Ω : Set E} (hΩ : IsOpen Ω) (b : ℝ) :
    IsPHarmonic p Ω (fun _ => b) (fun _ => 0) := by
  simpa using isPHarmonic_affine p hΩ 0 b

/-! ### 2. Locality -/

/-- Restriction to a smaller subset `Ω' ⊆ Ω` (with `Ω` open). -/
theorem IsPHarmonic.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω Ω' : Set E}
    (hΩ : IsOpen Ω) (hsub : Ω' ⊆ Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g) :
    IsPHarmonic p Ω' u g := by
  refine ⟨h.hasWeakGrad.mono hΩ hsub, h.locallyIntegrableOn_norm_rpow.mono_set hsub, ?_⟩
  intro φ hφ
  have h1 :
      ∫ x in Ω, ⟪pFlux p (g x), ∇ φ x⟫ = ∫ x in Ω', ⟪pFlux p (g x), ∇ φ x⟫ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hsub fun x hx => ?_
    have hxt : x ∉ tsupport φ := fun hmem => hx.2 (hφ.2.2 hmem)
    simp [gradient_eq_zero_of_notMem_tsupport hxt]
  rw [← h1]
  exact h.integral_pFlux_inner_gradient_eq_zero φ (hφ.mono hsub)

theorem IsPHarmonicFun.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω Ω' : Set E}
    (hΩ : IsOpen Ω) (hsub : Ω' ⊆ Ω) {u : E → ℝ} (h : IsPHarmonicFun p Ω u) :
    IsPHarmonicFun p Ω' u :=
  let ⟨g, hg⟩ := h
  ⟨g, hg.mono hΩ hsub⟩

/-- Changing `u` and `g` on a null set (or outside `Ω`) preserves weak `p`-harmonicity. -/
theorem IsPHarmonic.congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    {u u' : E → ℝ} {g g' : E → E}
    (hu : u =ᵐ[volume.restrict Ω] u') (hg : g =ᵐ[volume.restrict Ω] g')
    (h : IsPHarmonic p Ω u g) : IsPHarmonic p Ω u' g' := by
  refine ⟨?_, ?_, ?_⟩
  · exact h.hasWeakGrad.congr hu (hg.mono fun x hx => by simp [hx])
  · exact h.locallyIntegrableOn_norm_rpow.congr (hg.mono fun x hx => by simp [hx])
  · intro φ hφ
    have hint :
        (fun x => ⟪pFlux p (g' x), ∇ φ x⟫) =ᵐ[volume.restrict Ω]
          fun x => ⟪pFlux p (g x), ∇ φ x⟫ :=
      hg.symm.mono fun x hx => by simp [hx]
    rw [integral_congr_ae hint]
    exact h.integral_pFlux_inner_gradient_eq_zero φ hφ

theorem IsPHarmonicFun.congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    {u u' : E → ℝ} (hu : u =ᵐ[volume.restrict Ω] u') (h : IsPHarmonicFun p Ω u) :
    IsPHarmonicFun p Ω u' :=
  let ⟨g, hg⟩ := h
  ⟨g, hg.congr hu Filter.EventuallyEq.rfl⟩

theorem IsPHarmonic.congr_eqOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u u' : E → ℝ} {g g' : E → E}
    (hu : Set.EqOn u u' Ω) (hg : Set.EqOn g g' Ω) (h : IsPHarmonic p Ω u g) :
    IsPHarmonic p Ω u' g' :=
  h.congr ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hu))
    ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hg))

theorem IsPHarmonicFun.congr_eqOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u u' : E → ℝ} (hu : Set.EqOn u u' Ω) (h : IsPHarmonicFun p Ω u) :
    IsPHarmonicFun p Ω u' :=
  let ⟨g, hg⟩ := h
  ⟨g, hg.congr_eqOn hΩ hu (fun _ _ => rfl)⟩

/-! ### 3. Gluing -/

private lemma locallyIntegrableOn_iUnion_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [MeasurableSpace E] {ι : Type*}
    {Ω : ι → Set E} (hΩ : ∀ i, IsOpen (Ω i)) {f : E → F} {μ : Measure E}
    (h : ∀ i, LocallyIntegrableOn f (Ω i) μ) : LocallyIntegrableOn f (⋃ i, Ω i) μ := by
  intro x hx
  rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
  have hU : IsOpen (⋃ j, Ω j) := isOpen_iUnion hΩ
  rw [hU.nhdsWithin_eq hx]
  have h1 := h i x hxi
  rwa [(hΩ i).nhdsWithin_eq hxi] at h1

/-- Gluing along a monotone sequence of open sets (no `1 < p` restriction needed). -/
theorem IsPHarmonic.iUnion_of_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : ℕ → Set E}
    (hΩ : ∀ k, IsOpen (Ω k)) (hmono : Monotone Ω) {u : E → ℝ} {g : E → E}
    (h : ∀ k, IsPHarmonic p (Ω k) u g) : IsPHarmonic p (⋃ k, Ω k) u g := by
  have hloc_u : LocallyIntegrableOn u (⋃ k, Ω k) volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun k => (h k).hasWeakGrad.1
  have hloc_g : LocallyIntegrableOn (fun x => InnerProductSpace.toDual ℝ E (g x))
      (⋃ k, Ω k) volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun k => (h k).hasWeakGrad.2.1
  have hloc_rpow : LocallyIntegrableOn (fun x => ‖g x‖ ^ p) (⋃ k, Ω k) volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun k => (h k).locallyIntegrableOn_norm_rpow
  have hU_meas : MeasurableSet (⋃ k, Ω k) := (isOpen_iUnion hΩ).measurableSet
  have cover_test : ∀ φ : E → ℝ, IsTestOn (⋃ k, Ω k) φ → ∃ N : ℕ, tsupport φ ⊆ Ω N := by
    intro φ hφ
    obtain ⟨S, hS⟩ := hφ.2.1.isCompact.elim_finite_subcover Ω hΩ hφ.2.2
    refine ⟨S.sup id, hS.trans ?_⟩
    exact Set.iUnion₂_subset fun k hk => hmono (Finset.le_sup (f := id) hk)
  refine ⟨⟨hloc_u, hloc_g, fun φ hφ v => ?_⟩, hloc_rpow, fun φ hφ => ?_⟩
  · obtain ⟨N, hN⟩ := cover_test φ hφ
    have hφN : IsTestOn (Ω N) φ := ⟨hφ.1, hφ.2.1, hN⟩
    have hsub : Ω N ⊆ ⋃ k, Ω k := Set.subset_iUnion Ω N
    have e1 : ∫ x in ⋃ k, Ω k, u x * fderiv ℝ φ x v = ∫ x in Ω N, u x * fderiv ℝ φ x v :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_meas hsub fun x hx => by
        simp [IsTestOn.fderiv_apply_eq_zero (fun hmem => hx.2 (hN hmem)) v]
    have e2 :
        ∫ x in ⋃ k, Ω k, InnerProductSpace.toDual ℝ E (g x) v * φ x =
          ∫ x in Ω N, InnerProductSpace.toDual ℝ E (g x) v * φ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_meas hsub fun x hx => by
        have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx.2 (hN hmem)
        simp [this]
    rw [e1, e2]
    exact (h N).hasWeakGrad.2.2 φ hφN v
  · obtain ⟨N, hN⟩ := cover_test φ hφ
    have hφN : IsTestOn (Ω N) φ := ⟨hφ.1, hφ.2.1, hN⟩
    have hsub : Ω N ⊆ ⋃ k, Ω k := Set.subset_iUnion Ω N
    have e1 : ∫ x in ⋃ k, Ω k, ⟪pFlux p (g x), ∇ φ x⟫ = ∫ x in Ω N, ⟪pFlux p (g x), ∇ φ x⟫ :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_meas hsub fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport fun hmem => hx.2 (hN hmem)]
    rw [e1]
    exact (h N).integral_pFlux_inner_gradient_eq_zero φ hφN

private lemma exists_test_partition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {Ω : ι → Set E} (hΩ : ∀ i, IsOpen (Ω i))
    {φ : E → ℝ} (hφ : IsTestOn (⋃ i, Ω i) φ) :
    ∃ (S : Finset ι) (φᵢ : ↥S → E → ℝ),
      (∀ i : ↥S, IsTestOn (Ω i.1) (φᵢ i)) ∧
      (∀ x : E, φ x = ∑ i : ↥S, φᵢ i x) ∧
      (∀ x v : E, fderiv ℝ φ x v = ∑ i : ↥S, fderiv ℝ (φᵢ i) x v) ∧
      (∀ x : E, ∇ φ x = ∑ i : ↥S, ∇ (φᵢ i) x) := by
  obtain ⟨S, hS⟩ := hφ.2.1.isCompact.elim_finite_subcover Ω hΩ hφ.2.2
  have hcover : tsupport φ ⊆ ⋃ i : ↥S, Ω i.1 := fun x hx => by
    rcases Set.mem_iUnion₂.1 (hS hx) with ⟨i, hiS, hi⟩
    exact Set.mem_iUnion.2 ⟨⟨i, hiS⟩, hi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport φ) (fun i : ↥S => Ω i.1) (fun i => hΩ i.1) hcover
  let φᵢ : ↥S → E → ℝ := fun i x => ρ i x * φ x
  have hφᵢ_test : ∀ i : ↥S, IsTestOn (Ω i.1) (φᵢ i) := fun i =>
    ⟨(contMDiff_iff_contDiff.mp (ρ i).contMDiff).mul hφ.1, hφ.2.1.mul_left,
      (tsupport_mul_subset_left (f := fun x => ρ i x) (g := φ)).trans (hρ i)⟩
  have hφ_sum : ∀ x : E, φ x = ∑ i : ↥S, φᵢ i x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have hs1 : ∑ i : ↥S, ρ i x = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one hx
      dsimp only [φᵢ]
      rw [← Finset.sum_mul, hs1, one_mul]
    · simp [φᵢ, image_eq_zero_of_notMem_tsupport hx]
  have hfderiv_sum : ∀ x v : E, fderiv ℝ φ x v = ∑ i : ↥S, fderiv ℝ (φᵢ i) x v := fun x v => by
    have hfd : HasFDerivAt (fun y => ∑ i : ↥S, φᵢ i y) (∑ i : ↥S, fderiv ℝ (φᵢ i) x) x :=
      HasFDerivAt.fun_sum fun i _ => ((hφᵢ_test i).1.differentiable (by simp) x).hasFDerivAt
    have heq : (fun y => ∑ i : ↥S, φᵢ i y) = φ := funext fun y => (hφ_sum y).symm
    rw [heq] at hfd
    rw [hfd.fderiv, sum_apply]
  have hgrad_sum : ∀ x : E, ∇ φ x = ∑ i : ↥S, ∇ (φᵢ i) x := fun x => by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, sum_inner, hfderiv_sum x v]
    simp only [inner_gradient_left]
  exact ⟨S, φᵢ, hφᵢ_test, hφ_sum, hfderiv_sum, hgrad_sum⟩

/-- Arbitrary open-cover gluing with a common weak gradient (`1 < p`), using a smooth partition of
unity subordinate to a finite subcover of `tsupport φ`. -/
theorem IsPHarmonic.iUnion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} {p : ℝ}
    (hp : 1 < p) {Ω : ι → Set E} (hΩ : ∀ i, IsOpen (Ω i)) {u : E → ℝ} {g : E → E}
    (h : ∀ i, IsPHarmonic p (Ω i) u g) : IsPHarmonic p (⋃ i, Ω i) u g := by
  let U : Set E := ⋃ i, Ω i
  have hU_open : IsOpen U := isOpen_iUnion hΩ
  have hloc_u : LocallyIntegrableOn u U volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun i => (h i).hasWeakGrad.1
  have hloc_g : LocallyIntegrableOn (fun x => InnerProductSpace.toDual ℝ E (g x)) U volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun i => (h i).hasWeakGrad.2.1
  have hloc_rpow : LocallyIntegrableOn (fun x => ‖g x‖ ^ p) U volume :=
    locallyIntegrableOn_iUnion_of_isOpen hΩ fun i => (h i).locallyIntegrableOn_norm_rpow
  have hwg : HasWeakGradOn U u g := by
    refine ⟨hloc_u, hloc_g, fun φ hφ v => ?_⟩
    obtain ⟨S, φᵢ, hφᵢ, hsum, hfd, _⟩ := exists_test_partition hΩ hφ
    have eL : (fun x => u x * fderiv ℝ φ x v) = fun x => ∑ i : ↥S, u x * fderiv ℝ (φᵢ i) x v := by
      ext x; rw [hfd x v, Finset.mul_sum]
    have eR : (fun x => InnerProductSpace.toDual ℝ E (g x) v * φ x) =
        fun x => ∑ i : ↥S, InnerProductSpace.toDual ℝ E (g x) v * φᵢ i x := by
      ext x; conv_lhs => rw [hsum x, Finset.mul_sum]
    have intL : ∀ i : ↥S, IntegrableOn (fun x => u x * fderiv ℝ (φᵢ i) x v) U volume := fun i =>
      integrableOn_mul_of_support hU_open hloc_u ((hφᵢ i).continuous_fderiv_apply v)
        ((hφᵢ i).hasCompactSupport_fderiv_apply v)
        (((hφᵢ i).tsupport_fderiv_apply_subset v).trans (Set.subset_iUnion Ω i.1))
    have intR : ∀ i : ↥S,
        IntegrableOn (fun x => InnerProductSpace.toDual ℝ E (g x) v * φᵢ i x) U volume := fun i =>
      integrableOn_mul_of_support hU_open
        ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hloc_g)
        (hφᵢ i).continuous (hφᵢ i).2.1 ((hφᵢ i).2.2.trans (Set.subset_iUnion Ω i.1))
    rw [eL, eR, integral_finsetSum _ fun i _ => intL i, integral_finsetSum _ fun i _ => intR i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s1 : ∫ x in U, u x * fderiv ℝ (φᵢ i) x v = ∫ x in Ω i.1, u x * fderiv ℝ (φᵢ i) x v :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_open.measurableSet
        (Set.subset_iUnion Ω i.1) fun x hx => by
          simp [IsTestOn.fderiv_apply_eq_zero (fun hm => hx.2 ((hφᵢ i).2.2 hm)) v]
    have s2 : ∫ x in U, InnerProductSpace.toDual ℝ E (g x) v * φᵢ i x =
        ∫ x in Ω i.1, InnerProductSpace.toDual ℝ E (g x) v * φᵢ i x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_open.measurableSet
        (Set.subset_iUnion Ω i.1) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hx.2 ((hφᵢ i).2.2 hm)]
    rw [s1, s2]
    exact (h i.1).hasWeakGrad.2.2 (φᵢ i) (hφᵢ i) v
  refine ⟨hwg, hloc_rpow, fun φ hφ => ?_⟩
  obtain ⟨S, φᵢ, hφᵢ, _, _, hgrad⟩ := exists_test_partition hΩ hφ
  have eF : (fun x => ⟪pFlux p (g x), ∇ φ x⟫) = fun x => ∑ i : ↥S, ⟪pFlux p (g x), ∇ (φᵢ i) x⟫ := by
    ext x; rw [hgrad x, inner_sum]
  have intF : ∀ i : ↥S, IntegrableOn (fun x => ⟪pFlux p (g x), ∇ (φᵢ i) x⟫) U volume := fun i =>
    ((h i.1).integrableOn_inner_pFlux_gradient hp (hΩ i.1) (hφᵢ i)).of_forall_sdiff_eq_zero
      hU_open.measurableSet fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport fun hm => hx.2 ((hφᵢ i).2.2 hm)]
  rw [eF, integral_finsetSum _ fun i _ => intF i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have sF : ∫ x in U, ⟪pFlux p (g x), ∇ (φᵢ i) x⟫ =
      ∫ x in Ω i.1, ⟪pFlux p (g x), ∇ (φᵢ i) x⟫ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU_open.measurableSet
      (Set.subset_iUnion Ω i.1) fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport fun hm => hx.2 ((hφᵢ i).2.2 hm)]
  rw [sF]
  exact (h i.1).integral_pFlux_inner_gradient_eq_zero (φᵢ i) (hφᵢ i)

/-- Arbitrary open-cover gluing for `IsPHarmonicFun` (`1 < p`), pasting local weak gradients over
a countable subcover using uniqueness on overlaps. -/
theorem IsPHarmonicFun.iUnion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} {p : ℝ}
    (hp : 1 < p) {Ω : ι → Set E} (hΩ : ∀ i, IsOpen (Ω i)) {u : E → ℝ}
    (h : ∀ i, IsPHarmonicFun p (Ω i) u) : IsPHarmonicFun p (⋃ i, Ω i) u := by
  classical
  let U : Set E := ⋃ i, Ω i
  by_cases hU : U.Nonempty
  · choose gᵢ hgᵢ using h
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable Ω hΩ
    have hT_ne : T.Nonempty := by
      dsimp only [U] at hU
      rcases hU with ⟨x, hx⟩
      rw [← hT_eq] at hx
      rcases Set.mem_iUnion₂.1 hx with ⟨i, hiT, _⟩
      exact ⟨i, hiT⟩
    obtain ⟨seq, hseq_eq⟩ := hT_count.exists_eq_range hT_ne
    have hseq_cover : (⋃ k : ℕ, Ω (seq k)) = U := by
      dsimp only [U]
      rw [← hT_eq, hseq_eq]
      ext x
      simp [Set.mem_iUnion]
    let g : E → E := fun x =>
      if hx : ∃ k : ℕ, x ∈ Ω (seq k) then gᵢ (seq (Nat.find hx)) x else 0
    have hg_ae : ∀ i : ι, gᵢ i =ᵐ[volume.restrict (Ω i)] g := by
      intro i
      have huniq : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure E),
          x ∈ Ω i ∩ Ω (seq k) → gᵢ i x = gᵢ (seq k) x := fun k => by
        have hinter : IsOpen (Ω i ∩ Ω (seq k)) := (hΩ i).inter (hΩ (seq k))
        have hwg1 : HasWeakGradOn (Ω i ∩ Ω (seq k)) u (gᵢ i) :=
          ((hgᵢ i).mono (hΩ i) Set.inter_subset_left).hasWeakGrad
        have hwg2 : HasWeakGradOn (Ω i ∩ Ω (seq k)) u (gᵢ (seq k)) :=
          ((hgᵢ (seq k)).mono (hΩ (seq k)) Set.inter_subset_right).hasWeakGrad
        exact hwg1.unique hinter hwg2
      rw [Filter.EventuallyEq, ae_restrict_iff' (hΩ i).measurableSet]
      filter_upwards [ae_all_iff.2 huniq] with x hxall hxi
      have hxU : x ∈ U := Set.mem_iUnion.2 ⟨i, hxi⟩
      rw [← hseq_cover] at hxU
      have hex : ∃ k : ℕ, x ∈ Ω (seq k) := Set.mem_iUnion.1 hxU
      have hk0 : x ∈ Ω (seq (Nat.find hex)) := Nat.find_spec hex
      have hdg : g x = gᵢ (seq (Nat.find hex)) x := by simp only [g, hex, ↓reduceDIte]
      rw [hdg]
      exact hxall (Nat.find hex) ⟨hxi, hk0⟩
    refine ⟨g, IsPHarmonic.iUnion hp hΩ fun i => ?_⟩
    exact (hgᵢ i).congr Filter.EventuallyEq.rfl (hg_ae i)
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    refine ⟨fun _ => 0, ?_⟩
    change IsPHarmonic p U u (fun _ => 0)
    rw [hU]
    refine ⟨⟨by simp [LocallyIntegrableOn], by simp [LocallyIntegrableOn], fun φ hφ v => by simp⟩,
      by simp [LocallyIntegrableOn], fun φ hφ => by simp⟩

/-! ### 4. Invariances -/

theorem pFlux_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p a : ℝ) (ξ : E) : pFlux p (a • ξ) = (|a| ^ (p - 2) * a) • pFlux p ξ := by
  simp only [pFlux, norm_smul, Real.norm_eq_abs, smul_smul]
  rw [Real.mul_rpow (abs_nonneg a) (norm_nonneg ξ)]
  congr 1
  ring

theorem pFlux_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (L : E ≃ₗᵢ[ℝ] E) (ξ : E) : pFlux p (L ξ) = L (pFlux p ξ) := by
  simp only [pFlux, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_smul]

/-- Scaling the values `x ↦ a * u x + b` preserves weak `p`-harmonicity with weak gradient
`fun x => a • g x`. -/
theorem IsPHarmonic.affine_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g) (a b : ℝ) :
    IsPHarmonic p Ω (fun x => a * u x + b) (fun x => a • g x) := by
  have hconst : HasWeakGradOn Ω (fun _ => b) (fun _ => 0) := (isPHarmonic_const p hΩ b).hasWeakGrad
  have hwg : HasWeakGradOn Ω (fun x => a * u x + b) (fun x => a • g x) := by
    have h1 := h.hasWeakGrad.smul a
    have h2 := h1.add hΩ hconst
    have hEq1 : ((a • u) + (fun _ => b)) = fun x => a * u x + b := rfl
    have hEq2 :
        (a • (fun x => InnerProductSpace.toDual ℝ E (g x)) +
          fun _ => InnerProductSpace.toDual ℝ E (0 : E)) =
          fun x => InnerProductSpace.toDual ℝ E (a • g x) := by
      ext x v
      simp
    unfold HasWeakGradOn
    simpa only [hEq1, hEq2] using h2
  have hrpow : LocallyIntegrableOn (fun x => ‖a • g x‖ ^ p) Ω volume := by
    have hEq : (fun x => ‖a • g x‖ ^ p) = (|a| ^ p) • fun x => ‖g x‖ ^ p := by
      ext x
      simp [norm_smul, Real.mul_rpow (abs_nonneg a) (norm_nonneg _)]
    rw [hEq]
    exact h.locallyIntegrableOn_norm_rpow.smul (|a| ^ p)
  refine ⟨hwg, hrpow, fun φ hφ => ?_⟩
  have hEq : (fun x => ⟪pFlux p (a • g x), ∇ φ x⟫) =
      fun x => (|a| ^ (p - 2) * a) * ⟪pFlux p (g x), ∇ φ x⟫ := by
    ext x
    rw [pFlux_smul, real_inner_smul_left]
  rw [hEq, integral_const_mul, h.integral_pFlux_inner_gradient_eq_zero φ hφ, mul_zero]

theorem IsPHarmonicFun.affine_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (h : IsPHarmonicFun p Ω u) (a b : ℝ) :
    IsPHarmonicFun p Ω (fun x => a * u x + b) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => a • g x, hg.affine_value hΩ a b⟩

private noncomputable def similarityEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : r ≠ 0) (L : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] E :=
  L.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr))

private noncomputable def similarityHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) {r : ℝ} (hr : r ≠ 0) (L : E ≃ₗᵢ[ℝ] E) : E ≃ₜ E where
  toFun x := x₀ + r • L x
  invFun y := L.symm (r⁻¹ • (y - x₀))
  left_inv x := by simp [hr]
  right_inv y := by simp [hr]
  continuous_toFun := continuous_const.add (continuous_const.smul L.continuous)
  continuous_invFun :=
    L.symm.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))

private lemma measurePreserving_similarity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x₀ : E) {r : ℝ} (hr : r ≠ 0) (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (similarityHomeomorph x₀ hr L) volume
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume) := by
  have h1 : MeasurePreserving L volume volume := L.measurePreserving
  have h2 : MeasurePreserving (fun y : E => r • y) volume
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume) :=
    ⟨(continuous_const_smul r).measurable, Measure.map_addHaar_smul volume hr⟩
  have h3 : MeasurePreserving (fun y : E => x₀ + y)
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume)
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume) :=
    (measurePreserving_add_left (volume : Measure E) x₀).smul_measure _
  exact h3.comp (h2.comp h1)

private lemma locallyIntegrableOn_comp_similarity {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω) (x₀ : E) {r : ℝ}
    (hr : r ≠ 0) (L : E ≃ₗᵢ[ℝ] E) {f : E → F} (hf : LocallyIntegrableOn f Ω volume) :
    LocallyIntegrableOn (fun x => f (x₀ + r • L x)) {x | x₀ + r • L x ∈ Ω} volume := by
  let T := similarityHomeomorph x₀ hr L
  have hmp := measurePreserving_similarity x₀ hr L
  have hpre_open : IsOpen (T ⁻¹' Ω) := hΩ.preimage T.continuous
  intro x hx
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hpre_open hx
  have hK_mem : K ∈ 𝓝[T ⁻¹' Ω] x := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hK_int)
  refine ⟨K, hK_mem, ?_⟩
  have hTK_comp : IsCompact (T '' K) := hK_comp.image T.continuous
  have hTK_sub : T '' K ⊆ Ω := by
    rintro y ⟨z, hz, rfl⟩
    exact hK_sub hz
  have hfTK : IntegrableOn f (T '' K) volume := hf.integrableOn_compact_subset hTK_sub hTK_comp
  have hfTK_smul : IntegrableOn f (T '' K)
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume) := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact hfTK.smul_measure ENNReal.ofReal_ne_top
  have hpre_eq : T ⁻¹' (T '' K) = K := T.injective.preimage_image K
  have hcomp := (hmp.integrableOn_comp_preimage T.measurableEmbedding).mpr hfTK_smul
  rwa [hpre_eq] at hcomp

/-- General similarity invariance: `x ↦ u (x₀ + r • L x)` (`r ≠ 0`, `L : E ≃ₗᵢ[ℝ] E`) is weakly
`p`-harmonic on `{x | x₀ + r • L x ∈ Ω}` with weak gradient
`fun x => r • L.symm (g (x₀ + r • L x))`. -/
theorem IsPHarmonic.comp_similarity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g) (x₀ : E) {r : ℝ}
    (hr : r ≠ 0) (L : E ≃ₗᵢ[ℝ] E) :
    IsPHarmonic p {x | x₀ + r • L x ∈ Ω} (fun x => u (x₀ + r • L x))
      (fun x => r • L.symm (g (x₀ + r • L x))) := by
  let T := similarityHomeomorph x₀ hr L
  let A : E ≃L[ℝ] E := similarityEquiv r hr L
  have hmp := measurePreserving_similarity x₀ hr L
  have hA : ∀ x : E, A x = r • L x := fun _ => rfl
  have hloc_u : LocallyIntegrableOn (fun x => u (x₀ + r • L x)) {x | x₀ + r • L x ∈ Ω} volume :=
    locallyIntegrableOn_comp_similarity hΩ x₀ hr L h.hasWeakGrad.1
  have hloc_g : LocallyIntegrableOn
      (fun x => InnerProductSpace.toDual ℝ E (r • L.symm (g (x₀ + r • L x))))
      {x | x₀ + r • L x ∈ Ω} volume := by
    let M : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
      (toDualCLM E).comp ((r • (L.symm.toContinuousLinearEquiv : E →L[ℝ] E)).comp (fromDualCLM E))
    have hcomp := locallyIntegrableOn_comp_similarity hΩ x₀ hr L h.hasWeakGrad.2.1
    simpa [M, toDualCLM, fromDualCLM, Function.comp_def] using M.locallyIntegrableOn_comp hcomp
  have hloc_rpow : LocallyIntegrableOn (fun x => ‖r • L.symm (g (x₀ + r • L x))‖ ^ p)
      {x | x₀ + r • L x ∈ Ω} volume := by
    have hEq : (fun x => ‖r • L.symm (g (x₀ + r • L x))‖ ^ p) =
        (|r| ^ p) • fun x => ‖g (x₀ + r • L x)‖ ^ p := by
      ext x
      simp [norm_smul, L.symm.norm_map, Real.mul_rpow (abs_nonneg r) (norm_nonneg _)]
    rw [hEq]
    exact (locallyIntegrableOn_comp_similarity hΩ x₀ hr L
      h.locallyIntegrableOn_norm_rpow).smul (|r| ^ p)
  have hAdj : ∀ w : E, ContinuousLinearMap.adjoint (A : E →L[ℝ] E) w = r • L.symm w := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, hA,
      real_inner_smul_right, real_inner_smul_left, ← L.inner_map_map (L.symm w) v,
      L.apply_symm_apply]
  have setInt_T : ∀ (F : E → ℝ),
      ∫ x in {x | x₀ + r • L x ∈ Ω}, F (x₀ + r • L x) =
        |(r ^ Module.finrank ℝ E)⁻¹| • ∫ y in Ω, F y := fun F => by
    change ∫ x in T ⁻¹' Ω, F (T x) = _
    rw [hmp.setIntegral_preimage_emb T.measurableEmbedding F Ω, Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨⟨hloc_u, hloc_g, fun φ hφ v => ?_⟩, hloc_rpow, fun φ hφ => ?_⟩
  · let ψ : E → ℝ := fun y => φ (A.symm (y - x₀))
    have hψ : IsTestOn Ω ψ := isTestOn_comp_affineInv x₀ A hφ
    have hfd_eq : ∀ x : E, fderiv ℝ φ x v = r * fderiv ℝ ψ (x₀ + r • L x) (L v) := fun x => by
      have hfd := fderiv_eq_fderiv_comp_affineInv x₀ A ((hφ.1.differentiable (by simp)) x)
      have h1 := DFunLike.congr_fun hfd v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA] at h1
      rw [h1, map_smul, smul_eq_mul]
    have hφ_eq : ∀ x : E, φ x = ψ (x₀ + r • L x) := fun x => by
      dsimp only [ψ]
      rw [← hA x]
      simp
    have hdual_eq : ∀ x : E, InnerProductSpace.toDual ℝ E (r • L.symm (g (x₀ + r • L x))) v =
        r * InnerProductSpace.toDual ℝ E (g (x₀ + r • L x)) (L v) := fun x => by
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      congr 1
      rw [← L.inner_map_map (L.symm _) v, L.apply_symm_apply]
    have eL : (fun x => u (x₀ + r • L x) * fderiv ℝ φ x v) =
        fun x => r * (u (x₀ + r • L x) * fderiv ℝ ψ (x₀ + r • L x) (L v)) := by
      ext x; rw [hfd_eq x]; ring
    have eR : (fun x => InnerProductSpace.toDual ℝ E (r • L.symm (g (x₀ + r • L x))) v * φ x) =
        fun x =>
          r * (InnerProductSpace.toDual ℝ E (g (x₀ + r • L x)) (L v) * ψ (x₀ + r • L x)) := by
      ext x; rw [hdual_eq x, hφ_eq x]; ring
    rw [eL, eR, integral_const_mul, integral_const_mul]
    rw [setInt_T (fun y => u y * fderiv ℝ ψ y (L v)),
      setInt_T (fun y => InnerProductSpace.toDual ℝ E (g y) (L v) * ψ y)]
    simp only [smul_eq_mul]
    rw [h.hasWeakGrad.2.2 ψ hψ (L v)]
    ring
  · let ψ : E → ℝ := fun y => φ (A.symm (y - x₀))
    have hψ : IsTestOn Ω ψ := isTestOn_comp_affineInv x₀ A hφ
    have hgrad_eq : ∀ x : E, ∇ φ x = r • L.symm (∇ ψ (x₀ + r • L x)) := fun x => by
      have hg := gradient_eq_adjoint_gradient_comp_affineInv x₀ A
        ((hφ.1.differentiable (by simp)) x)
      rw [hg, hAdj]
      rfl
    have hEq : (fun x => ⟪pFlux p (r • L.symm (g (x₀ + r • L x))), ∇ φ x⟫) =
        fun x => (|r| ^ (p - 2) * r * r) *
          ⟪pFlux p (g (x₀ + r • L x)), ∇ ψ (x₀ + r • L x)⟫ := by
      ext x
      rw [hgrad_eq x, pFlux_smul, pFlux_linearIsometryEquiv, real_inner_smul_left,
        real_inner_smul_right, L.symm.inner_map_map]
      ring
    rw [hEq, integral_const_mul, setInt_T (fun y => ⟪pFlux p (g y), ∇ ψ y⟫),
      h.integral_pFlux_inner_gradient_eq_zero ψ hψ, smul_zero, mul_zero]

theorem IsPHarmonic.comp_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g) (x₀ : E) :
    IsPHarmonic p {x | x₀ + x ∈ Ω} (fun x => u (x₀ + x)) (fun x => g (x₀ + x)) := by
  have hsym : ∀ y : E, (LinearIsometryEquiv.refl ℝ E).symm y = y := fun _ => rfl
  simpa [hsym] using h.comp_similarity hΩ x₀ one_ne_zero (LinearIsometryEquiv.refl ℝ E)

theorem IsPHarmonic.comp_dilation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g) (x₀ : E) {r : ℝ}
    (hr : r ≠ 0) :
    IsPHarmonic p {x | x₀ + r • x ∈ Ω} (fun x => u (x₀ + r • x))
      (fun x => r • g (x₀ + r • x)) := by
  have hsym : ∀ y : E, (LinearIsometryEquiv.refl ℝ E).symm y = y := fun _ => rfl
  simpa [hsym] using h.comp_similarity hΩ x₀ hr (LinearIsometryEquiv.refl ℝ E)

theorem IsPHarmonic.comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (h : IsPHarmonic p Ω u g)
    (L : E ≃ₗᵢ[ℝ] E) :
    IsPHarmonic p {x | L x ∈ Ω} (fun x => u (L x)) (fun x => L.symm (g (L x))) := by
  simpa using h.comp_similarity hΩ 0 one_ne_zero L

theorem IsPHarmonicFun.comp_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (h : IsPHarmonicFun p Ω u) (x₀ : E) :
    IsPHarmonicFun p {x | x₀ + x ∈ Ω} (fun x => u (x₀ + x)) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => g (x₀ + x), hg.comp_add_left hΩ x₀⟩

theorem IsPHarmonicFun.comp_dilation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (h : IsPHarmonicFun p Ω u) (x₀ : E) {r : ℝ} (hr : r ≠ 0) :
    IsPHarmonicFun p {x | x₀ + r • x ∈ Ω} (fun x => u (x₀ + r • x)) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => r • g (x₀ + r • x), hg.comp_dilation hΩ x₀ hr⟩

theorem IsPHarmonicFun.comp_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (h : IsPHarmonicFun p Ω u)
    (L : E ≃ₗᵢ[ℝ] E) :
    IsPHarmonicFun p {x | L x ∈ Ω} (fun x => u (L x)) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => L.symm (g (L x)), hg.comp_linearIsometryEquiv hΩ L⟩

/-! ### 5. Classical `C¹` and `C²` cases -/

/-- If `u` is `C¹` on `Ω` and `IsPHarmonic p Ω u g`, then `g = ∇ u` a.e. on `Ω`. -/
theorem IsPHarmonic.ae_eq_gradient_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (hu : ContDiffOn ℝ 1 u Ω)
    (h : IsPHarmonic p Ω u g) : g =ᵐ[volume.restrict Ω] ∇ u :=
  h.hasWeakGrad.unique_restrict hΩ (hasWeakGradOn_of_contDiffOn hΩ hu)

/-- If `u` is `C¹` on `Ω` and `IsPHarmonic p Ω u g`, then `IsPHarmonic p Ω u (∇ u)`. -/
theorem IsPHarmonic.of_contDiffOn_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {g : E → E} (hu : ContDiffOn ℝ 1 u Ω)
    (h : IsPHarmonic p Ω u g) : IsPHarmonic p Ω u (∇ u) :=
  h.congr Filter.EventuallyEq.rfl (h.ae_eq_gradient_of_contDiffOn hΩ hu)

/-- Divergence theorem against test functions on an open set `Ω`:
`∫ x in Ω, ⟪F x, ∇ φ x⟫ = -∫ x in Ω, divergence F x * φ x`. -/
theorem setIntegral_inner_gradient_eq_neg_divergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E} (hF : ContDiffOn ℝ 1 F Ω) {φ : E → ℝ}
    (hφ : IsTestOn Ω φ) :
    ∫ x in Ω, ⟪F x, ∇ φ x⟫ = -∫ x in Ω, divergence F x * φ x := by
  let b := stdOrthonormalBasis ℝ E
  have hY_cd : ∀ i, ContDiffOn ℝ 1 (fun x => φ x • b i) Ω := fun i =>
    (hφ.1.of_le (by simp)).contDiffOn.smul contDiffOn_const
  have hY_supp : ∀ i, HasCompactSupport (fun x => φ x • b i) := fun i =>
    hφ.2.1.smul_right
  have hY_tsupp : ∀ i, tsupport (fun x => φ x • b i) ⊆ Ω := fun i =>
    (tsupport_smul_subset_left φ (fun _ => b i)).trans hφ.2.2
  have hLHS_int : ∀ i, IntegrableOn (fun x => ⟪b i, fderiv ℝ F x (b i)⟫ * φ x) Ω volume := by
    intro i
    have hint := integrableOn_bilinear_fderiv_left_of_contDiffOn (innerSL ℝ (E := E))
      (μ := (volume : Measure E)) hΩ hF (hY_cd i) (hY_supp i) (hY_tsupp i) (b i)
    refine hint.congr_fun (fun x _ => ?_) hΩ.measurableSet
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, mul_comm]
  have hRHS_int : ∀ i, IntegrableOn (fun x => ⟪F x, b i⟫ * ⟪b i, ∇ φ x⟫) Ω volume := by
    intro i
    have hint := integrableOn_bilinear_fderiv_right_of_contDiffOn (innerSL ℝ (E := E))
      (μ := (volume : Measure E)) hΩ hF (hY_cd i) (hY_supp i) (hY_tsupp i) (b i)
    refine hint.congr_fun (fun x _ => ?_) hΩ.measurableSet
    dsimp only
    have hfd : fderiv ℝ (fun y => φ y • b i) x (b i) = ⟪b i, ∇ φ x⟫ • b i := by
      have hd : HasFDerivAt (fun y => φ y • b i) ((fderiv ℝ φ x).smulRight (b i)) x :=
        ((hφ.1.differentiable (by simp) x).hasFDerivAt).smul_const (b i)
      rw [hd.fderiv, ContinuousLinearMap.smulRight_apply,
        ← inner_gradient_left (f := φ) (x := x) (y := b i), real_inner_comm (b i) (∇ φ x)]
    rw [innerSL_apply_apply, hfd, real_inner_smul_right, mul_comm]
  have h_ibp : ∀ i,
      ∫ x in Ω, ⟪F x, b i⟫ * ⟪b i, ∇ φ x⟫ =
        -∫ x in Ω, ⟪b i, fderiv ℝ F x (b i)⟫ * φ x := fun i => by
    have key := setIntegral_inner_fderiv_left_eq_neg_right_of_contDiffOn
      (μ := (volume : Measure E)) hΩ hF (hY_cd i) (hY_supp i) (hY_tsupp i) (b i)
    have eL : (fun x => ⟪fderiv ℝ F x (b i), φ x • b i⟫) =
        fun x => ⟪b i, fderiv ℝ F x (b i)⟫ * φ x := by
      ext x; rw [real_inner_smul_right, real_inner_comm, mul_comm]
    have eR : (fun x => ⟪F x, fderiv ℝ (fun y => φ y • b i) x (b i)⟫) =
        fun x => ⟪F x, b i⟫ * ⟪b i, ∇ φ x⟫ := by
      ext x
      have hd : HasFDerivAt (fun y => φ y • b i) ((fderiv ℝ φ x).smulRight (b i)) x :=
        ((hφ.1.differentiable (by simp) x).hasFDerivAt).smul_const (b i)
      rw [hd.fderiv, ContinuousLinearMap.smulRight_apply, real_inner_smul_right,
        ← inner_gradient_left (f := φ) (x := x) (y := b i), real_inner_comm (b i) (∇ φ x),
        mul_comm]
    rw [eL, eR] at key
    linarith
  have eSum1 : (fun x => ⟪F x, ∇ φ x⟫) =
      fun x => ∑ i, ⟪F x, b i⟫ * ⟪b i, ∇ φ x⟫ := by
    ext x
    exact (b.sum_inner_mul_inner (F x) (∇ φ x)).symm
  have eSum2 : (fun x => divergence F x * φ x) =
      fun x => ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫ * φ x := by
    ext x
    rw [divergence_eq_sum F x, Finset.sum_mul]
  rw [eSum1, eSum2, integral_finsetSum _ fun i _ => hRHS_int i,
    integral_finsetSum _ fun i _ => hLHS_int i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h_ibp i

/-- If `u` is `C²` on `Ω` with `∇ u ≠ 0` and `div (pFlux p (∇ u)) = 0` pointwise on `Ω`, then
`IsPHarmonic p Ω u (∇ u)`. -/
theorem isPHarmonic_of_contDiffOn_two_divergence_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hgrad_ne : ∀ x ∈ Ω, ∇ u x ≠ 0)
    (hdiv : ∀ x ∈ Ω, divergence (fun y => pFlux p (∇ u y)) x = 0) :
    IsPHarmonic p Ω u (∇ u) := by
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_cast)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd
  have hrpow_cont : ContinuousOn (fun x => ‖∇ u x‖ ^ p) Ω := fun x hx =>
    (((continuous_norm.continuousAt).comp (hgrad_cd.continuousOn.continuousAt
      (hΩ.mem_nhds hx))).rpow_const
        (Or.inl (norm_ne_zero_iff.2 (hgrad_ne x hx)))).continuousWithinAt
  have hflux_cd : ContDiffOn ℝ 1 (fun y => pFlux p (∇ u y)) Ω := fun x hx =>
    (contDiffAt_pFlux p (hgrad_ne x hx) 1).comp_contDiffWithinAt x (hgrad_cd x hx)
  refine ⟨hasWeakGradOn_of_contDiffOn hΩ hu1, hrpow_cont.locallyIntegrableOn hΩ.measurableSet, ?_⟩
  intro φ hφ
  rw [setIntegral_inner_gradient_eq_neg_divergence hΩ hflux_cd hφ]
  have hz : ∫ x in Ω, divergence (fun y => pFlux p (∇ u y)) x * φ x = ∫ x in Ω, (0 : ℝ) :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx => by simp [hdiv x hx]
  simp [hz]

theorem isPHarmonicFun_of_contDiffOn_two_divergence_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hgrad_ne : ∀ x ∈ Ω, ∇ u x ≠ 0)
    (hdiv : ∀ x ∈ Ω, divergence (fun y => pFlux p (∇ u y)) x = 0) :
    IsPHarmonicFun p Ω u :=
  (isPHarmonic_of_contDiffOn_two_divergence_eq_zero hΩ hu hgrad_ne hdiv).isPHarmonicFun

end PDEBase.Elliptic
