/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityLp
import AnalysisBase.BoundedVariation.BVApproximate
import AnalysisBase.BoundedVariation.StructureTheorem
import AnalysisBase.BoundedVariation.BVWeakGradient
import AnalysisBase.Spec.Lp.Approximate

/-!
# Differentiability and approximate differentiability of `BV_loc` functions

Evans–Gariepy, revised edition, Section 6.1.1 (Theorem 6.1, printed pp. 257–260) and
Section 6.1.3 (Theorem 6.4 with its Remarks (i) and (ii), printed pp. 263–265). This is the
solution of the challenge `Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean`.

The proof of Theorem 6.1 follows the printed one: good points (Step 1,
`BVDifferentiabilityGoodPoints`), the mollification and the ray formula (Steps 2 and 3,
`BVMollifiedDerivative`, `BVMollifiedKernel`, `BVRayFormula`, `BVMollifiedPairing`), the limit
`ε → 0` and the supremum over test functions (Step 4, `BVDifferentiabilityL1`, `BVDuality`) and
the Poincaré inequality (last paragraph, `BVDifferentiabilityVariation`,
`BVDifferentiabilityLp`). Theorem 6.4 and its Remark (i) follow from the `L¹` form by the
Chebyshev argument of `BVApproximate`, in every dimension.

## Departures from the printed proof

* The printed proof takes `ε → 0` for a family of mollifiers; here it is a sequence.
* The printed proof writes `f^ε(0) → f(0)`, `Df^ε → Df` and `‖Df^ε‖ ≤ C` without saying where
  they come from; here they are `ae_tendsto_convolution`, the formula
  `BVDecomp.fderiv_convolution_eq` for the derivative of the mollification, and the kernel
  estimate `lintegral_kernelMass_molKer_le`.
* The supremum over `φ` in Step 4 is the `L¹` duality of `BVDuality`, which the printed proof
  does not state.
* Remark (i) is proved by the Chebyshev inequality applied directly to the `L¹` form of
  Theorem 6.1. The printed proof uses the same form and argues by contradiction.
-/

set_option autoImplicit false

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
open AnalysisBase.Lp

namespace AnalysisBase.BoundedVariation

/-- Approximate differentiability of the scalar function `f`, viewed in `E 1`, from the `L¹`
estimate `(⋆⋆)`. -/
theorem hasApproxFDerivAt_of_l1 {d : ℕ} {f : E d → ℝ} (hfm : AEStronglyMeasurable f volume)
    {ℓ x : E d}
    (hl1 : Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      ⨍⁻ y in ball x r, ‖f y - f x - inner ℝ ℓ (y - x)‖ₑ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    HasApproxFDerivAt (fun y : E d => (EuclideanSpace.single (0 : Fin 1) (f y) : E 1))
      ((innerSL ℝ ℓ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  intro ε hε
  have hum : AEStronglyMeasurable (fun y => f y - f x - inner ℝ ℓ (y - x)) volume :=
    (hfm.sub aestronglyMeasurable_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
  have := tendsto_density_of_l1 (x := x) (u := fun y => f y - f x - inner ℝ ℓ (y - x))
    (by simp) hum hl1 hε
  refine this.congr fun r => ?_
  have e : ∀ y : E d, ‖(EuclideanSpace.single (0 : Fin 1) (f y) : E 1) -
      EuclideanSpace.single (0 : Fin 1) (f x) -
      ((innerSL ℝ ℓ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (y - x)‖ =
      ‖f y - f x - inner ℝ ℓ (y - x)‖ := fun y => by
    rw [← PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 (f y - f x - inner ℝ ℓ (y - x))]
    congr 1
    ext i
    fin_cases i
    simp [sub_eq_add_neg]
  simp only [e]

/-- Every `f ∈ BV_loc(ℝⁿ)` has a decomposition `[Df] = ℒⁿ g + σ (μ restricted to N)`
(`bvLoc_structure` and `bvLoc_lebesgue_decomposition` with `U = ℝⁿ`). -/
theorem BVDecomp.exists_of_bvLoc {d : ℕ} {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f) :
    ∃ (μ : Measure (E d)) (σ g : E d → E d) (N : Set (E d)), BVDecomp f μ σ g N := by
  obtain ⟨μ, σ, -, hμK, hσm, hσ, hrep, -⟩ := bvLoc_structure (U := univ) isOpen_univ
    (fun V hV hVc _ => hf V hV hVc)
  obtain ⟨g, N, hN, hN0, hg, hac, hdec⟩ := bvLoc_lebesgue_decomposition (U := univ) isOpen_univ
    (by simp) hμK hσm hσ
  exact ⟨μ, σ, g, N, BVDecomp.of_bvLoc hf (fun K hK => hμK K hK (subset_univ _)) hσm hσ
    (fun φ hφ hφc => by simpa using (hrep φ hφ hφc (subset_univ _)).2) hN hN0 hac
    (locallyIntegrableOn_univ.1 hg) (fun K hK A hA hAK => hdec K hK (subset_univ _) A hA hAK)⟩

/-- **Theorem 6.1** (Evans–Gariepy, Section 6.1.1, p. 258), `n ≥ 2`. For `f ∈ BV_loc(ℝⁿ)` with
derivative measure `σ μ = ℒⁿ g + σ (μ restricted to N)` (see the module docstring), for almost
every `x`,
`(⨍_{B(x,r)} |f(y) - f(x) - g(x) · (y - x)|^{1*} dy)^{1/1*} = o(r)` as `r → 0⁺`, with
`1* = n / (n - 1)`. -/
theorem bv_ae_lpstar_differentiable {d : ℕ} (hd : 2 ≤ d) {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f)
    {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}
    (hμK : ∀ K : Set (E d), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E d), IsCompact K → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) :
    ∀ᵐ x : E d, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (⨍⁻ y in ball x r,
        ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
        (((d : ℝ) - 1) / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  exact (BVDecomp.of_bvLoc hf hμK hσm hσ hrep hN hN0 hac hg hdec).ae_lpstar_differentiable hd

/-- **Step 4 of the proof of Theorem 6.1**, printed `(⋆⋆)` (Evans–Gariepy, p. 260), in every
dimension `n`: `⨍_{B(x,r)} |f(y) - f(x) - g(x) · (y - x)| dy = o(r)` as `r → 0⁺` for almost every
`x`. Theorem 6.4 uses this form, not the `L^{1*}` one. -/
theorem bv_ae_l1_differentiable {d : ℕ} {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f)
    {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}
    (hμK : ∀ K : Set (E d), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E d), IsCompact K → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) :
    ∀ᵐ x : E d, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      ⨍⁻ y in ball x r, ‖f y - f x - inner ℝ (g x) (y - x)‖ₑ ∂volume) (𝓝[>] 0) (𝓝 0) := by
  exact (BVDecomp.of_bvLoc hf hμK hσm hσ hrep hN hN0 hac hg hdec).ae_l1_differentiable

/-- **Theorem 6.4, Remark (i)** (Evans–Gariepy, p. 264): `ap Df = Df` almost everywhere, that is,
for almost every `x` the linear map `w ↦ g(x) · w` is an approximate derivative of `f` at `x`,
where `g` is the density of the absolutely continuous part of `[Df]` (module docstring). By
uniqueness of the approximate derivative (`HasApproxFDerivAt.unique`, Theorem 6.3) it is then the
approximate derivative. -/
theorem bv_ae_hasApproxFDerivAt_density {d : ℕ} {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f)
    {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}
    (hμK : ∀ K : Set (E d), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E d), IsCompact K → ∀ A : Set (E d), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) :
    ∀ᵐ x : E d, HasApproxFDerivAt
      (fun y : E d => (EuclideanSpace.single (0 : Fin 1) (f y) : E 1))
      ((innerSL ℝ (g x)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  have h := BVDecomp.of_bvLoc hf hμK hσm hσ hrep hN hN0 hac hg hdec
  filter_upwards [h.ae_l1_differentiable] with x hx
  exact hasApproxFDerivAt_of_l1 h.hfloc.aestronglyMeasurable hx

/-- **Theorem 6.4** (Evans–Gariepy, Section 6.1.3, p. 263): a function `f ∈ BV_loc(ℝⁿ)` is
approximately differentiable (Definition 6.1, the library's `ApproxDifferentiableAt`) at almost
every point. The scalar `f` is viewed as the map `y ↦ f y • e₀ : ℝⁿ → ℝ¹`. -/
theorem bv_ae_approxDifferentiableAt {d : ℕ} {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f) :
    ∀ᵐ x : E d, ApproxDifferentiableAt
      (fun y : E d => (EuclideanSpace.single (0 : Fin 1) (f y) : E 1)) x := by
  obtain ⟨μ, σ, g, N, h⟩ := BVDecomp.exists_of_bvLoc hf
  filter_upwards [h.ae_l1_differentiable] with x hx
  exact ⟨_, hasApproxFDerivAt_of_l1 h.hfloc.aestronglyMeasurable hx⟩

/-- **Theorem 6.4, Remark (ii)** (Evans–Gariepy, p. 264), for a function with a locally
integrable weak gradient: if `f` and `h : ℝⁿ → ℝⁿ` are locally integrable and
`∫ f div φ = -∫ φ · h` for all `φ ∈ C¹_c(ℝⁿ; ℝⁿ)`, then for almost every `x` the linear map
`w ↦ h(x) · w` is the approximate derivative of `f` at `x`. Since only `h ∈ L¹_loc` is assumed,
this covers `W^{1,p}_loc(ℝⁿ)` for every `1 ≤ p ≤ ∞`. -/
theorem bv_ae_hasApproxFDerivAt_of_weakGradient {d : ℕ} {f : E d → ℝ} {h : E d → E d}
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume)
    (hweak : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (h x)) :
    ∀ᵐ x : E d, HasApproxFDerivAt
      (fun y : E d => (EuclideanSpace.single (0 : Fin 1) (f y) : E 1))
      ((innerSL ℝ (h x)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  obtain ⟨μ, σ, h'⟩ := exists_bvDecomp_of_weakGradient hf hh hweak
  filter_upwards [h'.ae_l1_differentiable] with x hx
  exact hasApproxFDerivAt_of_l1 hf.aestronglyMeasurable hx

end AnalysisBase.BoundedVariation
