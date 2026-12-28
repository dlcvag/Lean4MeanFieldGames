/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Lp.Approximate

/-!
# Challenge: differentiability and approximate differentiability of `BV_loc` functions

Evans–Gariepy, revised edition, Section 6.1.1 (Theorem 6.1, printed pp. 257–260) and
Section 6.1.3 (Theorem 6.4 with its Remarks (i) and (ii), printed pp. 263–265), with the notation of
Section 5.1 (p. 257 recalls it).

`f ∈ BV_loc(ℝⁿ)` is `MemBV V f` for every open `V` with compact closure (`bvLoc_iff_memBV` in
`StructureTheorem` ties this to the printed definition, with `U = ℝⁿ`). The derivative
`[Df]` of such an `f` is the vector measure `σ μ`, with `μ` finite on compact sets, `|σ| = 1`
`μ`-a.e. and `∫ f div φ = -∫ φ · σ dμ` for `φ ∈ C¹_c(ℝⁿ; ℝⁿ)`; this is the structure theorem
`bvLoc_structure` (with `U = ℝⁿ`), and `μ`, `σ` are unique (`bvLoc_structure_unique`). The printed
`Df ∈ L¹_loc(ℝⁿ; ℝⁿ)` is the density of the absolutely continuous part of `[Df]`. The statements
below do not define it: they take `(μ, σ)` as above, a Lebesgue-null Borel set `N` carrying the
singular part (`μ` restricted to `Nᶜ` is absolutely continuous) and a locally integrable `g` with
`∫_{A ∩ Nᶜ} σ dμ = ∫_A g dx` for every measurable `A` inside a compact set. Then
`[Df] = ℒⁿ g + σ (μ restricted to N)` is the Lebesgue decomposition, and `g` is `Df` up to a null
set. Such `(μ, σ, N, g)` exist for every `f ∈ BV_loc(ℝⁿ)` (`bvLoc_structure` and
`bvLoc_lebesgue_decomposition` with `U = ℝⁿ`), and the conclusion does not depend on the choice.
`|[Df]_s|(B(x, r))` of the printed proof is `μ (B(x, r) ∩ N)`.

`o(r)` is stated as convergence to `0` in `[0, ∞]` of `r⁻¹` times the average, as in the challenge
for Theorem 6.2, so that finiteness of the averages for small `r` is part of the claim. Averages
are over open balls; the printed ones are over closed balls, and the two differ by a null sphere.
`1* = n / (n - 1)` is `(d : ℝ) / (d - 1)`, which has no meaning for `d = 1`: Theorem 6.1 is
therefore stated for `d ≥ 2`, as its proof requires (Theorem 5.10(ii)). The `L¹` form and
Theorem 6.4 hold in every dimension.
Point values `f x` are those of the given function, and each conclusion holds for almost every `x`.

Approximate differentiability is the library's `HasApproxFDerivAt`, which is for maps
`ℝⁿ → ℝᵐ`; the scalar `f` is viewed as the map `y ↦ f y • e₀ : ℝⁿ → ℝ¹` and the linear map
`w ↦ ⟪g x, w⟫ e₀`.
-/

set_option autoImplicit false

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
open AnalysisBase.Lp

namespace AnalysisBase.BoundedVariation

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
  sorry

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
  sorry

/-- **Theorem 6.4** (Evans–Gariepy, Section 6.1.3, p. 263): a function `f ∈ BV_loc(ℝⁿ)` is
approximately differentiable (Definition 6.1, the library's `ApproxDifferentiableAt`) at almost
every point. The scalar `f` is viewed as the map `y ↦ f y • e₀ : ℝⁿ → ℝ¹`. -/
theorem bv_ae_approxDifferentiableAt {d : ℕ} {f : E d → ℝ}
    (hf : ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → MemBV V f) :
    ∀ᵐ x : E d, ApproxDifferentiableAt
      (fun y : E d => (EuclideanSpace.single (0 : Fin 1) (f y) : E 1)) x := by
  sorry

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
  sorry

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
  sorry

end AnalysisBase.BoundedVariation
