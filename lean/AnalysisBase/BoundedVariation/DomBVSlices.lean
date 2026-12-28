/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVUnique
import AnalysisBase.BoundedVariation.BoxBVTestExt
import AnalysisBase.Sobolev.ConvexTraceGreen
import AnalysisBase.Sobolev.OpenWeakSobolev

/-!
# Time slices of anisotropic bounded variation on a domain cylinder

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat` the time slice `u(t, ·)` is, for almost every
`t ∈ (0, T)`, a function of `W^{1,1}(Ω)` with weak gradient `g(t, ·)`, and the space Green
identity holds slice by slice, with the lateral witness `uLat(t, ·)` on `∂Ω`.

The box version is the statement that `(u, g)` is an element of `L¹(0,T; W^{1,1}(Ω))`
(`HasBoxBV.exists_cylW1p`, in `BoxBVTraces`), whose proof tests the identity with products
`ρ(t) φ(x)`. The domain version states the slice property directly:

* `domBV_exists_countable_C1_dense`: a countable subfamily of any class of `C¹` functions which
  is dense in the `C¹` topology of a compact set (the replacement of `boxBV_exists_countable_tests`,
  with derivatives).
* `HasDomBV.integrable_g_clm`, `HasDomBV.memLp_g`: the gradient `g`, a function with values in
  `E →L[ℝ] ℝ`, is integrable (only its components are integrable in the definition).
* `HasDomBV.slice_green_ae`: for each `C¹` function `φ` of `E` and each direction `v`, for almost
  every `t`, the Green identity of the slice
  `∫_Ω (u(t,·) ∂ᵥφ + (g(t,·)·v) φ) = ∫ uLat(t,·) φ ⟪ν,v⟫ dσ`.
* `HasDomBV.slice_green_ae_all`: for almost every `t` it holds for all `φ` and `v` at once.
* `HasDomBV.ae_memW1pOn_slice`: **for almost every `t`, `u(t,·) ∈ W^{1,1}(Ω)` with weak derivative
  `g(t,·)`** (mirrors the slice statement of `HasBoxBV.exists_cylW1p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.OpenWeak
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Dense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A countable `C¹`-dense subfamily.** For a compact `K` and a class `P` of `C¹` functions
there is a countable subfamily of `P` such that every member of `P` is approximated, together
with its derivative, uniformly on `K` (the box analogue is `boxBV_exists_countable_tests`, which
has no derivative). -/
theorem domBV_exists_countable_C1_dense {K : Set E} (hK : IsCompact K) (P : (E → ℝ) → Prop)
    (hP : ∀ φ, P φ → ContDiff ℝ 1 φ) :
    ∃ D : Set (E → ℝ), D.Countable ∧ (∀ φ ∈ D, P φ) ∧
      ∀ φ, P φ → ∀ ε : ℝ, 0 < ε → ∃ φ' ∈ D, ∀ x ∈ K,
        |φ x - φ' x| < ε ∧ ‖fderiv ℝ φ x - fderiv ℝ φ' x‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let e : {φ : E → ℝ // P φ} → C(K, ℝ × (E →L[ℝ] ℝ)) := fun φ =>
    ⟨fun x => (φ.1 x.1, fderiv ℝ φ.1 x.1),
      ((hP _ φ.2).continuous.comp continuous_subtype_val).prodMk
        (((hP _ φ.2).continuous_fderiv one_ne_zero).comp continuous_subtype_val)⟩
  let R : Set C(K, ℝ × (E →L[ℝ] ℝ)) := range e
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose g hg using fun p : R => p.2
  refine ⟨(fun p : R => (g p).1) '' t, htc.image _, ?_, fun φ hφ ε hε => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (g p).2
  · obtain ⟨r, hr, hdist⟩ := htd.exists_dist_lt (⟨e ⟨φ, hφ⟩, ⟨⟨φ, hφ⟩, rfl⟩⟩ : R) hε
    refine ⟨(g r).1, ⟨r, hr, rfl⟩, fun x hx => ?_⟩
    have h1 := ContinuousMap.dist_apply_le_dist (f := e ⟨φ, hφ⟩) (g := r.1) ⟨x, hx⟩
    have h2 : e (g r) = r.1 := hg r
    have h3 : (e (g r)) ⟨x, hx⟩ = r.1 ⟨x, hx⟩ := by rw [h2]
    have h4 : dist (e ⟨φ, hφ⟩ ⟨x, hx⟩) (e (g r) ⟨x, hx⟩) < ε := by
      rw [h3]; exact h1.trans_lt hdist
    rw [Prod.dist_eq] at h4
    have h5 := max_lt_iff.1 h4
    exact ⟨by simpa [Real.dist_eq, e] using h5.1, by simpa [dist_eq_norm, e] using h5.2⟩

end Dense

section Product

/-- The derivative in a spatial direction of a product `ρ(t) φ(x)`. -/
theorem domBV_fderiv_space_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → ℝ} {φ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 1 φ) (z : ℝ × E) (v : E) :
    fderiv ℝ (fun w : ℝ × E => ρ w.1 * φ w.2) z (0, v) = ρ z.1 * fderiv ℝ φ z.2 v := by
  have h1 : HasFDerivAt (fun w : ℝ × E => ρ w.1)
      ((fderiv ℝ ρ z.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) z :=
    (hρ.differentiable one_ne_zero z.1).hasFDerivAt.comp z (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun w : ℝ × E => φ w.2)
      ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) z :=
    (hφ.differentiable one_ne_zero z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun w : ℝ × E => ρ w.1 * φ w.2) _ z := h1.mul h2
  rw [h3.fderiv]
  simp

end Product

section Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {δ : ℝ} {U : Set E}

/-- **The defect of the Green identity of a slice**, an element of the dual `E →L[ℝ] ℝ`: for the
functions `a` (the value), `γ` (the gradient) and `l` (the lateral witness) it is
`v ↦ ∫_Ω (a ∂ᵥφ + (γ · v) φ) dμ - ∫ l φ ⟪ν, v⟫ dσ`, in one object, so that the identity for all
directions `v` is the vanishing of one element (`greenDefect_apply`). -/
def greenDefect (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) (a : E → ℝ)
    (γ : E → E →L[ℝ] ℝ) (l : E → ℝ) (φ : E → ℝ) : E →L[ℝ] ℝ :=
  (∫ x in Ω, (a x • fderiv ℝ φ x + φ x • γ x) ∂μ) -
    ∫ x, l x • (φ x • innerSL ℝ (outerNormal Ω x)) ∂(collarSurfaceMeasure Ω μ)

/-- The bulk integrand of `greenDefect` is integrable. -/
theorem integrable_greenBulk (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {a : E → ℝ}
    {γ : E → E →L[ℝ] ℝ} (ha : Integrable a (μ.restrict Ω)) (hγ : Integrable γ (μ.restrict Ω))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun x => a x • fderiv ℝ φ x + φ x • γ x) (μ.restrict Ω) := by
  obtain ⟨B1, hB1⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨B2, hB2⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hae : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  have i1 : Integrable (fun x => a x • fderiv ℝ φ x) (μ.restrict Ω) :=
    ha.smul_bdd B1 (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (hae.mono fun x hx => hB1 x (subset_closure hx))
  have i2 : Integrable (fun x => φ x • γ x) (μ.restrict Ω) :=
    hγ.bdd_smul B2 hφ.continuous.aestronglyMeasurable
      (hae.mono fun x hx => hB2 x (subset_closure hx))
  exact i1.add i2

/-- The boundary integrand of `greenDefect` is integrable. -/
theorem integrable_greenBoundary (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {l : E → ℝ} (hl : Integrable l (collarSurfaceMeasure Ω μ)) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun x => l x • (φ x • innerSL ℝ (outerNormal Ω x)))
      (collarSurfaceMeasure Ω μ) := by
  obtain ⟨B2, hB2⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hm : AEStronglyMeasurable (fun x => φ x • innerSL ℝ (outerNormal Ω x))
      (collarSurfaceMeasure Ω μ) :=
    (hφ.continuous.measurable.smul ((innerSL ℝ).continuous.measurable.comp
      (AnalysisBase.BoundedVariation.measurable_outerNormal Ω))).aestronglyMeasurable
  refine hl.smul_bdd B2 hm ?_
  filter_upwards [ae_mem_frontier (μ := μ) hC hbdd] with x hx
  rw [norm_smul, innerSL_apply_norm, norm_outerNormal_eq_one hC hx, mul_one]
  exact hB2 x (frontier_subset_closure hx)

/-- The defect evaluated at a direction `v`. -/
theorem greenDefect_apply (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {a : E → ℝ}
    {γ : E → E →L[ℝ] ℝ} {l : E → ℝ} (ha : Integrable a (μ.restrict Ω))
    (hγ : Integrable γ (μ.restrict Ω)) (hl : Integrable l (collarSurfaceMeasure Ω μ))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) :
    greenDefect μ Ω a γ l φ v =
      (∫ x in Ω, (a x * fderiv ℝ φ x v + γ x v * φ x) ∂μ) -
        ∫ x, l x * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ) := by
  unfold greenDefect
  rw [sub_apply,
    ContinuousLinearMap.integral_apply (integrable_greenBulk hC.isOpen_domain hbdd ha hγ hφ),
    ContinuousLinearMap.integral_apply (integrable_greenBoundary hC hbdd hl hφ)]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_assoc]

/-- **The defect is `C¹`-continuous.** If two `C¹` functions are `ε`-close in `C¹` on `closure Ω`,
their defects are `ε M`-close, with `M = ∫_Ω |a| + ∫_Ω ‖γ‖ + ∫ |l| dσ`. -/
theorem norm_greenDefect_sub_le (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {a : E → ℝ} {γ : E → E →L[ℝ] ℝ} {l : E → ℝ} (ha : Integrable a (μ.restrict Ω))
    (hγ : Integrable γ (μ.restrict Ω)) (hl : Integrable l (collarSurfaceMeasure Ω μ))
    {φ φ' : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 φ') {ε : ℝ}
    (hclose : ∀ x ∈ closure Ω, |φ x - φ' x| ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ φ' x‖ ≤ ε) :
    ‖greenDefect μ Ω a γ l φ - greenDefect μ Ω a γ l φ'‖ ≤
      ε * ((∫ x in Ω, |a x| ∂μ) + (∫ x in Ω, ‖γ x‖ ∂μ) +
        ∫ x, |l x| ∂(collarSurfaceMeasure Ω μ)) := by
  have hΩ := hC.isOpen_domain
  have hF := integrable_greenBulk hΩ hbdd ha hγ hφ
  have hF' := integrable_greenBulk hΩ hbdd ha hγ hφ'
  have hH := integrable_greenBoundary hC hbdd hl hφ
  have hH' := integrable_greenBoundary hC hbdd hl hφ'
  have e : greenDefect μ Ω a γ l φ - greenDefect μ Ω a γ l φ' =
      (∫ x in Ω, ((a x • fderiv ℝ φ x + φ x • γ x) - (a x • fderiv ℝ φ' x + φ' x • γ x)) ∂μ) -
      ∫ x, (l x • (φ x • innerSL ℝ (outerNormal Ω x)) -
        l x • (φ' x • innerSL ℝ (outerNormal Ω x))) ∂(collarSurfaceMeasure Ω μ) := by
    rw [integral_sub hF hF', integral_sub hH hH']
    unfold greenDefect
    abel
  rw [e]
  have b1 : ‖∫ x in Ω, ((a x • fderiv ℝ φ x + φ x • γ x) -
      (a x • fderiv ℝ φ' x + φ' x • γ x)) ∂μ‖ ≤
      ∫ x in Ω, ε * (|a x| + ‖γ x‖) ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      ((ha.abs.add hγ.norm).const_mul ε) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    obtain ⟨h1, h2⟩ := hclose x (subset_closure hx)
    have : (a x • fderiv ℝ φ x + φ x • γ x) - (a x • fderiv ℝ φ' x + φ' x • γ x) =
        a x • (fderiv ℝ φ x - fderiv ℝ φ' x) + (φ x - φ' x) • γ x := by
      module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (a x)),
      mul_le_mul_of_nonneg_right h1 (norm_nonneg (γ x))]
  have b2 : ‖∫ x, (l x • (φ x • innerSL ℝ (outerNormal Ω x)) -
      l x • (φ' x • innerSL ℝ (outerNormal Ω x))) ∂(collarSurfaceMeasure Ω μ)‖ ≤
      ∫ x, ε * |l x| ∂(collarSurfaceMeasure Ω μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (hl.abs.const_mul ε) ?_
    filter_upwards [ae_mem_frontier (μ := μ) hC hbdd] with x hx
    obtain ⟨h1, -⟩ := hclose x (frontier_subset_closure hx)
    have : l x • (φ x • innerSL ℝ (outerNormal Ω x)) - l x • (φ' x • innerSL ℝ (outerNormal Ω x)) =
        (l x * (φ x - φ' x)) • innerSL ℝ (outerNormal Ω x) := by
      simp only [smul_sub, sub_smul, mul_smul]
    rw [this, norm_smul, innerSL_apply_norm, norm_outerNormal_eq_one hC hx, mul_one,
      Real.norm_eq_abs, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (l x))]
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  rw [integral_const_mul, integral_const_mul, integral_add ha.abs hγ.norm]
  ring

/-- **A defect that vanishes on a `C¹`-dense family vanishes on all `C¹` functions.** -/
theorem greenDefect_eq_zero_of_dense (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {a : E → ℝ} {γ : E → E →L[ℝ] ℝ} {l : E → ℝ} (ha : Integrable a (μ.restrict Ω))
    (hγ : Integrable γ (μ.restrict Ω)) (hl : Integrable l (collarSurfaceMeasure Ω μ))
    {D : Set (E → ℝ)} (hD : ∀ φ ∈ D, ContDiff ℝ 1 φ)
    (hD0 : ∀ φ ∈ D, greenDefect μ Ω a γ l φ = 0)
    (hdense : ∀ φ, ContDiff ℝ 1 φ → ∀ ε : ℝ, 0 < ε → ∃ φ' ∈ D, ∀ x ∈ closure Ω,
      |φ x - φ' x| < ε ∧ ‖fderiv ℝ φ x - fderiv ℝ φ' x‖ < ε)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) : greenDefect μ Ω a γ l φ = 0 := by
  set M : ℝ := (∫ x in Ω, |a x| ∂μ) + (∫ x in Ω, ‖γ x‖ ∂μ) +
    ∫ x, |l x| ∂(collarSurfaceMeasure Ω μ) with hM
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ ∫ x in Ω, |a x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have h2 : 0 ≤ ∫ x in Ω, ‖γ x‖ ∂μ := integral_nonneg fun x => norm_nonneg _
    have h3 : 0 ≤ ∫ x, |l x| ∂(collarSurfaceMeasure Ω μ) := integral_nonneg fun x => abs_nonneg _
    linarith
  by_contra hne
  have hpos : 0 < ‖greenDefect μ Ω a γ l φ‖ := norm_pos_iff.2 hne
  set ε : ℝ := ‖greenDefect μ Ω a γ l φ‖ / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨φ', hφ'D, hφ'⟩ := hdense φ hφ ε hε0
  have h1 := norm_greenDefect_sub_le hC hbdd ha hγ hl hφ (hD φ' hφ'D)
    (fun x hx => ⟨(hφ' x hx).1.le, (hφ' x hx).2.le⟩)
  rw [hD0 φ' hφ'D, sub_zero] at h1
  have h2 : ε * M < ‖greenDefect μ Ω a γ l φ‖ := by
    have : ε * M ≤ ε * (M + 1) := by nlinarith
    have h3 : ε * (M + 1) = ‖greenDefect μ Ω a γ l φ‖ / 2 := by
      rw [hε]; field_simp
    linarith
  linarith

end Defect

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- **The gradient is integrable as an `E →L[ℝ] ℝ`-valued function.** The definition only asks
each component `g · v` to be integrable; a finite-dimensional dual is spanned by the coordinate
functionals of a basis, so `g = ∑ᵢ (g · bᵢ) κᵢ` is integrable. -/
theorem integrable_g_clm (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    Integrable g (domCylinderMeasure Ω μ T) := by
  set b := Module.finBasis ℝ E with hb
  set κ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i) with hκ
  have hdec : ∀ A : E →L[ℝ] ℝ, A = ∑ i, A (b i) • κ i := by
    intro A
    ext x
    have hx := b.sum_repr x
    calc A x = A (∑ i, b.repr x i • b i) := by rw [hx]
      _ = ∑ i, b.repr x i * A (b i) := by rw [map_sum]; simp
      _ = (∑ i, A (b i) • κ i) x := by simp [hκ, mul_comm]
  have : g = fun z => ∑ i, g z (b i) • κ i := funext fun z => hdec (g z)
  rw [this]
  exact integrable_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    fun i _ => (h.integrable_g (b i)).smul_const (κ i)

/-- The gradient is in `L¹(Q)` as an `E →L[ℝ] ℝ`-valued function. -/
theorem memLp_g (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    MemLp g 1 (domCylinderMeasure Ω μ T) :=
  memLp_one_iff_integrable.2 h.integrable_g_clm

/-! ### Almost every slice is integrable -/

/-- For almost every `t`, the slice `u(t,·)` is integrable on `Ω`. -/
theorem ae_integrable_slice_u (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), Integrable (fun x => u (t, x)) (μ.restrict Ω) := by
  have := h.integrable_u
  rw [domCylinderMeasure_eq_prod] at this
  exact this.prod_right_ae

/-- For almost every `t`, the slice `g(t,·)` is integrable on `Ω`, as an `E →L[ℝ] ℝ`-valued
function. -/
theorem ae_integrable_slice_g (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), Integrable (fun x => g (t, x)) (μ.restrict Ω) := by
  have := h.integrable_g_clm
  rw [domCylinderMeasure_eq_prod] at this
  exact this.prod_right_ae

/-- For almost every `t`, the slice `uLat(t,·)` is integrable for the surface measure. -/
theorem ae_integrable_slice_uLat (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Integrable (fun x => uLat (t, x)) (collarSurfaceMeasure Ω μ) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) hC hbdd
  have := h.integrable_uLat
  unfold domLateralMeasure at this
  exact this.prod_right_ae

/-! ### The Green identity slice by slice -/

/-- **The Green identity in a slice, for one test function.** For `φ` of class `C¹` on `E` and a
direction `v`, for almost every `t ∈ (0,T)`,
`∫_Ω (u(t,·) ∂ᵥφ + (g(t,·)·v) φ) dμ = ∫ uLat(t,·) φ ⟪ν, v⟫ dσ`.
The proof tests `green_space` with `ρ(t) φ(x)`, `ρ` smooth with compact support in `(0,T)`, applies
Fubini, and concludes by the fundamental lemma in the variable `t`. In the box this is the proof
of `HasBoxBV.exists_cylW1p` combined with the lateral Green formula `cylTrace_green`. -/
theorem slice_green_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∫ x, (u (t, x) * fderiv ℝ φ x v + g (t, x) v * φ x) ∂(μ.restrict Ω) =
        ∫ x, uLat (t, x) * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) hC hbdd
  have hQ := domCylinderMeasure_eq_prod (Ω := Ω) (μ := μ) (T := T)
  have hL : domLateralMeasure Ω μ T =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (collarSurfaceMeasure Ω μ) := rfl
  set A : ℝ → ℝ := fun t =>
    ∫ x, (u (t, x) * fderiv ℝ φ x v + g (t, x) v * φ x) ∂(μ.restrict Ω) with hA
  set B : ℝ → ℝ := fun t =>
    ∫ x, uLat (t, x) * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ) with hB
  -- integrability of the two integrands on the product spaces
  have hcont1 : Continuous fun z : ℝ × E => fderiv ℝ φ z.2 v :=
    (((hφ.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const)
  have hcont2 : Continuous fun z : ℝ × E => φ z.2 := hφ.continuous.comp continuous_snd
  have hF : Integrable (fun z : ℝ × E => u z * fderiv ℝ φ z.2 v + g z v * φ z.2)
      (domCylinderMeasure Ω μ T) :=
    (domBV_integrable_mul_continuous hC hbdd h.integrable_u hcont1).add
      (domBV_integrable_mul_continuous hC hbdd (h.integrable_g v) hcont2)
  have hG : Integrable (fun z : ℝ × E => uLat z * φ z.2 * inner ℝ (outerNormal Ω z.2) v)
      (domLateralMeasure Ω μ T) :=
    domBV_integrable_lateral_mul hC hbdd h.integrable_uLat hcont2 v
  have hF' := hF
  have hG' := hG
  rw [hQ] at hF'
  rw [hL] at hG'
  have hAi : Integrable A (volume.restrict (Ioo (0 : ℝ) T)) := hF'.integral_prod_left
  have hBi : Integrable B (volume.restrict (Ioo (0 : ℝ) T)) := hG'.integral_prod_left
  have key := boxBV_ae_zero_of_smooth_tests (μ := (volume : Measure ℝ)) (U := Ioo (0 : ℝ) T)
    isOpen_Ioo (f := fun t => A t - B t) (hAi.sub hBi) ?_
  · filter_upwards [key] with t ht
    simpa [sub_eq_zero] using ht
  · intro ρ hρ hρc hρs
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
    obtain ⟨C, hC'⟩ := hρc.exists_bound_of_continuous hρ.continuous
    set Ψ : ℝ × E → ℝ := fun w => ρ w.1 * φ w.2 with hΨ
    have hΨ1 : ContDiff ℝ 1 Ψ := (hρ1.comp contDiff_fst).mul (hφ.comp contDiff_snd)
    have e := h.green_space Ψ hΨ1 v
    have hρm : Continuous fun z : ℝ × E => ρ z.1 := hρ.continuous.comp continuous_fst
    have hbd : ∀ z : ℝ × E, ‖ρ z.1‖ ≤ C := fun z => hC' z.1
    -- left side
    have eL : ∫ z, (u z * fderiv ℝ Ψ z (0, v) + g z v * Ψ z) ∂domCylinderMeasure Ω μ T =
        ∫ t in Ioo (0 : ℝ) T, ρ t * A t := by
      have : ∀ z : ℝ × E, u z * fderiv ℝ Ψ z (0, v) + g z v * Ψ z =
          ρ z.1 * (u z * fderiv ℝ φ z.2 v + g z v * φ z.2) := fun z => by
        rw [hΨ, domBV_fderiv_space_mul hρ1 hφ]; ring
      simp_rw [this]
      rw [hQ, integral_prod _ ?_]
      · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hA]
        rw [integral_const_mul]
      · rw [← hQ]
        simpa only [mul_comm] using hF.mul_bdd hρm.aestronglyMeasurable (c := C)
          (Eventually.of_forall hbd)
    have eR : ∫ z, uLat z * Ψ z * inner ℝ (outerNormal Ω z.2) v ∂domLateralMeasure Ω μ T =
        ∫ t in Ioo (0 : ℝ) T, ρ t * B t := by
      have : ∀ z : ℝ × E, uLat z * Ψ z * inner ℝ (outerNormal Ω z.2) v =
          ρ z.1 * (uLat z * φ z.2 * inner ℝ (outerNormal Ω z.2) v) := fun z => by
        rw [hΨ]; ring
      simp_rw [this]
      rw [hL, integral_prod _ ?_]
      · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hB]
        rw [integral_const_mul]
      · rw [← hL]
        simpa only [mul_comm] using hG.mul_bdd hρm.aestronglyMeasurable (c := C)
          (Eventually.of_forall hbd)
    rw [eL, eR] at e
    have hρA : Integrable (fun t => ρ t * A t) (volume.restrict (Ioo (0 : ℝ) T)) := by
      simpa only [mul_comm] using hAi.mul_bdd hρ.continuous.aestronglyMeasurable (c := C)
        (Eventually.of_forall hC')
    have hρB : Integrable (fun t => ρ t * B t) (volume.restrict (Ioo (0 : ℝ) T)) := by
      simpa only [mul_comm] using hBi.mul_bdd hρ.continuous.aestronglyMeasurable (c := C)
        (Eventually.of_forall hC')
    have : ∀ t, ρ t * (A t - B t) = ρ t * A t - ρ t * B t := fun t => by ring
    simp_rw [this]
    rw [integral_sub hρA hρB, e, sub_self]

/-- **The Green identity holds in almost every slice, for all `C¹` functions and all directions
at once.** The three slices are integrable and, for every `φ` of class `C¹` on `E` and every
direction `v`,
`∫_Ω (u(t,·) ∂ᵥφ + (g(t,·)·v) φ) dμ = ∫ uLat(t,·) φ ⟪ν, v⟫ dσ`.
The exceptional set of `slice_green_ae` depends on `(φ, v)`; it is made independent through a
countable `C¹`-dense family of tests and the continuity of the defect (`greenDefect`). -/
theorem slice_green_ae_all (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Integrable (fun x => u (t, x)) (μ.restrict Ω) ∧
      Integrable (fun x => g (t, x)) (μ.restrict Ω) ∧
      Integrable (fun x => uLat (t, x)) (collarSurfaceMeasure Ω μ) ∧
      ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ v : E,
        ∫ x, (u (t, x) * fderiv ℝ φ x v + g (t, x) v * φ x) ∂(μ.restrict Ω) =
          ∫ x, uLat (t, x) * φ x * inner ℝ (outerNormal Ω x) v ∂(collarSurfaceMeasure Ω μ) := by
  obtain ⟨D, hDc, hDP, hDd⟩ := domBV_exists_countable_C1_dense hbdd.isCompact_closure
    (fun φ => ContDiff ℝ 1 φ) (fun _ h => h)
  set b := Module.finBasis ℝ E with hb
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ φ ∈ D, ∀ i,
      ∫ x, (u (t, x) * fderiv ℝ φ x (b i) + g (t, x) (b i) * φ x) ∂(μ.restrict Ω) =
        ∫ x, uLat (t, x) * φ x * inner ℝ (outerNormal Ω x) (b i)
          ∂(collarSurfaceMeasure Ω μ) := by
    rw [ae_ball_iff hDc]
    intro φ hφ
    rw [ae_all_iff]
    intro i
    exact h.slice_green_ae hC hbdd (hDP φ hφ) (b i)
  filter_upwards [h.ae_integrable_slice_u, h.ae_integrable_slice_g,
    h.ae_integrable_slice_uLat hC hbdd, h1] with t hu hg hl hD
  refine ⟨hu, hg, hl, fun φ hφ v => ?_⟩
  have hz : greenDefect μ Ω (fun x => u (t, x)) (fun x => g (t, x)) (fun x => uLat (t, x)) φ =
      0 := by
    refine greenDefect_eq_zero_of_dense hC hbdd hu hg hl hDP (fun φ' hφ' => ?_) hDd hφ
    refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
    have := greenDefect_apply hC hbdd hu hg hl (hDP φ' hφ') (b i)
    rw [hD φ' hφ' i] at this
    simpa using this
  have := greenDefect_apply hC hbdd hu hg hl hφ v
  rw [hz] at this
  simp only [zero_apply] at this
  linarith

/-- **For almost every `t`, the slice `u(t,·)` is in `W^{1,1}(Ω)` with weak gradient `g(t,·)`.**
Mirrors `HasBoxBV.exists_cylW1p` (the element `(u, g)` of `L¹(0,T; W^{1,1}(Ω))`), stated slice by
slice. The Green identity of `slice_green_ae_all` with a test function (which vanishes on `∂Ω`)
is the weak derivative identity. -/
theorem ae_memW1pOn_slice (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      MemW1pOn μ Ω 1 (fun x => u (t, x)) (fun x => g (t, x)) := by
  filter_upwards [h.slice_green_ae_all hC hbdd] with t ht
  obtain ⟨hu, hg, -, hall⟩ := ht
  have hΩ := hC.isOpen_domain
  refine ⟨memLp_one_iff_integrable.2 hu, memLp_one_iff_integrable.2 hg,
    IntegrableOn.locallyIntegrableOn hu, IntegrableOn.locallyIntegrableOn hg, ?_⟩
  intro φ hφ v
  obtain ⟨hφinf, hφc, hφs⟩ := hφ
  have hφ1 : ContDiff ℝ 1 φ := hφinf.of_le (by exact_mod_cast le_top)
  have hE := hall φ hφ1 v
  have hz : ∫ x, uLat (t, x) * φ x * inner ℝ (outerNormal Ω x) v
      ∂(collarSurfaceMeasure Ω μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_frontier (μ := μ) hC hbdd] with x hx
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs => by
      rw [hΩ.frontier_eq] at hx
      exact hx.2 (hφs hxs)
    simp [this]
  rw [hz] at hE
  have i1 : Integrable (fun x => u (t, x) * fderiv ℝ φ x v) (μ.restrict Ω) :=
    domBV_integrable_restrict_mul_continuous hΩ hbdd hu
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have i2 : Integrable (fun x => g (t, x) v * φ x) (μ.restrict Ω) :=
    domBV_integrable_restrict_mul_continuous hΩ hbdd
      ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hg) hφ1.continuous
  rw [integral_add i1 i2] at hE
  linarith

end HasDomBV

end

end AnalysisBase.BoundedVariation
