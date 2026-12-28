/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationLipschitz
import AnalysisBase.BoundedVariation.DeformationConverse
import AnalysisBase.Sobolev.LipschitzTraceInequality
import Papers.AshrafyanGomes2026.SmoothAux
import Papers.AshrafyanGomes2026.SmoothNormal

/-!
# `∫ Z · d(TD²h) = 0` for `h ∈ W^{1,1}_0(Ω)` (Proposition 5.8, first assertion)

The proof of `prop:dense_smooth_optimality`. With `w = D^⊥h = (h_y, -h_x) = (g₂, -g₁)`, which has
bounded deformation with `Ew = [[μ₀/2, -μ₁/2], [-μ₁/2, -μ₀/2]]` (`SmoothBD`), the trace theorem
of the library (`bd_trace_theorem`, Barroso et al., Theorem 2.3) gives, for a `C¹` field with
compact support,

`∫_Ω (wᵢ ∂ⱼφ + wⱼ ∂ᵢφ)/2 + ∫ φ dεᵢⱼ = ∫_Γ φ (γwᵢ νⱼ + γwⱼ νᵢ)/2 ds`.

1. Taking `φ ∈ C_c^∞(ℝ²)`, `i = j` and summing, with `ε₁₁ + ε₂₂ = 0` and `∫ w · ∇φ = 0`, gives
   `γw · ν = 0` almost everywhere on `Γ` (equation `eq:zero_trace_variation_flux`).
2. Taking `(i, j) = (1, 1)` with `φ = Y₁` and `(1, 2)` with `φ = Y₂`, where `Y = χ Z` is a `C²`
   field with compact support that agrees with `Z` on `Ω̄`, gives
   `∫ Z · dμ = ∫_Γ (2Y₁ γw₁ν₁ - Y₂(γw₁ν₂ + γw₂ν₁)) ds + ∫_Ω (-2 g₂ ∂_xY₁ + g₂ ∂_yY₂ - g₁ ∂_xY₂)`.
3. The boundary integrand `(Sν) · γw` vanishes almost everywhere by `γw · ν = 0` and the natural
   boundary condition (`boundary_algebra`), the interior integral by integrating by parts in `h`
   and the interior equation (`interior_zero`).
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Filter Topology AnalysisBase.BoundedVariation Coerc
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)} {h g₁ g₂ : ℝ × ℝ → ℝ} {μ : VectorMeasure (ℝ × ℝ) Plane}

theorem contDiff_one_of_two {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 f :=
  hf.of_le (by norm_num)

/-! ### The three signed measures against a continuous function with compact support -/

theorem eps00 [IsFiniteMeasure μ.variation] {φ : Plane → ℝ} (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•(epsMeasure μ 0 0)) = 1 / 2 * (∫ᵛ p, φ (toPlane p) ∂•μ) 0 := by
  rw [integral_epsMeasure hc hk]
  simp

theorem eps01 [IsFiniteMeasure μ.variation] {φ : Plane → ℝ} (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•(epsMeasure μ 0 1)) = -1 / 2 * (∫ᵛ p, φ (toPlane p) ∂•μ) 1 := by
  rw [integral_epsMeasure hc hk]
  simp

theorem eps11 [IsFiniteMeasure μ.variation] {φ : Plane → ℝ} (hc : Continuous φ)
    (hk : HasCompactSupport φ) :
    (∫ᵛ x, φ x ∂•(epsMeasure μ 1 1)) = -1 / 2 * (∫ᵛ p, φ (toPlane p) ∂•μ) 0 := by
  rw [integral_epsMeasure hc hk]
  simp

/-! ### The interior pairings, in the plane `ℝ × ℝ` -/

theorem lhs00 {φ : Plane → ℝ} (hd : Differentiable ℝ φ) :
    (∫ x in toPlane '' Ω, (fieldOf g₂ (fun p => -g₁ p) x 0 * coordDeriv φ 0 x +
        fieldOf g₂ (fun p => -g₁ p) x 0 * coordDeriv φ 0 x) / 2) =
      ∫ p in Ω, g₂ p * dx (fun q => φ (toPlane q)) p := by
  rw [lhs_transport hd 0 0]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Matrix.cons_val_zero]
  ring

theorem lhs11 {φ : Plane → ℝ} (hd : Differentiable ℝ φ) :
    (∫ x in toPlane '' Ω, (fieldOf g₂ (fun p => -g₁ p) x 1 * coordDeriv φ 1 x +
        fieldOf g₂ (fun p => -g₁ p) x 1 * coordDeriv φ 1 x) / 2) =
      ∫ p in Ω, -(g₁ p * dy (fun q => φ (toPlane q)) p) := by
  rw [lhs_transport hd 1 1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
  ring

theorem lhs01 {φ : Plane → ℝ} (hd : Differentiable ℝ φ) :
    (∫ x in toPlane '' Ω, (fieldOf g₂ (fun p => -g₁ p) x 0 * coordDeriv φ 1 x +
        fieldOf g₂ (fun p => -g₁ p) x 1 * coordDeriv φ 0 x) / 2) =
      ∫ p in Ω, (1 / 2 * (g₂ p * dy (fun q => φ (toPlane q)) p) +
        (-1 / 2) * (g₁ p * dx (fun q => φ (toPlane q)) p)) := by
  rw [lhs_transport hd 0 1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-! ### The main identity -/

theorem pairing_eq_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : CrowdCollision.HasLipschitzBoundary Ω)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)
    {ν : Plane → Plane} (hν : CrowdCollision.IsOutwardNormal Ω ν)
    (hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) +
        Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0)
    {h : ℝ × ℝ → ℝ} (hh : MemW110 Ω h) {μ : VectorMeasure (ℝ × ℝ) Plane}
    (hμ : RepresentsTD2 Ω h μ) : measurePairing μ Z₁ Z₂ = 0 := by
  obtain ⟨g₁, g₂, hg⟩ := memW110_weakGrad hΩ hh
  have hfinμ : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  -- the field `Z` cut off to a `C²` field with compact support
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := Relaxed.compact_cutoff hb.isCompact_closure hU hΩU
  let Y₁ : ℝ × ℝ → ℝ := fun p => χ p * Z₁ p
  let Y₂ : ℝ × ℝ → ℝ := fun p => χ p * Z₂ p
  have hY₁ : ContDiff ℝ 2 Y₁ := contDiff_cutoff_mul hχ hU hχU hZ₁
  have hY₂ : ContDiff ℝ 2 Y₂ := contDiff_cutoff_mul hχ hU hχU hZ₂
  have k₁ : HasCompactSupport Y₁ := hχc.mul_right
  have k₂ : HasCompactSupport Y₂ := hχc.mul_right
  have hYZ₁ : ∀ p ∈ closure Ω, Y₁ p = Z₁ p := fun p hp => by simp [Y₁, hχ1 p hp]
  have hYZ₂ : ∀ p ∈ closure Ω, Y₂ p = Z₂ p := fun p hp => by simp [Y₂, hχ1 p hp]
  -- the transported domain and its outer unit normal
  have hΩ' : IsOpen (toPlane '' Ω) := toPlaneCE.toHomeomorph.isOpenMap _ hΩ
  have hb' : Bornology.IsBounded (toPlane '' Ω) :=
    (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane).lipschitz.isBounded_image hb
  have hL' := hasLipschitzBoundary_toPlane hL
  have hν' : AnalysisBase.Domains.IsOuterUnitNormal (toPlane '' Ω) ν :=
    isOuterUnitNormal_of_isOutwardNormal hΩ' hb' hL' (isOutwardNormal_toPlane hν)
  obtain ⟨γ, hγ1, -, -, -, hγ5, -⟩ := bd_trace_theorem hΩ' hb' hL' hν'
  have hBD := hasBDDerivative_of_weakGrad hΩ hg hμ
  have hG := hγ5 (fieldOf g₂ (fun p => -g₁ p)) (epsMeasure μ) hBD
  have hγint := hγ1 (fieldOf g₂ (fun p => -g₁ p)) (memBD_of_hasBDDerivative hBD)
  set σ := AnalysisBase.Sobolev.boundaryMeasure (toPlane '' Ω) with hσ
  have hσfin : IsFiniteMeasure σ :=
    AnalysisBase.Sobolev.isFiniteMeasure_boundaryMeasure hΩ' hb' hL'
  generalize γ (fieldOf g₂ (fun p => -g₁ p)) = a at hγint hG
  have haint : ∀ i, Integrable (fun x => a x i) σ := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integrable_comp hγint
  have hνm : ∀ i, Measurable fun x => ν x i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable.comp hν'.1
  have hνb : ∀ i, ∀ᵐ x ∂σ, ‖ν x i‖ ≤ 1 := fun i => by
    filter_upwards [hν'.2.1] with x hx
    have := PiLp.norm_apply_le (ν x) i
    rwa [hx] at this
  have hI : ∀ i j, Integrable (fun x => a x i * ν x j) σ := fun i j =>
    (haint i).mul_bdd (hνm j).aestronglyMeasurable (hνb j)
  -- a smooth function times an integrable function is integrable
  have hφI : ∀ {φ : Plane → ℝ}, Continuous φ → HasCompactSupport φ →
      ∀ {F : Plane → ℝ}, Integrable F σ → Integrable (fun x => φ x * F x) σ := by
    intro φ hc hk F hF
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hk
    simpa [mul_comm] using hF.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)
  -- step 1: the flux `γw · ν` vanishes on the boundary
  have hflux : ∀ᵐ x ∂σ, a x 0 * ν x 0 + a x 1 * ν x 1 = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hI 0 0).add (hI 1 1)).locallyIntegrable
      ?_
    intro φ hφ hφc
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hd : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
    have hΦ1 : ContDiff ℝ ∞ (fun q => φ (toPlane q)) := hφ.comp contDiff_toPlane
    have hΦk : HasCompactSupport (fun q => φ (toPlane q)) :=
      hφc.comp_isClosedEmbedding toPlaneCE.toHomeomorph.isClosedEmbedding
    obtain ⟨hA, hB, -, -⟩ := hg.ibp_test hΦ1 hΦk
    have h00 := hG φ hφ1 hφc 0 0
    have h11 := hG φ hφ1 hφc 1 1
    rw [lhs00 hd, eps00 hφ.continuous hφc] at h00
    rw [lhs11 hd, eps11 hφ.continuous hφc] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00 h11
    have r0 : ∫ x, φ x * ((a x 0 * ν x 0 + a x 0 * ν x 0) / 2) ∂σ =
        ∫ x, φ x * (a x 0 * ν x 0) ∂σ :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have r1 : ∫ x, φ x * ((a x 1 * ν x 1 + a x 1 * ν x 1) / 2) ∂σ =
        ∫ x, φ x * (a x 1 * ν x 1) ∂σ :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have hneg : ∫ p in Ω, -(g₁ p * dy (fun q => φ (toPlane q)) p) =
        -∫ p in Ω, g₁ p * dy (fun q => φ (toPlane q)) p := integral_neg _
    have hsplit : ∫ x, φ x • (a x 0 * ν x 0 + a x 1 * ν x 1) ∂σ =
        (∫ x, φ x * (a x 0 * ν x 0) ∂σ) + ∫ x, φ x * (a x 1 * ν x 1) ∂σ := by
      rw [← integral_add (hφI hφ.continuous hφc (hI 0 0)) (hφI hφ.continuous hφc (hI 1 1))]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
    rw [hsplit, ← r0, ← r1, ← h00, ← h11, hneg, hA, hB]
    ring
  -- step 2: the two Green formulas for `Y₁` and `Y₂`
  have hYc₁ : Continuous (liftFn Y₁) := (contDiff_liftFn hY₁).continuous
  have hYc₂ : Continuous (liftFn Y₂) := (contDiff_liftFn hY₂).continuous
  have hkk₁ : HasCompactSupport (liftFn Y₁) := hasCompactSupport_liftFn k₁
  have hkk₂ : HasCompactSupport (liftFn Y₂) := hasCompactSupport_liftFn k₂
  have hc₁ : ContDiff ℝ 1 (liftFn Y₁) := (contDiff_liftFn hY₁).of_le (by norm_num)
  have hc₂ : ContDiff ℝ 1 (liftFn Y₂) := (contDiff_liftFn hY₂).of_le (by norm_num)
  have hdd₁ : Differentiable ℝ (liftFn Y₁) := hc₁.differentiable one_ne_zero
  have hdd₂ : Differentiable ℝ (liftFn Y₂) := hc₂.differentiable one_ne_zero
  have G1 := hG (liftFn Y₁) hc₁ hkk₁ 0 0
  have G2 := hG (liftFn Y₂) hc₂ hkk₂ 0 1
  rw [lhs00 hdd₁, eps00 hYc₁ hkk₁] at G1
  rw [lhs01 hdd₂, eps01 hYc₂ hkk₂] at G2
  simp only [liftFn_toPlane, liftFn_comp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at G1 G2
  have cx₂ : Continuous (dx Y₂) := continuous_fderiv_apply_one (contDiff_one_of_two hY₂) _
  have cy₂ : Continuous (dy Y₂) := continuous_fderiv_apply_one (contDiff_one_of_two hY₂) _
  have iA : IntegrableOn (fun p => g₂ p * dy Y₂ p) Ω :=
    integrableOn_mul_cs hg.int_g₂ cy₂ (hasCompactSupport_dy k₂)
  have iB : IntegrableOn (fun p => g₁ p * dx Y₂ p) Ω :=
    integrableOn_mul_cs hg.int_g₁ cx₂ (hasCompactSupport_dx k₂)
  rw [integral_lin2 iA iB] at G2
  -- the boundary integral
  have hB₁ : Integrable (fun x => liftFn Y₁ x * (a x 0 * ν x 0)) σ := hφI hYc₁ hkk₁ (hI 0 0)
  have hB₂ : Integrable (fun x => liftFn Y₂ x * (a x 0 * ν x 1 + a x 1 * ν x 0)) σ :=
    hφI hYc₂ hkk₂ ((hI 0 1).add (hI 1 0))
  have r1 : ∫ x, liftFn Y₁ x * ((a x 0 * ν x 0 + a x 0 * ν x 0) / 2) ∂σ =
      ∫ x, liftFn Y₁ x * (a x 0 * ν x 0) ∂σ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have r2 : ∫ x, liftFn Y₂ x * ((a x 0 * ν x 1 + a x 1 * ν x 0) / 2) ∂σ =
      1 / 2 * ∫ x, liftFn Y₂ x * (a x 0 * ν x 1 + a x 1 * ν x 0) ∂σ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [r1] at G1
  rw [r2] at G2
  have hbd0 : 2 * (∫ x, liftFn Y₁ x * (a x 0 * ν x 0) ∂σ) -
      ∫ x, liftFn Y₂ x * (a x 0 * ν x 1 + a x 1 * ν x 0) ∂σ = 0 := by
    rw [← integral_const_mul, ← integral_sub (hB₁.const_mul 2) hB₂]
    refine integral_eq_zero_of_ae ?_
    have hfr : ∀ᵐ x ∂σ, x ∈ frontier (toPlane '' Ω) :=
      ae_restrict_mem isClosed_frontier.measurableSet
    have hbc : ∀ᵐ x ∂σ, 2 * Z₁ (x 0, x 1) * ν x 0 * ν x 1 +
        Z₂ (x 0, x 1) * (ν x 0 ^ 2 - ν x 1 ^ 2) = 0 := by
      rw [hσ, boundaryMeasure_eq]
      exact hbdry
    have hun : ∀ᵐ x ∂σ, ν x 0 ^ 2 + ν x 1 ^ 2 = 1 := by
      filter_upwards [hν'.2.1] with x hx
      rw [EuclideanSpace.norm_eq] at hx
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hx
      exact (Real.sqrt_eq_one).1 hx
    filter_upwards [hflux, hbc, hun, hfr] with x h1 h2 h3 h4
    have hcl : ofPlane x ∈ closure Ω := by
      have h5 : x ∈ closure (toPlane '' Ω) := h4.1
      have key : toPlane '' closure Ω = closure (toPlane '' Ω) :=
        toPlaneCE.toHomeomorph.image_closure Ω
      rw [← key] at h5
      obtain ⟨q, hq, rfl⟩ := h5
      simpa using hq
    have e1 : liftFn Y₁ x = Z₁ (x 0, x 1) := hYZ₁ _ hcl
    have e2 : liftFn Y₂ x = Z₂ (x 0, x 1) := hYZ₂ _ hcl
    have := boundary_algebra h1 h3 h2
    simp only [Pi.zero_apply, e1, e2]
    linarith
  -- step 3: the interior integral
  have hint0 := interior_zero hΩ hg hY₁ hY₂ k₁ k₂
    (fun p hp => hYZ₁ p (subset_closure hp)) (fun p hp => hYZ₂ p (subset_closure hp)) hint
  -- conclusion
  have hae : ∀ᵐ p ∂μ.variation, p ∈ Ω := by
    rw [ae_iff]
    exact hμ.2.1
  have e₁ : (∫ᵛ p, Z₁ p ∂•μ) = ∫ᵛ p, Y₁ p ∂•μ :=
    VectorMeasure.integral_congr_ae (by
      filter_upwards [hae] with p hp
      exact (hYZ₁ p (subset_closure hp)).symm)
  have e₂ : (∫ᵛ p, Z₂ p ∂•μ) = ∫ᵛ p, Y₂ p ∂•μ :=
    VectorMeasure.integral_congr_ae (by
      filter_upwards [hae] with p hp
      exact (hYZ₂ p (subset_closure hp)).symm)
  unfold measurePairing
  rw [e₁, e₂]
  linarith

end SmoothOpt

end CrowdCollision
