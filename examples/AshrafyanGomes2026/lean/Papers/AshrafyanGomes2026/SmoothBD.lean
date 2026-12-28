/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothMeasure

/-!
# `D^⊥h` has the bounded deformation `epsMeasure μ`

For `h ∈ W^{1,1}(Ω)` with weak gradient `(g₁, g₂)` (`WeakGrad`) and a vector measure `μ`
representing `TD²h` (`RepresentsTD2`), the field `w = (g₂, -g₁)` of the Euclidean plane has the
symmetric gradient `epsMeasure μ` on `toPlane '' Ω` in the sense of the library's
`HasBDDerivative`, the form in which the trace theorem `bd_trace_theorem` is stated.

The proof checks the identity `∫ (wᵢ ∂ⱼφ + wⱼ ∂ᵢφ)/2 = -∫ φ dεᵢⱼ` for the four pairs `(i, j)`, by
the integration by parts of `WeakGrad`, the symmetry of the second derivatives, and the
representation `⟨TD²h, Φ⟩ = ∫ Φ · dμ` of `RepresentsTD2`.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Filter Topology AnalysisBase.BoundedVariation Coerc
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)} {h g₁ g₂ : ℝ × ℝ → ℝ} {μ : VectorMeasure (ℝ × ℝ) Plane}

theorem dx_zero_fn : dx (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [dx]

theorem dy_zero_fn : dy (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [dy]

theorem contDiff_one_of_infty {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f :=
  hf.of_le (by exact_mod_cast le_top)

theorem integral_lin2 {u v : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω)
    (a b : ℝ) :
    ∫ p in Ω, (a * u p + b * v p) = a * (∫ p in Ω, u p) + b * (∫ p in Ω, v p) := by
  rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul, integral_const_mul]

/-- The first component of the integral of a test function against the measure representing
`TD²h`. -/
theorem repr_zero (hμ : RepresentsTD2 Ω h μ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsTestFn Ω Φ) :
    (∫ᵛ p, Φ p ∂•μ) 0 = 2 * ∫ p in Ω, h p * dx (dy Φ) p := by
  have h1 := hμ.2.2 Φ (fun _ => 0) hΦ Relaxed.isTestFn_zero
  simp only [TD2Pairing, measurePairing, dx_zero_fn, dy_zero_fn] at h1
  simp only [VectorMeasure.integral_zero, PiLp.zero_apply, add_zero] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

/-- The second component of the integral of a test function against the measure representing
`TD²h`. -/
theorem repr_one (hμ : RepresentsTD2 Ω h μ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsTestFn Ω Φ) :
    (∫ᵛ p, Φ p ∂•μ) 1 = ∫ p in Ω, h p * (dx (dx Φ) p - dy (dy Φ) p) := by
  have h1 := hμ.2.2 (fun _ => 0) Φ Relaxed.isTestFn_zero hΦ
  simp only [TD2Pairing, measurePairing, dx_zero_fn, dy_zero_fn] at h1
  simp only [VectorMeasure.integral_zero, PiLp.zero_apply, zero_add] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

/-- The four integrations by parts against the derivatives of a test function. -/
theorem WeakGrad.ibp_test (hg : WeakGrad Ω h g₁ g₂) {Φ : ℝ × ℝ → ℝ} (hΦ1 : ContDiff ℝ ∞ Φ)
    (hΦ2 : HasCompactSupport Φ) :
    (∫ p in Ω, g₂ p * dx Φ p = -∫ p in Ω, h p * dx (dy Φ) p) ∧
    (∫ p in Ω, g₁ p * dy Φ p = -∫ p in Ω, h p * dx (dy Φ) p) ∧
    (∫ p in Ω, g₂ p * dy Φ p = -∫ p in Ω, h p * dy (dy Φ) p) ∧
    (∫ p in Ω, g₁ p * dx Φ p = -∫ p in Ω, h p * dx (dx Φ) p) := by
  have hx : ContDiff ℝ 1 (dx Φ) := contDiff_one_of_infty (contDiff_dx hΦ1)
  have hy : ContDiff ℝ 1 (dy Φ) := contDiff_one_of_infty (contDiff_dy hΦ1)
  have cx : HasCompactSupport (dx Φ) := hasCompactSupport_dx hΦ2
  have cy : HasCompactSupport (dy Φ) := hasCompactSupport_dy hΦ2
  refine ⟨?_, hg.ibp_x hy cy, hg.ibp_y hy cy, hg.ibp_x hx cx⟩
  rw [hg.ibp_y hx cx]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [dx_dy_comm hΦ1 p]

/-- The coordinate derivatives of a differentiable function of the Euclidean plane, in the plane
`ℝ × ℝ`. -/
theorem coordDeriv_comp_eq {φ : Plane → ℝ} (hd : Differentiable ℝ φ) (p : ℝ × ℝ) (j : Fin 2) :
    coordDeriv φ j (toPlane p) =
      ![dx (fun q => φ (toPlane q)) p, dy (fun q => φ (toPlane q)) p] j := by
  fin_cases j
  · simp [dx_comp hd p]
  · simp [dy_comp hd p]

/-- The pairing of `w = (g₂, -g₁)` with a function, transported to the plane `ℝ × ℝ`. -/
theorem lhs_transport {φ : Plane → ℝ} (hd : Differentiable ℝ φ) (i j : Fin 2) :
    (∫ x in toPlane '' Ω, (fieldOf g₂ (fun p => -g₁ p) x i * coordDeriv φ j x +
        fieldOf g₂ (fun p => -g₁ p) x j * coordDeriv φ i x) / 2) =
      ∫ p in Ω, (![g₂ p, -g₁ p] i * ![dx (fun q => φ (toPlane q)) p,
          dy (fun q => φ (toPlane q)) p] j +
        ![g₂ p, -g₁ p] j * ![dx (fun q => φ (toPlane q)) p,
          dy (fun q => φ (toPlane q)) p] i) / 2 := by
  rw [integral_image]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [fieldOf_toPlane, coordDeriv_comp_eq hd]

/-- The integral of a continuous function with compact support against the signed measure
`epsMeasure μ i j`. -/
theorem integral_epsMeasure [IsFiniteMeasure μ.variation] {φ : Plane → ℝ} (hc : Continuous φ)
    (hk : HasCompactSupport φ) (i j : Fin 2) :
    (∫ᵛ x, φ x ∂•(epsMeasure μ i j)) =
      (if i = j then (if i = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * (∫ᵛ p, (fun q =>
          φ (toPlane q)) p ∂•μ) 0 else (-1 / 2 : ℝ) * (∫ᵛ p, (fun q =>
          φ (toPlane q)) p ∂•μ) 1) := by
  have hΦc : Continuous (fun q => φ (toPlane q)) := hc.comp toPlaneCE.continuous
  have hΦk : HasCompactSupport (fun q => φ (toPlane q)) :=
    hk.comp_isClosedEmbedding toPlaneCE.toHomeomorph.isClosedEmbedding
  have hint : (μ.map toPlane).Integrable φ := by
    rw [measurableEmbedding_toPlane.integrable_map_vectorMeasure]
    exact hΦc.integrable_of_hasCompactSupport hΦk
  have hmap : ∀ k : Fin 2, (∫ᵛ x, φ x ∂•(compMeasure (μ.map toPlane) k)) =
      (∫ᵛ p, (fun q => φ (toPlane q)) p ∂•μ) k := fun k => by
    rw [integral_compMeasure _ hint k, measurableEmbedding_toPlane.integral_map_vectorMeasure]
  fin_cases i <;> fin_cases j <;>
    simp [epsMeasure, epsOf, VectorMeasure.integral_smul_vectorMeasure, hmap]

/-- **`D^⊥h` has the bounded deformation `epsMeasure μ`.** -/
theorem hasBDDerivative_of_weakGrad (hΩ : IsOpen Ω) (hg : WeakGrad Ω h g₁ g₂)
    (hμ : RepresentsTD2 Ω h μ) :
    HasBDDerivative (toPlane '' Ω) (fieldOf g₂ (fun p => -g₁ p)) (epsMeasure μ) := by
  have : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  have hvar := variation_map_toPlane μ
  have hfin : IsFiniteMeasure (μ.map toPlane).variation := by
    rw [hvar]; infer_instance
  have hfinε : ∀ i j, IsFiniteMeasure (epsMeasure μ i j).variation := fun i j =>
    isFiniteMeasure_of_le _ (variation_epsMeasure_le μ i j)
  have hΩ' : IsOpen (toPlane '' Ω) := toPlaneCE.toHomeomorph.isOpenMap _ hΩ
  refine ⟨integrable_fieldOf hg.int_g₂ hg.int_g₁.neg, epsMeasure_symm μ,
    fun i j => measure_lt_top _ _, fun i j => ?_, fun φ i j => ?_⟩
  · refine le_antisymm ?_ bot_le
    refine ((variation_epsMeasure_le μ i j) _).trans ?_
    rw [hvar, Measure.map_apply measurableEmbedding_toPlane.measurable hΩ'.measurableSet.compl,
      Set.preimage_compl, toPlane_injective.preimage_image]
    exact hμ.2.1.le
  · refine ⟨φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact, ?_⟩
    have hΦ : IsTestFn Ω (fun q => φ.val (toPlane q)) :=
      isTestFn_comp' φ.smooth φ.compact φ.inside
    obtain ⟨hA, hB, hC, hD⟩ := hg.ibp_test hΦ.1 hΦ.2.1
    have hP0 := repr_zero hμ hΦ
    have hP1 := repr_one hμ hΦ
    have e := integral_epsMeasure (μ := μ) φ.smooth.continuous φ.compact i j
    rw [lhs_transport (φ.smooth.differentiable (by simp)), e]
    have i1 : ∀ {u ψ : ℝ × ℝ → ℝ}, IntegrableOn u Ω → Continuous ψ → HasCompactSupport ψ →
        IntegrableOn (fun p => u p * ψ p) Ω := fun hu hψ hc => integrableOn_mul_cs hu hψ hc
    have cx := (contDiff_dx hΦ.1).continuous
    have cy := (contDiff_dy hΦ.1).continuous
    have kx := hasCompactSupport_dx hΦ.2.1
    have ky := hasCompactSupport_dy hΦ.2.1
    have cxx := (contDiff_dx (contDiff_dx hΦ.1)).continuous
    have cyy := (contDiff_dy (contDiff_dy hΦ.1)).continuous
    have kxx := hasCompactSupport_dx kx
    have kyy := hasCompactSupport_dy ky
    have eP : ∫ p in Ω, h p * (dx (dx fun q => φ.val (toPlane q)) p -
        dy (dy fun q => φ.val (toPlane q)) p) =
        (∫ p in Ω, h p * dx (dx fun q => φ.val (toPlane q)) p) -
          ∫ p in Ω, h p * dy (dy fun q => φ.val (toPlane q)) p := by
      rw [← integral_sub (i1 hg.int_h cxx (hasCompactSupport_dx kx))
        (i1 hg.int_h cyy (hasCompactSupport_dy ky))]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    have case01 : ∀ (hC : ∫ p in Ω, g₂ p * dy (fun q => φ.val (toPlane q)) p =
          -∫ p in Ω, h p * dy (dy fun q => φ.val (toPlane q)) p)
        (hD : ∫ p in Ω, g₁ p * dx (fun q => φ.val (toPlane q)) p =
          -∫ p in Ω, h p * dx (dx fun q => φ.val (toPlane q)) p),
        ∫ p in Ω, (g₂ p * dy (fun q => φ.val (toPlane q)) p +
          -g₁ p * dx (fun q => φ.val (toPlane q)) p) / 2 =
        -(-1 / 2 * ((∫ p in Ω, h p * dx (dx fun q => φ.val (toPlane q)) p) -
          ∫ p in Ω, h p * dy (dy fun q => φ.val (toPlane q)) p)) := by
      intro hC hD
      have e : ∫ p in Ω, (g₂ p * dy (fun q => φ.val (toPlane q)) p +
          -g₁ p * dx (fun q => φ.val (toPlane q)) p) / 2 =
          (1 / 2) * (∫ p in Ω, g₂ p * dy (fun q => φ.val (toPlane q)) p) +
            (-1 / 2) * (∫ p in Ω, g₁ p * dx (fun q => φ.val (toPlane q)) p) := by
        rw [← integral_lin2 (i1 hg.int_g₂ cy ky) (i1 hg.int_g₁ cx kx)]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
      rw [e, hC, hD]
      ring
    have case10 : ∀ (hC : ∫ p in Ω, g₂ p * dy (fun q => φ.val (toPlane q)) p =
          -∫ p in Ω, h p * dy (dy fun q => φ.val (toPlane q)) p)
        (hD : ∫ p in Ω, g₁ p * dx (fun q => φ.val (toPlane q)) p =
          -∫ p in Ω, h p * dx (dx fun q => φ.val (toPlane q)) p),
        ∫ p in Ω, (-g₁ p * dx (fun q => φ.val (toPlane q)) p +
          g₂ p * dy (fun q => φ.val (toPlane q)) p) / 2 =
        -(-1 / 2 * ((∫ p in Ω, h p * dx (dx fun q => φ.val (toPlane q)) p) -
          ∫ p in Ω, h p * dy (dy fun q => φ.val (toPlane q)) p)) := by
      intro hC hD
      have e : ∫ p in Ω, (-g₁ p * dx (fun q => φ.val (toPlane q)) p +
          g₂ p * dy (fun q => φ.val (toPlane q)) p) / 2 =
          (1 / 2) * (∫ p in Ω, g₂ p * dy (fun q => φ.val (toPlane q)) p) +
            (-1 / 2) * (∫ p in Ω, g₁ p * dx (fun q => φ.val (toPlane q)) p) := by
        rw [← integral_lin2 (i1 hg.int_g₂ cy ky) (i1 hg.int_g₁ cx kx)]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
      rw [e, hC, hD]
      ring
    fin_cases i <;> fin_cases j
    · -- (0, 0)
      simp only [Fin.zero_eta, Fin.isValue, if_true, Matrix.cons_val_zero]
      rw [hP0]
      have : ∫ p in Ω, (g₂ p * dx (fun q => φ.val (toPlane q)) p +
          g₂ p * dx (fun q => φ.val (toPlane q)) p) / 2 =
          ∫ p in Ω, g₂ p * dx (fun q => φ.val (toPlane q)) p := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only; ring
      rw [this, hA]
      ring
    · -- (0, 1)
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Fin.reduceEq, if_false]
      rw [hP1, eP, case01 hC hD]
    · -- (1, 0)
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Fin.reduceEq, if_false]
      rw [hP1, eP, case10 hC hD]
    · -- (1, 1)
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, if_true,
        one_ne_zero, if_false, Matrix.cons_val_zero]
      rw [hP0]
      have : ∫ p in Ω, (-g₁ p * dy (fun q => φ.val (toPlane q)) p +
          -g₁ p * dy (fun q => φ.val (toPlane q)) p) / 2 =
          -∫ p in Ω, g₁ p * dy (fun q => φ.val (toPlane q)) p := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
      rw [this, hB]
      ring

end SmoothOpt

end CrowdCollision
