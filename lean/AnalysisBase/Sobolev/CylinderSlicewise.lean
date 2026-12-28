/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Lp.Iterated
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Sobolev.CylinderSmoothing
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Sobolev.CylinderW2p
import AnalysisBase.Sobolev.TorusMollifier
import AnalysisBase.Sobolev.TorusW2p
import AnalysisBase.FunctionalAnalysis.Reflexive

/-!
# Slicewise characterization of cylinder Sobolev spaces

On the space-time cylinder `(0, T) × 𝕋ᵈ` equipped with `cylinderMeasure d T`, the library defines
the Sobolev spaces `Lᵖ(0, T; W^{1,p}(𝕋ᵈ))` and `Lᵖ(0, T; W^{2,p}(𝕋ᵈ))` as closed weak-derivative
graphs inside products of `CylinderLp d T p = Lp ℝ p (cylinderMeasure d T)`. This module proves
that these product-measure spaces coincide slice by slice with joint measurability,
almost-everywhere slice membership in `Torus.W1p d p` or `TorusW2p.W2p d p`, and `p`-integrability
(essential boundedness when `p = ∞`) of the slice norms in time, for all `1 ≤ p ≤ ∞`, all
dimensions `d : ℕ` (including `d = 0`), and all `T : ℝ` (trivial when `T ≤ 0`).

## Main declarations

* `hasWeakDeriv_integral_c1_cell`, `hasWeakDeriv_integral_c1_torus`: torus weak derivatives test
  against `C¹` periodic Euclidean functions by mollifying the integrable functions (`p = 1`).
* `hasWeakSpaceDeriv_iff_ae_hasWeakDeriv`: equivalence between `HasWeakSpaceDeriv` on the cylinder
  and `HasWeakDeriv` on almost every time slice for cylinder-integrable functions.
* `hasWeakSpaceHessian_iff_ae_hasWeakHessian`: slicewise equivalence for `HasWeakSpaceHessian`.
* `eLpNorm_cylinder_eq_iterated`, `memLp_cylinder_iff_slicewise`: cylinder `L^p` norm equals the
  iterated slice `L^p` norm via `AnalysisBase.Lp.eLpNorm_prod_eq_eLpNorm_eLpNorm` for all
  `p : ℝ≥0∞`, including `p = ∞`.
* `memLp_hasWeakSpaceDeriv_iff_slicewise`: full slicewise characterization of `L^p` functions with
  `L^p` weak spatial gradients for all `1 ≤ p ≤ ∞`.
* `SpaceW1pJet`, `weakSpaceGradientGraph`, `SpaceW1p`: Banach space `Lᵖ(0, T; W^{1,p}(𝕋ᵈ))` with
  continuous projections `SpaceW1p.value`, `SpaceW1p.gradient`, constructor
  `SpaceW1p.ofWeakSpaceGradient`, forgetful maps `SpaceW1p.ofSobolevGraph` and
  `SpaceW2p.toSpaceW1p`, and slicewise characterization
  `exists_spaceW1p_value_ae_eq_iff_slicewise`.
* `memLp_hasWeakSpaceHessian_iff_slicewise`, `exists_spaceW2p_value_ae_eq_iff_slicewise`:
  slicewise characterization of `CylinderW2p.SpaceW2p d T p = Lᵖ(0, T; W^{2,p}(𝕋ᵈ))`.
* `exists_parabolicW2p_toSobolevGraph_eq_iff_slicewise`: characterization of the image of
  `CylinderW2p.ParabolicW2p.toSobolevGraph` inside `SobolevGraph d T p`.

Context references: L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.9.2
(`evansPartialDifferentialEquations2010`); D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, §§7.2–7.3 and §7.5 (`GilTru`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev.CylinderSlicewise

noncomputable section

/-! ### Result 1: Torus weak derivatives test against `C¹` periodic functions -/

private theorem tendsto_integral_smoothConvolution_mul_cell {d : ℕ}
    {u : UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (torusMeasure d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (hφp : IsPeriodic φ) :
    Tendsto (fun ε : ℝ => ∫ x in euclideanCell d,
      TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε)
        ((memLp_one_iff_integrable.mpr hu).toLp u) x * φ x)
      (𝓝[>] 0) (𝓝 (∫ x in euclideanCell d, u (torusQuotient d x) * φ x)) := by
  let uLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hu).toLp u
  let φT : UnitAddTorus (Fin d) → ℝ := φ ∘ torusSection d
  have hφT : MemLp φT ⊤ (torusMeasure d) := continuous_comp_torusSection_memLp_top hφ
  let L : Lp ℝ 1 (torusMeasure d) →L[ℝ] ℝ := Torus.testPairing (p := 1) hφT
  have hL_moll (ε : ℝ) :
      L (TorusMollifier.smoothConvolutionLp 1 (TorusMollifier.torusMollifier d ε) uLp) =
        ∫ x in euclideanCell d,
          TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp x * φ x := by
    rw [Torus.testPairing_apply]
    have hae := TorusMollifier.smoothConvolutionLp_ae 1 (TorusMollifier.torusMollifier d ε) uLp
    have h1 :
        (∫ x, TorusMollifier.smoothConvolutionLp 1 (TorusMollifier.torusMollifier d ε) uLp x *
            φT x ∂torusMeasure d) =
          ∫ x, (TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp).toTorus x *
            φT x ∂torusMeasure d :=
      integral_congr_ae (hae.mono fun x hx => congrArg (· * φT x) hx)
    have h2 :
        (∫ x, (TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp).toTorus x *
            φT x ∂torusMeasure d) =
          ∫ x in euclideanCell d,
            (TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp).toTorus
              (torusQuotient d x) * φT (torusQuotient d x) :=
      integral_lift d _
    have h3 :
        (∫ x in euclideanCell d,
            (TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp).toTorus
              (torusQuotient d x) * φT (torusQuotient d x)) =
          ∫ x in euclideanCell d,
            TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) uLp x * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hper : φT (torusQuotient d x) = φ x := hφp.periodize_restrict x
      exact congrArg₂ (· * ·) (SmoothPeriodic.toTorus_lift _ x) hper
    exact h1.trans (h2.trans h3)
  have hL_u : L uLp = ∫ x in euclideanCell d, u (torusQuotient d x) * φ x := by
    rw [Torus.testPairing_apply]
    have h1 : (∫ x, uLp x * φT x ∂torusMeasure d) = ∫ x, u x * φT x ∂torusMeasure d :=
      integral_congr_ae
        ((MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hu)).mono fun x hx =>
          congrArg (· * φT x) hx)
    have h2 : (∫ x, u x * φT x ∂torusMeasure d) =
        ∫ x in euclideanCell d, u (torusQuotient d x) * φT (torusQuotient d x) :=
      integral_lift d _
    have h3 : (∫ x in euclideanCell d, u (torusQuotient d x) * φT (torusQuotient d x)) =
        ∫ x in euclideanCell d, u (torusQuotient d x) * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hper : φT (torusQuotient d x) = φ x := hφp.periodize_restrict x
      exact congrArg (u (torusQuotient d x) * ·) hper
    exact h1.trans (h2.trans h3)
  have ht := (L.continuous.tendsto uLp).comp
    (TorusMollifier.tendsto_mollify_Lp ENNReal.one_ne_top uLp)
  rw [hL_u] at ht
  exact ht.congr hL_moll

/-- Torus weak derivatives satisfy integration by parts on `euclideanCell d` against every `C¹`
periodic Euclidean function `ψ`. -/
theorem hasWeakDeriv_integral_c1_cell {d : ℕ} {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakDeriv i f g) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψp : IsPeriodic ψ) :
    (∫ x in euclideanCell d, g (torusQuotient d x) * ψ x) =
      -(∫ x in euclideanCell d, f (torusQuotient d x) * partialDeriv i ψ x) := by
  let fLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr h.1).toLp f
  let gLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr h.2.1).toLp g
  have hdψ_cont : Continuous (partialDeriv i ψ) :=
    (hψ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hlim_lhs := tendsto_integral_smoothConvolution_mul_cell h.2.1 hψ.continuous hψp
  have hlim_rhs := (tendsto_integral_smoothConvolution_mul_cell h.1 hdψ_cont
    (hψp.partialDeriv i)).neg
  have heq : ∀ ε : ℝ,
      (∫ x in euclideanCell d,
          TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) gLp x * ψ x) =
        -(∫ x in euclideanCell d,
          TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) fLp x *
            partialDeriv i ψ x) := by
    intro ε
    let fε : SmoothPeriodic d :=
      TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) fLp
    have hcomm : ∀ x, partialDeriv i fε x =
        TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) gLp x :=
      TorusMollifier.partialDeriv_smoothConvolution_of_hasWeakDeriv
        (TorusMollifier.torusMollifier d ε) h
    have hibp := CylinderGreen.periodic_cell_integration_by_parts_c1
      (fε.smooth.of_le (by simp)) hψ fε.periodic hψp i
    calc
      (∫ x in euclideanCell d,
          TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) gLp x * ψ x) =
          ∫ x in euclideanCell d, partialDeriv i fε x * ψ x := by
        simp_rw [hcomm]
      _ = -(∫ x in euclideanCell d, fε x * partialDeriv i ψ x) := hibp
  exact tendsto_nhds_unique (hlim_lhs.congr heq) hlim_rhs

/-- Torus integration-by-parts form of `hasWeakDeriv_integral_c1_cell` against the section
evaluation of any `C¹` periodic Euclidean test `ψ`. -/
theorem hasWeakDeriv_integral_c1_torus {d : ℕ} {i : Fin d} {f g : UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakDeriv i f g) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψp : IsPeriodic ψ) :
    (∫ x, g x * ψ (torusSection d x) ∂torusMeasure d) =
      -(∫ x, f x * partialDeriv i ψ (torusSection d x) ∂torusMeasure d) := by
  rw [integral_lift d, integral_lift d]
  have h1 : (fun x => g (torusQuotient d x) * ψ (torusSection d (torusQuotient d x))) =
      fun x => g (torusQuotient d x) * ψ x := by
    ext x
    have hx : ψ (torusSection d (torusQuotient d x)) = ψ x := hψp.periodize_restrict x
    rw [hx]
  have h2 :
      (fun x => f (torusQuotient d x) * partialDeriv i ψ (torusSection d (torusQuotient d x))) =
        fun x => f (torusQuotient d x) * partialDeriv i ψ x := by
    ext x
    have hx : partialDeriv i ψ (torusSection d (torusQuotient d x)) = partialDeriv i ψ x :=
      (hψp.partialDeriv i).periodize_restrict x
    rw [hx]
  rw [h1, h2]
  exact hasWeakDeriv_integral_c1_cell h hψ hψp

/-! ### Results 2–3: Slicewise weak spatial derivatives and weak spatial Hessians -/

/-- A cylinder-integrable pair `(f, g)` satisfies `HasWeakSpaceDeriv i f g` on `(0, T) × 𝕋ᵈ` iff
almost every time slice `(f (t, ·), g (t, ·))` satisfies `HasWeakDeriv i` on `𝕋ᵈ`. -/
theorem hasWeakSpaceDeriv_iff_ae_hasWeakDeriv {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hg : Integrable g (cylinderMeasure d T)) :
    HasWeakSpaceDeriv (T := T) i f g ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasWeakDeriv i (fun x => f (t, x)) (fun x => g (t, x)) := by
  constructor
  · exact AnalysisBase.Sobolev.ae_hasWeakDeriv_of_hasWeakSpaceDeriv
  · intro hslice
    refine ⟨hf, hg, fun φ => ?_⟩
    have hgf : Integrable (fun z => g z * φ.toCylinder z) (cylinderMeasure d T) :=
      integrable_mul_test hg (φ.toCylinder_memLp_top T)
    have hff : Integrable (fun z => f z * φ.spaceDeriv i z) (cylinderMeasure d T) :=
      integrable_mul_test hf (φ.spaceDeriv_memLp_top T i)
    rw [cylinder_fubini hgf, cylinder_fubini hff, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hslice] with t ht
    rw [integral_lift d, integral_lift d]
    simp_rw [C1PeriodicTest.toCylinder_lift, CylinderGreen.spaceDeriv_c1_lift]
    exact hasWeakDeriv_integral_c1_cell ht
      (φ.contDiff.comp (contDiff_const.prodMk contDiff_id)) (φ.periodic t)

/-- Cylinder-integrable families `(f, g, h)` satisfy `HasWeakSpaceHessian` on `(0, T) × 𝕋ᵈ` iff
almost every time slice `(f (t, ·), g · (t, ·), h · · (t, ·))` satisfies `TorusW2p.HasWeakHessian`
on `𝕋ᵈ`. -/
theorem hasWeakSpaceHessian_iff_ae_hasWeakHessian {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    {h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (hg : ∀ i, Integrable (g i) (cylinderMeasure d T))
    (hh : ∀ i j, Integrable (h i j) (cylinderMeasure d T)) :
    CylinderW2p.HasWeakSpaceHessian (T := T) f g h ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        TorusW2p.HasWeakHessian (fun x => f (t, x)) (fun i x => g i (t, x))
          (fun i j x => h i j (t, x)) := by
  have h1 : (∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x)) := by
    rw [ae_all_iff]
    exact forall_congr' fun i => hasWeakSpaceDeriv_iff_ae_hasWeakDeriv hf (hg i)
  have h2 : (∀ i j, HasWeakSpaceDeriv (T := T) i (g j) (h i j)) ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i j, HasWeakDeriv i (fun x => g j (t, x)) (fun x => h i j (t, x)) := by
    simp_rw [ae_all_iff]
    exact forall_congr' fun i => forall_congr' fun j =>
      hasWeakSpaceDeriv_iff_ae_hasWeakDeriv (hg j) (hh i j)
  calc
    CylinderW2p.HasWeakSpaceHessian (T := T) f g h ↔
        (∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) ∧
          ∀ i j, HasWeakSpaceDeriv (T := T) i (g j) (h i j) := Iff.rfl
    _ ↔ (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            ∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x))) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            ∀ i j, HasWeakDeriv i (fun x => g j (t, x)) (fun x => h i j (t, x))) :=
      and_congr h1 h2
    _ ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x))) ∧
            ∀ i j, HasWeakDeriv i (fun x => g j (t, x)) (fun x => h i j (t, x)) :=
      eventually_and.symm
    _ ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          TorusW2p.HasWeakHessian (fun x => f (t, x)) (fun i x => g i (t, x))
            (fun i j x => h i j (t, x)) := Iff.rfl

/-! ### Result 4b: Iterated `L^p` slice norm and `L^p(0, T; W^{1,p}(𝕋ᵈ))` criteria -/

/-- For every `p : ℝ≥0∞` (including `p = 0` and `p = ∞`), the `L^p` extended seminorm on the
cylinder equals the iterated `L^p` extended seminorm of the spatial slices. -/
theorem eLpNorm_cylinder_eq_iterated {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    eLpNorm f p (cylinderMeasure d T) =
      eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
        (volume.restrict (Ioo 0 T)) :=
  AnalysisBase.Lp.eLpNorm_prod_eq_eLpNorm_eLpNorm hf

private theorem ae_eLpNorm_slice_lt_top {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hlt : eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
      (volume.restrict (Ioo 0 T)) < ⊤) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), eLpNorm (fun x => f (t, x)) p (torusMeasure d) < ⊤ := by
  by_cases hp0 : p = 0
  · subst hp0
    filter_upwards [hf.prodMk_left] with t hmeas
    rw [eLpNorm_exponent_zero hmeas]
    exact ENNReal.zero_lt_top
  · by_cases hptop : p = ⊤
    · subst hptop
      have hess : eLpNormEssSup (fun t => eLpNorm (fun x => f (t, x)) ⊤ (torusMeasure d))
          (volume.restrict (Ioo 0 T)) < ⊤ :=
        lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top hlt
      filter_upwards [ae_le_eLpNormEssSup
        (f := fun t => eLpNorm (fun x => f (t, x)) ⊤ (torusMeasure d))
        (μ := volume.restrict (Ioo 0 T))] with t ht
      rw [enorm_eq_self] at ht
      exact lt_of_le_of_lt ht hess
    · have hF := AnalysisBase.Lp.aestronglyMeasurable_eLpNorm_prod_right (p := p) hf
      have hint : (∫⁻ t in Ioo 0 T,
          ‖eLpNorm (fun x => f (t, x)) p (torusMeasure d)‖ₑ ^ p.toReal) < ⊤ :=
        lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hptop hlt
      have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      filter_upwards [ae_lt_top' (hF.enorm.pow_const p.toReal) hint.ne] with t ht
      rw [enorm_eq_self] at ht
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hpos] at ht
      exact lt_irrefl ⊤ ht

/-- An `AEStronglyMeasurable` cylinder function lies in `L^p(cylinderMeasure d T)` iff almost every
time slice lies in `L^p(torusMeasure d)` and the time `eLpNorm` of the slice norms is finite, for
every `p : ℝ≥0∞` (including `p = ∞`). -/
theorem memLp_cylinder_iff_slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    MemLp f p (cylinderMeasure d T) ↔
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x => f (t, x)) p (torusMeasure d)) ∧
        eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
          (volume.restrict (Ioo 0 T)) < ⊤ := by
  constructor
  · intro hmem
    have hlt : eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
        (volume.restrict (Ioo 0 T)) < ⊤ := by
      rw [← eLpNorm_cylinder_eq_iterated hf]
      exact hmem.eLpNorm_lt_top
    exact ⟨(ae_eLpNorm_slice_lt_top hf hlt).mono fun _ ht => ht, hlt⟩
  · rintro ⟨_, hlt⟩
    rw [memLp_iff, eLpNorm_cylinder_eq_iterated hf]
    exact hlt

/-- Slicewise characterization of `L^p` functions with `L^p` weak spatial gradient on the cylinder
for all `1 ≤ p ≤ ∞`, all `d : ℕ`, and all `T : ℝ`. -/
theorem memLp_hasWeakSpaceDeriv_iff_slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hg : ∀ i, AEStronglyMeasurable (g i) (cylinderMeasure d T)) :
    (MemLp f p (cylinderMeasure d T) ∧ (∀ i, MemLp (g i) p (cylinderMeasure d T)) ∧
        ∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) ↔
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          MemLp (fun x => f (t, x)) p (torusMeasure d) ∧
            (∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d)) ∧
            ∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x))) ∧
        eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ ∧
        ∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  constructor
  · rintro ⟨hf_mem, hg_mem, hweak⟩
    obtain ⟨hf_sl, hf_n⟩ := (memLp_cylinder_iff_slicewise hf).mp hf_mem
    have hg_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d) :=
      ae_all_iff.mpr fun i => ((memLp_cylinder_iff_slicewise (hg i)).mp (hg_mem i)).1
    have hg_n : ∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
        (volume.restrict (Ioo 0 T)) < ⊤ := fun i =>
      ((memLp_cylinder_iff_slicewise (hg i)).mp (hg_mem i)).2
    have hw_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x)) :=
      ae_all_iff.mpr fun i =>
        (hasWeakSpaceDeriv_iff_ae_hasWeakDeriv (hf_mem.integrable hp)
          ((hg_mem i).integrable hp)).mp (hweak i)
    refine ⟨?_, hf_n, hg_n⟩
    filter_upwards [hf_sl, hg_sl, hw_sl] with t h1 h2 h3 using ⟨h1, h2, h3⟩
  · rintro ⟨hsl, hf_n, hg_n⟩
    have hf_mem : MemLp f p (cylinderMeasure d T) :=
      (memLp_cylinder_iff_slicewise hf).mpr ⟨hsl.mono fun _ h => h.1, hf_n⟩
    have hg_mem : ∀ i, MemLp (g i) p (cylinderMeasure d T) := fun i =>
      (memLp_cylinder_iff_slicewise (hg i)).mpr ⟨hsl.mono fun _ h => h.2.1 i, hg_n i⟩
    have hweak : ∀ i, HasWeakSpaceDeriv (T := T) i f (g i) := fun i =>
      (hasWeakSpaceDeriv_iff_ae_hasWeakDeriv (hf_mem.integrable hp)
        ((hg_mem i).integrable hp)).mpr (hsl.mono fun _ h => h.2.2 i)
    exact ⟨hf_mem, hg_mem, hweak⟩

/-! ### Result 5: First-order spatial Sobolev space `SpaceW1p d T p = Lᵖ(0, T; W^{1,p}(𝕋ᵈ))` -/

/-- Value and coordinate spatial gradient classes in `CylinderLp d T p`, equipped with the
inherited finite-product maximum norm. -/
abbrev SpaceW1pJet (d : ℕ) (T : ℝ) (p : ℝ≥0∞) :=
  CylinderLp d T p × (Fin d → CylinderLp d T p)

private def jetValue {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SpaceW1pJet d T p →L[ℝ] CylinderLp d T p :=
  ContinuousLinearMap.fst ℝ _ _

private def jetGrad {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    SpaceW1pJet d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private def spaceGradResidual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : Fin d) (φ : C1PeriodicTest d) : SpaceW1pJet d T p →L[ℝ] ℝ :=
  (Cylinder.testPairing φ.toCylinder (φ.toCylinder_memLp_top T)).comp (jetGrad i) +
    (Cylinder.testPairing (φ.spaceDeriv i) (φ.spaceDeriv_memLp_top T i)).comp jetValue

/-- Closed weak spatial gradient graph inside `SpaceW1pJet d T p`. -/
def weakSpaceGradientGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (SpaceW1pJet d T p) :=
  ⨅ a : Fin d × C1PeriodicTest d, (spaceGradResidual (T := T) (p := p) a.1 a.2).ker

/-- Spatial first-order Sobolev space `Lᵖ(0, T; W^{1,p}(𝕋ᵈ))` on the cylinder `(0, T) × 𝕋ᵈ` for
`1 ≤ p ≤ ∞`. -/
abbrev SpaceW1p (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  ↥(weakSpaceGradientGraph d T p)

/-- Membership in `weakSpaceGradientGraph` is equivalent to `HasWeakSpaceDeriv i` for every
coordinate `i : Fin d`. -/
theorem mem_weakSpaceGradientGraph_iff {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW1pJet d T p) :
    u ∈ weakSpaceGradientGraph d T p ↔ ∀ i, HasWeakSpaceDeriv (T := T) i u.1 (u.2 i) := by
  have hint : ∀ w : CylinderLp d T p, Integrable w (cylinderMeasure d T) := fun w =>
    (Lp.memLp w).integrable Fact.out
  simp only [weakSpaceGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    spaceGradResidual, ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply,
    jetValue, jetGrad, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, Cylinder.testPairing_apply, Prod.forall]
  constructor
  · intro h i
    exact ⟨hint _, hint _, fun φ => eq_neg_of_add_eq_zero_left (h i φ)⟩
  · intro h i φ
    exact eq_neg_iff_add_eq_zero.mp ((h i).2.2 φ)

/-- `weakSpaceGradientGraph d T p` is norm closed in `SpaceW1pJet d T p`. -/
theorem weakSpaceGradientGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakSpaceGradientGraph d T p : Set (SpaceW1pJet d T p)) := by
  simp only [weakSpaceGradientGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun a : Fin d × C1PeriodicTest d =>
    (spaceGradResidual (T := T) (p := p) a.1 a.2).isClosed_ker

/-- `SpaceW1p d T p` is a Banach space for every `1 ≤ p ≤ ∞`. -/
instance spaceW1p_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (SpaceW1p d T p) :=
  (weakSpaceGradientGraph_isClosed d T p).completeSpace_coe

namespace SpaceW1p

/-- Value coordinate projection `SpaceW1p d T p →L[ℝ] CylinderLp d T p`. -/
def value {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SpaceW1p d T p →L[ℝ] CylinderLp d T p :=
  jetValue.comp (weakSpaceGradientGraph d T p).subtypeL

/-- First-order spatial derivative projection `SpaceW1p d T p →L[ℝ] CylinderLp d T p`. -/
def gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    SpaceW1p d T p →L[ℝ] CylinderLp d T p :=
  (jetGrad i).comp (weakSpaceGradientGraph d T p).subtypeL

/-- Every element of `SpaceW1p d T p` satisfies `HasWeakSpaceDeriv` in its value and gradient
coordinates. -/
theorem hasWeakSpaceDeriv {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW1p d T p) (i : Fin d) :
    HasWeakSpaceDeriv (T := T) i (value u) (gradient i u) :=
  (mem_weakSpaceGradientGraph_iff u.val).mp u.property i

/-- Exact characterization of the inherited maximum graph norm on `SpaceW1p d T p` (all `d : ℕ`). -/
theorem norm_eq {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW1p d T p) :
    ‖u‖ = max ‖value u‖ ‖fun i => gradient i u‖ := by
  rw [← Submodule.norm_coe u, Prod.norm_def]
  rfl

/-- `‖value u‖ ≤ ‖u‖` on `SpaceW1p d T p`. -/
theorem norm_value_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW1p d T p) :
    ‖value u‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans_eq (norm_eq u).symm

/-- `‖gradient i u‖ ≤ ‖u‖` on `SpaceW1p d T p`. -/
theorem norm_gradient_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW1p d T p) (i : Fin d) : ‖gradient i u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (fun j => gradient j u) i).trans ((le_max_right _ _).trans_eq (norm_eq u).symm)

/-- The value projection `SpaceW1p.value` is injective. -/
theorem value_injective {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : SpaceW1p d T p → CylinderLp d T p) := by
  intro u v huv
  have hgu : ∀ i, gradient i u = gradient i v := fun i => by
    apply Lp.ext
    have hui : HasWeakSpaceDeriv (T := T) i (value v) (gradient i u) :=
      (hasWeakSpaceDeriv_congr (by rw [huv]) (ae_eq_refl _)).mp (hasWeakSpaceDeriv u i)
    exact hui.unique (hasWeakSpaceDeriv v i)
  exact Subtype.ext (Prod.ext huv (funext hgu))

/-- Assemble an element of `SpaceW1p d T p` from `MemLp` representatives satisfying
`HasWeakSpaceDeriv`. -/
def ofWeakSpaceGradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hw : ∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) : SpaceW1p d T p :=
  let jet : SpaceW1pJet d T p := (hf.toLp f, fun i => (hg i).toLp (g i))
  ⟨jet, (mem_weakSpaceGradientGraph_iff jet).mpr fun i =>
    (hasWeakSpaceDeriv_congr (MemLp.coeFn_toLp hf).symm
      (MemLp.coeFn_toLp (hg i)).symm).mp (hw i)⟩

/-- `SpaceW1p.value` of `ofWeakSpaceGradient f g ...` agrees a.e. with `f`. -/
theorem value_ofWeakSpaceGradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hw : ∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) :
    (value (ofWeakSpaceGradient f g hf hg hw) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] f := by
  dsimp [value, jetValue, ofWeakSpaceGradient]
  exact MemLp.coeFn_toLp hf

/-- `SpaceW1p.gradient i` of `ofWeakSpaceGradient f g ...` agrees a.e. with `g i`. -/
theorem gradient_ofWeakSpaceGradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i, MemLp (g i) p (cylinderMeasure d T))
    (hw : ∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) (i : Fin d) :
    (gradient i (ofWeakSpaceGradient f g hf hg hw) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
      cylinderMeasure d T] g i := by
  dsimp [gradient, jetGrad, ofWeakSpaceGradient]
  exact MemLp.coeFn_toLp (hg i)

/-- Continuous forgetful inclusion `SobolevGraph d T p →L[ℝ] SpaceW1p d T p` retaining the value
and spatial weak derivatives. -/
def ofSobolevGraph {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] SpaceW1p d T p :=
  ((valueMap d T p).prod (ContinuousLinearMap.pi fun i => spaceDerivativeMap d T p i)).codRestrict
    (weakSpaceGradientGraph d T p) fun u => (mem_weakSpaceGradientGraph_iff _).mpr fun i =>
      CylinderTraceTheorem.SobolevGraph.hasWeakSpaceDeriv u i

/-- `ofSobolevGraph` preserves `value`. -/
theorem value_ofSobolevGraph {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : value (ofSobolevGraph u) = valueMap d T p u := rfl

/-- `ofSobolevGraph` preserves spatial `gradient i`. -/
theorem gradient_ofSobolevGraph {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) (i : Fin d) :
    gradient i (ofSobolevGraph u) = spaceDerivativeMap d T p i u := rfl

/-- `‖ofSobolevGraph u‖ ≤ ‖u‖` on `SobolevGraph d T p`. -/
theorem norm_ofSobolevGraph_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) : ‖ofSobolevGraph u‖ ≤ ‖u‖ := by
  rw [norm_eq]
  refine max_le (norm_le_pi_norm u.1 none) ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i =>
    norm_le_pi_norm u.1 (some (some i))

/-- `SpaceW1p d T p` is separable for every finite exponent `1 ≤ p < ∞`. -/
theorem separableSpace (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (SpaceW1p d T p) := by
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (CylinderLp d T p) := Lp.SecondCountableTopology
  infer_instance

/-- `SpaceW1p d T p` is reflexive for `1 < p < ∞`. -/
theorem reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SpaceW1p d T p)) := by
  have hLp : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CylinderLp d T p)) :=
    AnalysisBase.Lp.reflexive_lp (μ := cylinderMeasure d T) hp hp_top
  have hG : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin d → CylinderLp d T p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_pi (fun _ => hLp)
  have hJet : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (SpaceW1pJet d T p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_prod hLp hG
  exact AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    hJet (weakSpaceGradientGraph d T p) (weakSpaceGradientGraph_isClosed d T p)

end SpaceW1p

namespace SpaceW2p

/-- Continuous forgetful inclusion `CylinderW2p.SpaceW2p d T p →L[ℝ] SpaceW1p d T p`. -/
def toSpaceW1p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CylinderW2p.SpaceW2p d T p →L[ℝ] SpaceW1p d T p :=
  ((CylinderW2p.SpaceW2p.value).prod
      (ContinuousLinearMap.pi fun i => CylinderW2p.SpaceW2p.gradient i)).codRestrict
    (weakSpaceGradientGraph d T p) fun u => (mem_weakSpaceGradientGraph_iff _).mpr
      (CylinderW2p.SpaceW2p.hasWeakSpaceDeriv_gradient u)

/-- `SpaceW2p.toSpaceW1p` preserves `value`. -/
theorem value_toSpaceW1p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : CylinderW2p.SpaceW2p d T p) :
    SpaceW1p.value (toSpaceW1p u) = CylinderW2p.SpaceW2p.value u := rfl

/-- `SpaceW2p.toSpaceW1p` preserves `gradient i`. -/
theorem gradient_toSpaceW1p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : CylinderW2p.SpaceW2p d T p) (i : Fin d) :
    SpaceW1p.gradient i (toSpaceW1p u) = CylinderW2p.SpaceW2p.gradient i u := rfl

/-- `‖SpaceW2p.toSpaceW1p u‖ ≤ ‖u‖`. -/
theorem norm_toSpaceW1p_le {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : CylinderW2p.SpaceW2p d T p) : ‖toSpaceW1p u‖ ≤ ‖u‖ := by
  rw [SpaceW1p.norm_eq]
  refine max_le (CylinderW2p.SpaceW2p.norm_value_le u) ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr (CylinderW2p.SpaceW2p.norm_gradient_le u)

end SpaceW2p

/-! ### Result 6: Slicewise characterization of `SpaceW1p d T p` -/

/-- A function `f : ℝ × UnitAddTorus (Fin d) → ℝ` is represented a.e. by an element
`u : SpaceW1p d T p` iff `f` is `AEStronglyMeasurable` on `cylinderMeasure d T` and admits
`AEStronglyMeasurable` slicewise weak spatial derivatives `g i` whose slice norms lie in `L^p` in
time, for every `1 ≤ p ≤ ∞`. -/
theorem exists_spaceW1p_value_ae_eq_iff_slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    (∃ u : SpaceW1p d T p, (SpaceW1p.value u : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[
        cylinderMeasure d T] f) ↔
      AEStronglyMeasurable f (cylinderMeasure d T) ∧
        ∃ g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ,
          (∀ i, AEStronglyMeasurable (g i) (cylinderMeasure d T)) ∧
            (∀ᵐ t ∂volume.restrict (Ioo 0 T),
              MemLp (fun x => f (t, x)) p (torusMeasure d) ∧
                (∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d)) ∧
                ∀ i, HasWeakDeriv i (fun x => f (t, x)) (fun x => g i (t, x))) ∧
            eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤ ∧
            ∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    have hf_meas : AEStronglyMeasurable f (cylinderMeasure d T) :=
      (Lp.aestronglyMeasurable (SpaceW1p.value u)).congr hu
    refine ⟨hf_meas, fun i => (SpaceW1p.gradient i u : ℝ × UnitAddTorus (Fin d) → ℝ),
      fun i => Lp.aestronglyMeasurable _, ?_⟩
    refine (memLp_hasWeakSpaceDeriv_iff_slicewise hf_meas
      (fun i => Lp.aestronglyMeasurable _)).mp ?_
    refine ⟨(Lp.memLp (SpaceW1p.value u)).ae_eq hu,
      fun i => Lp.memLp (SpaceW1p.gradient i u), fun i => ?_⟩
    exact (hasWeakSpaceDeriv_congr hu (ae_eq_refl _)).mp (SpaceW1p.hasWeakSpaceDeriv u i)
  · rintro ⟨hf_meas, g, hg_meas, hslice⟩
    obtain ⟨hf_mem, hg_mem, hweak⟩ :=
      (memLp_hasWeakSpaceDeriv_iff_slicewise hf_meas hg_meas).mpr hslice
    exact ⟨SpaceW1p.ofWeakSpaceGradient f g hf_mem hg_mem hweak,
      SpaceW1p.value_ofWeakSpaceGradient f g hf_mem hg_mem hweak⟩

/-- Every `u : SpaceW1p d T p` (`1 ≤ p ≤ ∞`) has almost every spatial slice in `L^p(𝕋ᵈ)` with
weak derivatives given by the slices of `SpaceW1p.gradient i u`, and finite iterated time norms. -/
theorem SpaceW1p.slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SpaceW1p d T p) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x => SpaceW1p.value u (t, x)) p (torusMeasure d) ∧
          (∀ i, MemLp (fun x => SpaceW1p.gradient i u (t, x)) p (torusMeasure d)) ∧
          ∀ i, HasWeakDeriv i (fun x => SpaceW1p.value u (t, x))
            (fun x => SpaceW1p.gradient i u (t, x))) ∧
      eLpNorm (fun t => eLpNorm (fun x => SpaceW1p.value u (t, x)) p (torusMeasure d)) p
          (volume.restrict (Ioo 0 T)) < ⊤ ∧
      ∀ i, eLpNorm (fun t => eLpNorm (fun x => SpaceW1p.gradient i u (t, x)) p (torusMeasure d)) p
          (volume.restrict (Ioo 0 T)) < ⊤ :=
  (memLp_hasWeakSpaceDeriv_iff_slicewise (Lp.aestronglyMeasurable (SpaceW1p.value u))
    (fun i => Lp.aestronglyMeasurable (SpaceW1p.gradient i u))).mp
    ⟨Lp.memLp (SpaceW1p.value u), fun i => Lp.memLp (SpaceW1p.gradient i u),
      SpaceW1p.hasWeakSpaceDeriv u⟩

/-- Almost every time slice of `u : SpaceW1p d T p` defines an element of `Torus.W1p d p` whose
value and gradient agree a.e. on `𝕋ᵈ` with the corresponding slices of `u`. -/
theorem SpaceW1p.ae_exists_torusW1p_slice {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SpaceW1p d T p) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ w : Torus.W1p d p,
      (Torus.value w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          (fun x => SpaceW1p.value u (t, x)) ∧
        ∀ i, (Torus.gradient i w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          (fun x => SpaceW1p.gradient i u (t, x)) := by
  filter_upwards [(SpaceW1p.slicewise u).1] with t ⟨hft, hgt, hwt⟩
  let w : Torus.W1p d p := Torus.ofWeakGradient
    (fun x => SpaceW1p.value u (t, x)) (fun i x => SpaceW1p.gradient i u (t, x)) hft hgt hwt
  exact ⟨w, MemLp.coeFn_toLp hft, fun i => MemLp.coeFn_toLp (hgt i)⟩

/-! ### Result 7: Second-order slicewise characterization (`SpaceW2p d T p`) -/

/-- Slicewise characterization of `L^p` functions with `L^p` weak spatial Hessians on the cylinder
for all `1 ≤ p ≤ ∞`, all `d : ℕ`, and all `T : ℝ`. -/
theorem memLp_hasWeakSpaceHessian_iff_slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    {h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hg : ∀ i, AEStronglyMeasurable (g i) (cylinderMeasure d T))
    (hh : ∀ i j, AEStronglyMeasurable (h i j) (cylinderMeasure d T)) :
    (MemLp f p (cylinderMeasure d T) ∧ (∀ i, MemLp (g i) p (cylinderMeasure d T)) ∧
        (∀ i j, MemLp (h i j) p (cylinderMeasure d T)) ∧
        CylinderW2p.HasWeakSpaceHessian (T := T) f g h) ↔
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          MemLp (fun x => f (t, x)) p (torusMeasure d) ∧
            (∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d)) ∧
            (∀ i j, MemLp (fun x => h i j (t, x)) p (torusMeasure d)) ∧
            TorusW2p.HasWeakHessian (fun x => f (t, x)) (fun i x => g i (t, x))
              (fun i j x => h i j (t, x))) ∧
        eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ ∧
        (∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤) ∧
        ∀ i j, eLpNorm (fun t => eLpNorm (fun x => h i j (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  constructor
  · rintro ⟨hf_mem, hg_mem, hh_mem, hweak⟩
    obtain ⟨hf_sl, hf_n⟩ := (memLp_cylinder_iff_slicewise hf).mp hf_mem
    have hg_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d) :=
      ae_all_iff.mpr fun i => ((memLp_cylinder_iff_slicewise (hg i)).mp (hg_mem i)).1
    have hg_n : ∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
        (volume.restrict (Ioo 0 T)) < ⊤ := fun i =>
      ((memLp_cylinder_iff_slicewise (hg i)).mp (hg_mem i)).2
    have hh_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i j, MemLp (fun x => h i j (t, x)) p (torusMeasure d) := by
      simp_rw [ae_all_iff]
      exact fun i j => ((memLp_cylinder_iff_slicewise (hh i j)).mp (hh_mem i j)).1
    have hh_n : ∀ i j, eLpNorm (fun t => eLpNorm (fun x => h i j (t, x)) p (torusMeasure d)) p
        (volume.restrict (Ioo 0 T)) < ⊤ := fun i j =>
      ((memLp_cylinder_iff_slicewise (hh i j)).mp (hh_mem i j)).2
    have hw_sl := (hasWeakSpaceHessian_iff_ae_hasWeakHessian (hf_mem.integrable hp)
      (fun i => (hg_mem i).integrable hp) (fun i j => (hh_mem i j).integrable hp)).mp hweak
    refine ⟨?_, hf_n, hg_n, hh_n⟩
    filter_upwards [hf_sl, hg_sl, hh_sl, hw_sl] with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  · rintro ⟨hsl, hf_n, hg_n, hh_n⟩
    have hf_mem : MemLp f p (cylinderMeasure d T) :=
      (memLp_cylinder_iff_slicewise hf).mpr ⟨hsl.mono fun _ h => h.1, hf_n⟩
    have hg_mem : ∀ i, MemLp (g i) p (cylinderMeasure d T) := fun i =>
      (memLp_cylinder_iff_slicewise (hg i)).mpr ⟨hsl.mono fun _ h => h.2.1 i, hg_n i⟩
    have hh_mem : ∀ i j, MemLp (h i j) p (cylinderMeasure d T) := fun i j =>
      (memLp_cylinder_iff_slicewise (hh i j)).mpr ⟨hsl.mono fun _ h => h.2.2.1 i j, hh_n i j⟩
    have hweak : CylinderW2p.HasWeakSpaceHessian (T := T) f g h :=
      (hasWeakSpaceHessian_iff_ae_hasWeakHessian (hf_mem.integrable hp)
        (fun i => (hg_mem i).integrable hp) (fun i j => (hh_mem i j).integrable hp)).mpr
        (hsl.mono fun _ h => h.2.2.2)
    exact ⟨hf_mem, hg_mem, hh_mem, hweak⟩

/-- A function `f : ℝ × UnitAddTorus (Fin d) → ℝ` is represented a.e. by an element
`u : CylinderW2p.SpaceW2p d T p` iff `f` is `AEStronglyMeasurable` on `cylinderMeasure d T` and
admits `AEStronglyMeasurable` slicewise weak gradients `g i` and weak Hessians `h i j` whose slice
norms lie in `L^p` in time, for every `1 ≤ p ≤ ∞`. -/
theorem exists_spaceW2p_value_ae_eq_iff_slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    (∃ u : CylinderW2p.SpaceW2p d T p,
        (CylinderW2p.SpaceW2p.value u : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] f) ↔
      AEStronglyMeasurable f (cylinderMeasure d T) ∧
        ∃ (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
          (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ),
          (∀ i, AEStronglyMeasurable (g i) (cylinderMeasure d T)) ∧
            (∀ i j, AEStronglyMeasurable (h i j) (cylinderMeasure d T)) ∧
            (∀ᵐ t ∂volume.restrict (Ioo 0 T),
              MemLp (fun x => f (t, x)) p (torusMeasure d) ∧
                (∀ i, MemLp (fun x => g i (t, x)) p (torusMeasure d)) ∧
                (∀ i j, MemLp (fun x => h i j (t, x)) p (torusMeasure d)) ∧
                TorusW2p.HasWeakHessian (fun x => f (t, x)) (fun i x => g i (t, x))
                  (fun i j x => h i j (t, x))) ∧
            eLpNorm (fun t => eLpNorm (fun x => f (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤ ∧
            (∀ i, eLpNorm (fun t => eLpNorm (fun x => g i (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤) ∧
            ∀ i j, eLpNorm (fun t => eLpNorm (fun x => h i j (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    have hf_meas : AEStronglyMeasurable f (cylinderMeasure d T) :=
      (Lp.aestronglyMeasurable (CylinderW2p.SpaceW2p.value u)).congr hu
    refine ⟨hf_meas, fun i => (CylinderW2p.SpaceW2p.gradient i u : ℝ × UnitAddTorus (Fin d) → ℝ),
      fun i j => (CylinderW2p.SpaceW2p.hessian i j u : ℝ × UnitAddTorus (Fin d) → ℝ),
      fun i => Lp.aestronglyMeasurable _, fun i j => Lp.aestronglyMeasurable _, ?_⟩
    refine (memLp_hasWeakSpaceHessian_iff_slicewise hf_meas
      (fun i => Lp.aestronglyMeasurable _) (fun i j => Lp.aestronglyMeasurable _)).mp ?_
    refine ⟨(Lp.memLp (CylinderW2p.SpaceW2p.value u)).ae_eq hu,
      fun i => Lp.memLp (CylinderW2p.SpaceW2p.gradient i u),
      fun i j => Lp.memLp (CylinderW2p.SpaceW2p.hessian i j u), ?_⟩
    exact (CylinderW2p.hasWeakSpaceHessian_congr hu (fun _ => ae_eq_refl _)
      (fun _ _ => ae_eq_refl _)).mp (CylinderW2p.SpaceW2p.hasWeakSpaceHessian u)
  · rintro ⟨hf_meas, g, h, hg_meas, hh_meas, hslice⟩
    obtain ⟨hf_mem, hg_mem, hh_mem, hweak⟩ :=
      (memLp_hasWeakSpaceHessian_iff_slicewise hf_meas hg_meas hh_meas).mpr hslice
    exact ⟨CylinderW2p.SpaceW2p.ofWeakSpaceHessian f g h hf_mem hg_mem hh_mem hweak,
      CylinderW2p.SpaceW2p.value_ofWeakSpaceHessian f g h hf_mem hg_mem hh_mem hweak⟩

namespace SpaceW2p

/-- Every `u : CylinderW2p.SpaceW2p d T p` (`1 ≤ p ≤ ∞`) has almost every spatial slice in
`L^p(𝕋ᵈ)` with weak Hessian given by the slices of `gradient i u` and `hessian i j u`, and finite
iterated time norms. -/
theorem slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : CylinderW2p.SpaceW2p d T p) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x => CylinderW2p.SpaceW2p.value u (t, x)) p (torusMeasure d) ∧
          (∀ i, MemLp (fun x => CylinderW2p.SpaceW2p.gradient i u (t, x)) p (torusMeasure d)) ∧
          (∀ i j, MemLp (fun x => CylinderW2p.SpaceW2p.hessian i j u (t, x)) p
            (torusMeasure d)) ∧
          TorusW2p.HasWeakHessian (fun x => CylinderW2p.SpaceW2p.value u (t, x))
            (fun i x => CylinderW2p.SpaceW2p.gradient i u (t, x))
            (fun i j x => CylinderW2p.SpaceW2p.hessian i j u (t, x))) ∧
      eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.SpaceW2p.value u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤ ∧
      (∀ i, eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.SpaceW2p.gradient i u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤) ∧
      ∀ i j, eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.SpaceW2p.hessian i j u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤ :=
  (memLp_hasWeakSpaceHessian_iff_slicewise
    (Lp.aestronglyMeasurable (CylinderW2p.SpaceW2p.value u))
    (fun i => Lp.aestronglyMeasurable (CylinderW2p.SpaceW2p.gradient i u))
    (fun i j => Lp.aestronglyMeasurable (CylinderW2p.SpaceW2p.hessian i j u))).mp
    ⟨Lp.memLp (CylinderW2p.SpaceW2p.value u),
      fun i => Lp.memLp (CylinderW2p.SpaceW2p.gradient i u),
      fun i j => Lp.memLp (CylinderW2p.SpaceW2p.hessian i j u),
      CylinderW2p.SpaceW2p.hasWeakSpaceHessian u⟩

/-- Almost every time slice of `u : CylinderW2p.SpaceW2p d T p` defines an element of
`TorusW2p.W2p d p` whose value, gradient, and Hessian agree a.e. on `𝕋ᵈ` with the corresponding
slices of `u`. -/
theorem ae_exists_torusW2p_slice {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : CylinderW2p.SpaceW2p d T p) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ w : TorusW2p.W2p d p,
      (TorusW2p.value w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          (fun x => CylinderW2p.SpaceW2p.value u (t, x)) ∧
        (∀ i, (TorusW2p.gradient i w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          (fun x => CylinderW2p.SpaceW2p.gradient i u (t, x))) ∧
        ∀ i j, (TorusW2p.hessian i j w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          (fun x => CylinderW2p.SpaceW2p.hessian i j u (t, x)) := by
  filter_upwards [(slicewise u).1] with t ⟨hft, hgt, hht, hwt⟩
  let w : TorusW2p.W2p d p := TorusW2p.ofWeakHessian
    (fun x => CylinderW2p.SpaceW2p.value u (t, x))
    (fun i x => CylinderW2p.SpaceW2p.gradient i u (t, x))
    (fun i j x => CylinderW2p.SpaceW2p.hessian i j u (t, x)) hft hgt hht hwt
  exact ⟨w, TorusW2p.value_ofWeakHessian _ _ _ hft hgt hht hwt,
    fun i => TorusW2p.gradient_ofWeakHessian _ _ _ hft hgt hht hwt i,
    fun i j => TorusW2p.hessian_ofWeakHessian _ _ _ hft hgt hht hwt i j⟩

end SpaceW2p

/-! ### Result 8: Slicewise characterization of the parabolic space image -/

namespace ParabolicW2p

/-- Every `u : CylinderW2p.ParabolicW2p d T p` (`1 ≤ p ≤ ∞`) has almost every spatial slice in
`L^p(𝕋ᵈ)` with weak Hessian given by the slices of `gradient i u` and `hessian i j u`, and finite
iterated time norms. -/
theorem slicewise {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : CylinderW2p.ParabolicW2p d T p) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x => CylinderW2p.ParabolicW2p.value u (t, x)) p (torusMeasure d) ∧
          (∀ i, MemLp (fun x => CylinderW2p.ParabolicW2p.gradient i u (t, x)) p
            (torusMeasure d)) ∧
          (∀ i j, MemLp (fun x => CylinderW2p.ParabolicW2p.hessian i j u (t, x)) p
            (torusMeasure d)) ∧
          TorusW2p.HasWeakHessian (fun x => CylinderW2p.ParabolicW2p.value u (t, x))
            (fun i x => CylinderW2p.ParabolicW2p.gradient i u (t, x))
            (fun i j x => CylinderW2p.ParabolicW2p.hessian i j u (t, x))) ∧
      eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.ParabolicW2p.value u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤ ∧
      (∀ i, eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.ParabolicW2p.gradient i u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤) ∧
      ∀ i j, eLpNorm (fun t => eLpNorm (fun x => CylinderW2p.ParabolicW2p.hessian i j u (t, x)) p
          (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤ := by
  have h := SpaceW2p.slicewise (CylinderW2p.ParabolicW2p.toSpaceW2p u)
  have hval : CylinderW2p.SpaceW2p.value (CylinderW2p.ParabolicW2p.toSpaceW2p u) =
      CylinderW2p.ParabolicW2p.value u :=
    (CylinderW2p.ParabolicW2p.value_eq_spaceW2p_value u).symm
  rw [hval] at h
  exact h

end ParabolicW2p

/-- An element `v : SobolevGraph d T p` (`1 ≤ p ≤ ∞`) lies in the image of
`CylinderW2p.ParabolicW2p.toSobolevGraph` iff there exists an `AEStronglyMeasurable` spatial Hessian
family `h` whose slices belong to `L^p(𝕋ᵈ)` with `TorusW2p.HasWeakHessian` for a.e. `t ∈ (0, T)`
and finite iterated time `L^p` norms. -/
theorem exists_parabolicW2p_toSobolevGraph_eq_iff_slicewise
    {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : SobolevGraph d T p) :
    (∃ u : CylinderW2p.ParabolicW2p d T p, CylinderW2p.ParabolicW2p.toSobolevGraph u = v) ↔
      ∃ h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ,
        (∀ i j, AEStronglyMeasurable (h i j) (cylinderMeasure d T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            (∀ i j, MemLp (fun x => h i j (t, x)) p (torusMeasure d)) ∧
              TorusW2p.HasWeakHessian
                (fun x => valueMap d T p v (t, x))
                (fun i x => spaceDerivativeMap d T p i v (t, x))
                (fun i j x => h i j (t, x))) ∧
          ∀ i j,
            eLpNorm (fun t => eLpNorm (fun x => h i j (t, x)) p (torusMeasure d)) p
                (volume.restrict (Ioo 0 T)) < ⊤ := by
  constructor
  · rintro ⟨u, hv⟩
    have hsl := ParabolicW2p.slicewise u
    have hval : CylinderW2p.ParabolicW2p.value u = valueMap d T p v := by
      rw [← hv]
      rfl
    have hgrad (i : Fin d) :
        CylinderW2p.ParabolicW2p.gradient i u = spaceDerivativeMap d T p i v := by
      rw [CylinderW2p.ParabolicW2p.gradient_eq_spaceDerivativeMap u i, hv]
    rw [hval] at hsl
    simp_rw [hgrad] at hsl
    exact ⟨fun i j => (CylinderW2p.ParabolicW2p.hessian i j u : ℝ × UnitAddTorus (Fin d) → ℝ),
      fun i j => Lp.aestronglyMeasurable _,
      hsl.1.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩, hsl.2.2.2⟩
  · rintro ⟨h, hh_meas, hh_sl, hh_n⟩
    obtain ⟨hf_sl, hf_n⟩ := (memLp_cylinder_iff_slicewise
      (Lp.aestronglyMeasurable (valueMap d T p v))).mp (Lp.memLp (valueMap d T p v))
    have hg_sl : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ i, MemLp (fun x => spaceDerivativeMap d T p i v (t, x)) p (torusMeasure d) :=
      ae_all_iff.mpr fun i => ((memLp_cylinder_iff_slicewise
        (Lp.aestronglyMeasurable (spaceDerivativeMap d T p i v))).mp
        (Lp.memLp (spaceDerivativeMap d T p i v))).1
    have hg_n : ∀ i, eLpNorm (fun t => eLpNorm (fun x => spaceDerivativeMap d T p i v (t, x)) p
        (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤ := fun i =>
      ((memLp_cylinder_iff_slicewise
        (Lp.aestronglyMeasurable (spaceDerivativeMap d T p i v))).mp
        (Lp.memLp (spaceDerivativeMap d T p i v))).2
    have hcomb : (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          MemLp (fun x => valueMap d T p v (t, x)) p (torusMeasure d) ∧
            (∀ i, MemLp (fun x => spaceDerivativeMap d T p i v (t, x)) p (torusMeasure d)) ∧
            (∀ i j, MemLp (fun x => h i j (t, x)) p (torusMeasure d)) ∧
            TorusW2p.HasWeakHessian (fun x => valueMap d T p v (t, x))
              (fun i x => spaceDerivativeMap d T p i v (t, x)) (fun i j x => h i j (t, x))) ∧
        eLpNorm (fun t => eLpNorm (fun x => valueMap d T p v (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ ∧
        (∀ i, eLpNorm (fun t => eLpNorm (fun x => spaceDerivativeMap d T p i v (t, x)) p
            (torusMeasure d)) p (volume.restrict (Ioo 0 T)) < ⊤) ∧
        ∀ i j, eLpNorm (fun t => eLpNorm (fun x => h i j (t, x)) p (torusMeasure d)) p
            (volume.restrict (Ioo 0 T)) < ⊤ := by
      refine ⟨?_, hf_n, hg_n, hh_n⟩
      filter_upwards [hf_sl, hg_sl, hh_sl] with t h1 h2 ⟨h3, h4⟩ using ⟨h1, h2, h3, h4⟩
    obtain ⟨_, _, hh_mem, hwh⟩ :=
      (memLp_hasWeakSpaceHessian_iff_slicewise (Lp.aestronglyMeasurable (valueMap d T p v))
        (fun i => Lp.aestronglyMeasurable (spaceDerivativeMap d T p i v)) hh_meas).mpr hcomb
    let u₂ : CylinderW2p.SpaceW2p d T p :=
      CylinderW2p.SpaceW2p.ofWeakSpaceHessian (valueMap d T p v)
        (fun i => spaceDerivativeMap d T p i v) h
        (Lp.memLp (valueMap d T p v)) (fun i => Lp.memLp (spaceDerivativeMap d T p i v))
        hh_mem hwh
    have hu_mem : (v, u₂) ∈ CylinderW2p.parabolicGraph d T p := by
      rw [CylinderW2p.mem_parabolicGraph_iff]
      exact Lp.ext (CylinderW2p.SpaceW2p.value_ofWeakSpaceHessian (valueMap d T p v)
        (fun i => spaceDerivativeMap d T p i v) h
        (Lp.memLp (valueMap d T p v)) (fun i => Lp.memLp (spaceDerivativeMap d T p i v))
        hh_mem hwh).symm
    exact ⟨⟨(v, u₂), hu_mem⟩, rfl⟩

end

end AnalysisBase.Sobolev.CylinderSlicewise
