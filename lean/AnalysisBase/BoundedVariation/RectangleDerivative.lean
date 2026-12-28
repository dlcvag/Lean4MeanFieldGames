/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.DerivativeInterface
import AnalysisBase.BoundedVariation.SignedIntegral
import AnalysisBase.BoundedVariation.VariationDensity
import AnalysisBase.BoundedVariation.RectanglePlaneMeasures

/-! # Derivative measures of a BV function on a planar rectangle and their weak convergence

For functions of bounded variation on an open rectangle `Ω = Ioo a b ×ˢ Ioo c d` in `ℝ × ℝ`,
pulled back to `EuclideanSpace ℝ (Fin 2)` via `x ↦ (x 0, x 1)`, this module constructs the two
coordinate derivative measures as finite signed measures on `ℝ × ℝ` extended by zero outside `Ω`,
proves their uniqueness and total-variation bounds, establishes weak* convergence against
continuous compactly supported test functions inside `Ω` under `L¹(Ω)` convergence with uniformly
bounded variations, passes measure nonnegativity `μ_x^k + g dz ≥ 0` to the limit, and identifies
the derivative measures of `W^{1,1}` functions with `(volume.restrict Ω).withDensityᵥ f_t` and
`(volume.restrict Ω).withDensityᵥ f_x`.

The source is Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games* (`main.tex`):
Definition 3.4 (`BV_functions`, lines 901–909), Theorem 3.7 (`compactness`, lines 928–941),
Appendix A (`app:bv-limit`, lines 1502–1536), and Corollary 3.20 (`cor:compactness`,
lines 1305–1312).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

open RectangleDerivative

/-! ### Result (1): Existence and uniqueness of rectangle BV derivative measures -/

/-- **Existence and variation bound of BV derivative measures on a rectangle** (Definition 3.4,
`BV_functions`, `main.tex` lines 901–909 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field
Planning Games*): for `f` in `MemBV` on an open rectangle `Ω = Ioo a b ×ˢ Ioo c d` (via the
coordinate equivalence `x ↦ (x 0, x 1)` with `EuclideanSpace ℝ (Fin 2)`), there exist finite signed
measures `μ_t, μ_x` on `ℝ × ℝ` vanishing on measurable sets disjoint from `Ω`, bounded in total
variation by `variation`, and satisfying integration by parts against `C¹` functions with compact
support in `Ω` via their Jordan parts. Where the paper tests against `C_c^∞(Ω)` and writes Radon
measures on `Ω`, testing against `C_c^1(Ω)` and extending finite signed measures by zero outside
`Ω` are equivalent by smooth mollification and restriction to `Ω`. -/
theorem exists_rectangle_bv_derivatives {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1))) :
    ∃ μ_t μ_x : SignedMeasure (ℝ × ℝ),
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0) ∧
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0) ∧
      μ_t.totalVariation univ ≤
        variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
          (fun x => f (x 0, x 1)) ∧
      μ_x.totalVariation univ ≤
        variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
          (fun x => f (x 0, x 1)) ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) (Ioo a b ×ˢ Ioo c d) volume ∧
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_t.toJordanDecomposition.posPart ∧
        Integrable ζ μ_t.toJordanDecomposition.negPart ∧
        Integrable ζ μ_x.toJordanDecomposition.posPart ∧
        Integrable ζ μ_x.toJordanDecomposition.negPart ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩE : IsOpen (planeCLE ⁻¹' Ω) := hΩ.preimage planeCLE.continuous
  obtain ⟨D, hD⟩ := (memBV_iff_gradient hΩE (fun x => f (planeCLE x))).mp hf
  have hD_mass : D.variation univ = variation (planeCLE ⁻¹' Ω) (fun x => f (planeCLE x)) :=
    (gradient_unique_mass hΩE hD hD).2
  let μ_t := coordMeasure D 0
  let μ_x := coordMeasure D 1
  refine ⟨μ_t, μ_x,
    fun A hA hd => coordMeasure_disjoint hΩ hD 0 hA hd,
    fun A hA hd => coordMeasure_disjoint hΩ hD 1 hA hd,
    ?_, ?_, fun ζ hζr hζc hζs => ?_⟩
  · rw [μ_t.totalVariation_eq_variation]
    exact (coordMeasure_variation_le D 0).trans_eq hD_mass
  · rw [μ_x.totalVariation_eq_variation]
    exact (coordMeasure_variation_le D 1).trans_eq hD_mass
  · let φ := toScalarTest hζr hζc hζs
    have h_int_0_E : Integrable (fun x => f (planeCLE x) * coordDeriv φ.val 0 x)
        (volume.restrict (planeCLE ⁻¹' Ω)) := ((hD.2.2.2 φ).2 0).1
    have h_int_1_E : Integrable (fun x => f (planeCLE x) * coordDeriv φ.val 1 x)
        (volume.restrict (planeCLE ⁻¹' Ω)) := ((hD.2.2.2 φ).2 1).1
    have h_eq_0 : (fun x => f (planeCLE x) * coordDeriv φ.val 0 x) =
        fun x => f (planeCLE x) * fderiv ℝ ζ (planeCLE x) (1, 0) := by
      ext x
      exact congrArg (f (planeCLE x) * ·) (coordDeriv_comp_planeCLE hζr 0 x)
    have h_eq_1 : (fun x => f (planeCLE x) * coordDeriv φ.val 1 x) =
        fun x => f (planeCLE x) * fderiv ℝ ζ (planeCLE x) (0, 1) := by
      ext x
      exact congrArg (f (planeCLE x) * ·) (coordDeriv_comp_planeCLE hζr 1 x)
    have h_int_t : IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) Ω volume :=
      (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mp (h_eq_0 ▸ h_int_0_E)
    have h_int_x : IntegrableOn (fun z => f z * fderiv ℝ ζ z (0, 1)) Ω volume :=
      (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mp (h_eq_1 ▸ h_int_1_E)
    have hζ_t : μ_t.Integrable ζ :=
      integrable_signed_of_continuous_compact μ_t hζr.continuous hζc
    have hζ_x : μ_x.Integrable ζ :=
      integrable_signed_of_continuous_compact μ_x hζr.continuous hζc
    obtain ⟨hζ_tp, hζ_tn⟩ := (integrable_jordan_iff μ_t ζ).mp hζ_t
    obtain ⟨hζ_xp, hζ_xn⟩ := (integrable_jordan_iff μ_x ζ).mp hζ_x
    refine ⟨h_int_t, h_int_x, hζ_tp, hζ_tn, hζ_xp, hζ_xn, ?_, ?_⟩
    · rw [← setIntegral_comp_planeCLE hΩ.measurableSet (fun z => f z * fderiv ℝ ζ z (1, 0))]
      change (∫ x in planeCLE ⁻¹' Ω, f (planeCLE x) * fderiv ℝ ζ (planeCLE x) (1, 0)) =
        -jordanIntegral μ_t ζ
      rw [← h_eq_0, ((hD.2.2.2 φ).2 0).2, ← coordMeasure_integral_test hD 0 hζr hζc hζs,
        integral_eq_jordanIntegral μ_t hζ_t]
    · rw [← setIntegral_comp_planeCLE hΩ.measurableSet (fun z => f z * fderiv ℝ ζ z (0, 1))]
      change (∫ x in planeCLE ⁻¹' Ω, f (planeCLE x) * fderiv ℝ ζ (planeCLE x) (0, 1)) =
        -jordanIntegral μ_x ζ
      rw [← h_eq_1, ((hD.2.2.2 φ).2 1).2, ← coordMeasure_integral_test hD 1 hζr hζc hζs,
        integral_eq_jordanIntegral μ_x hζ_x]

/-- **Uniqueness of BV derivative measures on a rectangle** (Definition 3.4, `BV_functions`,
`main.tex` lines 901–909 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games*): two pairs of finite signed measures on `ℝ × ℝ` that vanish on measurable sets disjoint
from `Ω = Ioo a b ×ˢ Ioo c d` and satisfy the `C_c^1(Ω)` integration-by-parts identities for `f`
must coincide. -/
theorem rectangle_bv_derivatives_unique {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    {μ_t μ_x μ_t' μ_x' : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_t'_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t' A = 0)
    (hμ_x'_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x' A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart))
    (hμ'_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t'.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t'.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x'.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x'.toJordanDecomposition.negPart)) :
    μ_t = μ_t' ∧ μ_x = μ_x' := by
  have hΩ : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  exact ⟨signedMeasure_eq_of_ibp_coord hΩ hμ_t_disj hμ_t'_disj
      (fun ζ hζr hζc hζs => (hμ_ibp ζ hζr hζc hζs).1)
      (fun ζ hζr hζc hζs => (hμ'_ibp ζ hζr hζc hζs).1),
    signedMeasure_eq_of_ibp_coord hΩ hμ_x_disj hμ_x'_disj
      (fun ζ hζr hζc hζs => (hμ_ibp ζ hζr hζc hζs).2)
      (fun ζ hζr hζc hζs => (hμ'_ibp ζ hζr hζc hζs).2)⟩

/-! ### Result (2): Weak* convergence of rectangle BV derivative measures against `C_c(Ω)` -/

private theorem memBV_limit_of_l1_tendsto {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim : ℝ × ℝ → ℝ}
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0)) :
    IntegrableOn f_lim (Ioo a b ×ˢ Ioo c d) volume ∧
      MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
        (fun x => f_lim (x 0, x 1)) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩE : IsOpen (planeCLE ⁻¹' Ω) := hΩ.preimage planeCLE.continuous
  have hev := hL1.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hdiff_int : IntegrableOn (f k₀ - f_lim) Ω volume :=
    memLp_one_iff_integrable.mp (hk₀.trans ENNReal.one_lt_top)
  have hfk0_int : IntegrableOn (f k₀) Ω volume :=
    (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mp (hf k₀).1
  have hflim_int : IntegrableOn f_lim Ω volume := by
    have heq : f_lim = f k₀ - (f k₀ - f_lim) := by ext z; simp
    rw [heq]
    exact hfk0_int.sub hdiff_int
  have hflim_E : IntegrableOn (fun x : E 2 => f_lim (planeCLE x)) (planeCLE ⁻¹' Ω) volume :=
    (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mpr hflim_int
  have hL1_E : Tendsto (fun k => eLpNorm
      ((fun x : E 2 => f k (planeCLE x)) - (fun x : E 2 => f_lim (planeCLE x))) 1
      (volume.restrict (planeCLE ⁻¹' Ω))) atTop (𝓝 0) := by
    have heq : ∀ k, eLpNorm
        ((fun x : E 2 => f k (planeCLE x)) - (fun x : E 2 => f_lim (planeCLE x))) 1
        (volume.restrict (planeCLE ⁻¹' Ω)) =
        eLpNorm (f k - f_lim) 1 (volume.restrict Ω) := fun k =>
      eLpNorm_comp_planeCLE hΩ.measurableSet (f k - f_lim)
    simp_rw [heq]
    exact hL1
  have hloc : ∀ K : Set (E 2), IsCompact K → K ⊆ planeCLE ⁻¹' Ω →
      Tendsto (fun k => eLpNorm
        ((fun x : E 2 => f k (planeCLE x)) - (fun x : E 2 => f_lim (planeCLE x))) 1
        (volume.restrict K)) atTop (𝓝 0) := by
    intro K _ hKΩ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_E
      (fun _ => bot_le) (fun k => eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl))
  have hlsc := variation_lowerSemicontinuous hΩE hf hflim_E.locallyIntegrableOn hloc
  have hliminf_le : Filter.liminf (fun k => variation (planeCLE ⁻¹' Ω)
      (fun x => f k (planeCLE x))) atTop ≤
      ⨆ k, variation (planeCLE ⁻¹' Ω) (fun x => f k (planeCLE x)) := by
    apply liminf_le_of_frequently_le'
    exact Frequently.of_forall fun k => le_iSup
      (fun m => variation (planeCLE ⁻¹' Ω) (fun x => f m (planeCLE x))) k
  exact ⟨hflim_int, hflim_E, (hlsc.trans hliminf_le).trans_lt hvar⟩

private theorem exists_c1_compactSupport_subset_dist_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ∀ z, ‖ζ z - ψ z‖ ≤ η := by
  have huc : UniformContinuous ζ := hζc.uniformContinuous_of_continuous hζ
  obtain ⟨r₀, hr₀, hdist⟩ := Metric.uniformContinuous_iff.mp huc η hη
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hζc.exists_thickening_subset_open hΩ hζs
  let r : ℝ := min r₀ (δ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hδ_pos)
  let B : ContDiffBump (0 : ℝ × ℝ) :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let ψ : ℝ × ℝ → ℝ := B.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ
  have hψ_reg : ContDiff ℝ 1 ψ :=
    HasCompactSupport.contDiff_convolution_left _
      B.hasCompactSupport_normed B.contDiff_normed hζ.locallyIntegrable
  have hψ_comp : HasCompactSupport ψ :=
    B.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hζc
  have hsupp_sub : Function.support ψ ⊆ Metric.thickening r (tsupport ζ) := by
    intro z hz
    by_contra hz_not
    have hball_zero : ∀ w ∈ Metric.ball z B.rOut, ζ w = 0 := by
      intro w hw
      apply image_eq_zero_of_notMem_tsupport
      intro hwK
      apply hz_not
      rw [Metric.mem_thickening_iff]
      exact ⟨w, hwK, by rw [dist_comm]; simpa [B] using hw⟩
    have hz_zero : ζ z = 0 := hball_zero z (Metric.mem_ball_self B.rOut_pos)
    have hconv_eq : ψ z = ζ z :=
      B.normed_convolution_eq_right fun w hw => (hball_zero w hw).trans hz_zero.symm
    exact hz (hconv_eq.trans hz_zero)
  have htsupp_sub : tsupport ψ ⊆ Ω := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.thickening r (tsupport ζ)) :=
      closure_mono hsupp_sub hz
    rw [Metric.mem_closure_iff] at hz_cl
    obtain ⟨y, hy_th, hzy⟩ := hz_cl (δ / 2) (half_pos hδ_pos)
    rw [Metric.mem_thickening_iff] at hy_th
    obtain ⟨w, hwK, hyw⟩ := hy_th
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨w, hwK, ?_⟩
    have hr_le : r ≤ δ / 2 := min_le_right _ _
    calc
      dist z w ≤ dist z y + dist y w := dist_triangle z y w
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hzy (hyw.le.trans hr_le)
      _ = δ := add_halves δ
  refine ⟨ψ, hψ_reg, hψ_comp, htsupp_sub, fun z => ?_⟩
  rw [norm_sub_rev, ← dist_eq_norm]
  exact B.dist_normed_convolution_le hζ.aestronglyMeasurable fun y hy =>
    (hdist (hy.trans_le (min_le_left _ _))).le

private theorem tendsto_pairing_c1_rect {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim : ℝ × ℝ → ℝ}
    (hf : ∀ k, IntegrableOn (f k) Ω volume) (hflim : IntegrableOn f_lim Ω volume)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1 (volume.restrict Ω)) atTop (𝓝 0))
    {ψ : ℝ × ℝ → ℝ} (hψr : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : ℝ × ℝ) :
    Tendsto (fun k => ∫ z in Ω, f k z * fderiv ℝ ψ z v) atTop
      (𝓝 (∫ z in Ω, f_lim z * fderiv ℝ ψ z v)) := by
  let g : ℝ × ℝ → ℝ := fun z => fderiv ℝ ψ z v
  have hg_cont : Continuous g := (hψr.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_comp : HasCompactSupport g := hψc.fderiv_apply ℝ v
  obtain ⟨C, hC⟩ := (hg_comp.isCompact_range hg_cont).isBounded.exists_norm_le
  have h_int_k (k : ℕ) : Integrable (fun z => f k z * g z) (volume.restrict Ω) := by
    simpa [mul_comm] using (hf k).bdd_mul hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun z => hC _ (mem_range_self z))
  have h_int_lim : Integrable (fun z => f_lim z * g z) (volume.restrict Ω) := by
    simpa [mul_comm] using hflim.bdd_mul hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun z => hC _ (mem_range_self z))
  apply tendsto_integral_of_L1 _ h_int_lim.aestronglyMeasurable (Eventually.of_forall h_int_k)
  have hbound (k : ℕ) :
      (∫⁻ z in Ω, ‖f k z * g z - f_lim z * g z‖ₑ) ≤
        ‖C‖ₑ * eLpNorm (f k - f_lim) 1 (volume.restrict Ω) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hf k).aestronglyMeasurable.sub
      hflim.aestronglyMeasurable), ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hΩ] with z _
    rw [← sub_mul, enorm_mul, mul_comm]
    exact mul_le_mul' (enorm_le_iff_norm_le.mpr
      ((hC _ (mem_range_self z)).trans (le_abs_self C))) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul hL1
      (Or.inr (by simp) : (0 : ℝ≥0∞) ≠ 0 ∨ ‖C‖ₑ ≠ ⊤)))
    (fun _ => bot_le) hbound

private theorem tendsto_coord_signedMeasure {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim : ℝ × ℝ → ℝ}
    {μ : ℕ → SignedMeasure (ℝ × ℝ)} {ν : SignedMeasure (ℝ × ℝ)} (i : Fin 2)
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0))
    (hμ_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ k A = 0)
    (hμ_ibp : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (basisDir i)) =
        -jordanIntegral (μ k) ζ)
    (_hν_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν A = 0)
    (hν_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (basisDir i)) =
        -jordanIntegral ν ζ)
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d) :
    Tendsto (fun k => ∫ᵛ z, ζ z ∂•(μ k)) atTop (𝓝 (∫ᵛ z, ζ z ∂•ν)) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨hflim_int, _⟩ := memBV_limit_of_l1_tendsto hf hvar hL1
  have hfk_int (k : ℕ) : IntegrableOn (f k) Ω volume :=
    (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mp (hf k).1
  let := isFiniteMeasure_variation_signed ν
  let (k : ℕ) := isFiniteMeasure_variation_signed (μ k)
  set S_top := ⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω) (fun x => f k (x 0, x 1))
  have hμ_var_le (k : ℕ) : (μ k).variation univ ≤ S_top := by
    obtain ⟨μ_t₀, μ_x₀, ht_disj, hx_disj, ht_tv, hx_tv, hibp₀⟩ :=
      exists_rectangle_bv_derivatives (hf k)
    have h_le_k : variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω) (fun x => f k (x 0, x 1)) ≤ S_top :=
      le_iSup (fun m => variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω) (fun x => f m (x 0, x 1))) k
    fin_cases i
    · have heq : μ k = μ_t₀ := signedMeasure_eq_of_ibp_coord hΩ (hμ_disj k) ht_disj (hμ_ibp k)
        (fun ψ hψr hψc hψs => (hibp₀ ψ hψr hψc hψs).2.2.2.2.2.2.1)
      rw [heq, ← μ_t₀.totalVariation_eq_variation]
      exact ht_tv.trans h_le_k
    · have heq : μ k = μ_x₀ := signedMeasure_eq_of_ibp_coord hΩ (hμ_disj k) hx_disj (hμ_ibp k)
        (fun ψ hψr hψc hψs => (hibp₀ ψ hψr hψc hψs).2.2.2.2.2.2.2)
      rw [heq, ← μ_x₀.totalVariation_eq_variation]
      exact hx_tv.trans h_le_k
  let M : ℝ := max S_top.toReal (ν.variation.real univ) + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ max S_top.toReal (ν.variation.real univ) :=
      le_max_of_le_left ENNReal.toReal_nonneg
    dsimp [M]; linarith
  have hμ_real_le (k : ℕ) : (μ k).variation.real univ ≤ M := by
    have h1 : (μ k).variation.real univ ≤ S_top.toReal :=
      ENNReal.toReal_mono hvar.ne (hμ_var_le k)
    have h2 : S_top.toReal ≤ max S_top.toReal (ν.variation.real univ) := le_max_left _ _
    dsimp [M]; linarith
  have hν_real_le : ν.variation.real univ ≤ M := by
    have h2 : ν.variation.real univ ≤ max S_top.toReal (ν.variation.real univ) := le_max_right _ _
    dsimp [M]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨ψ, hψr, hψc, hψs, hψ_dist⟩ :=
    exists_c1_compactSupport_subset_dist_le hΩ hζ hζc hζs hη
  have hψ_tendsto : Tendsto (fun k => ∫ᵛ z, ψ z ∂•(μ k)) atTop (𝓝 (∫ᵛ z, ψ z ∂•ν)) := by
    have heq_k (k : ℕ) : (∫ᵛ z, ψ z ∂•(μ k)) = -(∫ z in Ω, f k z * fderiv ℝ ψ z (basisDir i)) := by
      rw [integral_eq_jordanIntegral (μ k)
        (integrable_signed_of_continuous_compact (μ k) hψr.continuous hψc)]
      linarith [hμ_ibp k ψ hψr hψc hψs]
    have heq_lim : (∫ᵛ z, ψ z ∂•ν) = -(∫ z in Ω, f_lim z * fderiv ℝ ψ z (basisDir i)) := by
      rw [integral_eq_jordanIntegral ν
        (integrable_signed_of_continuous_compact ν hψr.continuous hψc)]
      linarith [hν_ibp ψ hψr hψc hψs]
    simp_rw [heq_k, heq_lim]
    exact (tendsto_pairing_c1_rect hΩ.measurableSet hfk_int hflim_int hL1 hψr hψc (basisDir i)).neg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  have hk_ψ : ‖(∫ᵛ z, ψ z ∂•(μ k)) - (∫ᵛ z, ψ z ∂•ν)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN k hk
  have hdiff_bound (σ : SignedMeasure (ℝ × ℝ)) :
      ‖(∫ᵛ z, ζ z ∂•σ) - (∫ᵛ z, ψ z ∂•σ)‖ ≤ η * σ.variation.real univ := by
    let := isFiniteMeasure_variation_signed σ
    rw [← VectorMeasure.integral_sub
      (integrable_signed_of_continuous_compact σ hζ hζc)
      (integrable_signed_of_continuous_compact σ hψr.continuous hψc)]
    calc
      ‖∫ᵛ z, (ζ - ψ) z ∂•σ‖ ≤
          η * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * σ.variation.real univ :=
        VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall hψ_dist)
      _ ≤ η * 1 * σ.variation.real univ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ContinuousLinearMap.opNorm_lsmul_le hη.le)
          measureReal_nonneg
      _ = η * σ.variation.real univ := by ring
  have hb_k : ‖(∫ᵛ z, ζ z ∂•(μ k)) - (∫ᵛ z, ψ z ∂•(μ k))‖ ≤ η * M :=
    (hdiff_bound (μ k)).trans (mul_le_mul_of_nonneg_left (hμ_real_le k) hη.le)
  have hb_ν : ‖(∫ᵛ z, ζ z ∂•ν) - (∫ᵛ z, ψ z ∂•ν)‖ ≤ η * M :=
    (hdiff_bound ν).trans (mul_le_mul_of_nonneg_left hν_real_le hη.le)
  have hηM : η * M = ε / 4 := by dsimp [η]; field_simp [hM_pos.ne']
  have htri (a₁ a₂ b₁ b₂ : ℝ) : ‖a₁ - b₁‖ ≤ ‖a₁ - a₂‖ + ‖a₂ - b₂‖ + ‖b₁ - b₂‖ := by
    have h : a₁ - b₁ = (a₁ - a₂) + (a₂ - b₂) - (b₁ - b₂) := by ring
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [dist_eq_norm]
  have hle := htri (∫ᵛ z, ζ z ∂•(μ k)) (∫ᵛ z, ψ z ∂•(μ k)) (∫ᵛ z, ζ z ∂•ν) (∫ᵛ z, ψ z ∂•ν)
  linarith

/-- **Weak* convergence of BV derivative measures on a rectangle against `C_c(Ω)`** (Theorem 3.7,
`compactness`, `main.tex` lines 928–941; Corollary 3.20, `cor:compactness`, lines 1305–1312; and
Appendix A, `app:bv-limit`, lines 1502–1536 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking
Mean-Field Planning Games*): if `f_k → f_lim` in `L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d` with
uniformly bounded BV variations, then `f_lim` belongs to `MemBV`, and the coordinate derivative
measures `(μ_t^k, μ_x^k)` converge to `(ν_t, ν_x)` against every continuous test function `ζ`
with compact support contained in `Ω`. Following Appendix A, convergence is proved first for
`C_c^1(Ω)` tests by integration by parts, and extended to `C_c(Ω)` by uniform mollification inside
`Ω` and the uniform bound on total variations, without invoking general Radon compactness. -/
theorem rectangle_bv_derivatives_tendsto {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim : ℝ × ℝ → ℝ}
    {μ_t μ_x : ℕ → SignedMeasure (ℝ × ℝ)} {ν_t ν_x : SignedMeasure (ℝ × ℝ)}
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0))
    (hμ_t_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t k A = 0)
    (hμ_x_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x k A = 0)
    (hμ_ibp : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂(μ_t k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_t k).toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart))
    (hν_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_t A = 0)
    (hν_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_x A = 0)
    (hν_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂ν_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart))
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d) :
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f_lim (x 0, x 1)) ∧
    (∀ k, Integrable ζ (μ_t k).toJordanDecomposition.posPart ∧
      Integrable ζ (μ_t k).toJordanDecomposition.negPart ∧
      Integrable ζ (μ_x k).toJordanDecomposition.posPart ∧
      Integrable ζ (μ_x k).toJordanDecomposition.negPart) ∧
    Integrable ζ ν_t.toJordanDecomposition.posPart ∧
    Integrable ζ ν_t.toJordanDecomposition.negPart ∧
    Integrable ζ ν_x.toJordanDecomposition.posPart ∧
    Integrable ζ ν_x.toJordanDecomposition.negPart ∧
    Tendsto (fun k => (∫ z, ζ z ∂(μ_t k).toJordanDecomposition.posPart) -
      ∫ z, ζ z ∂(μ_t k).toJordanDecomposition.negPart) atTop
      (𝓝 ((∫ z, ζ z ∂ν_t.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_t.toJordanDecomposition.negPart)) ∧
    Tendsto (fun k => (∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
      ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart) atTop
      (𝓝 ((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart)) := by
  obtain ⟨_, hflim_bv⟩ := memBV_limit_of_l1_tendsto hf hvar hL1
  have hi_tk (k : ℕ) := integrable_signed_of_continuous_compact (μ_t k) hζ hζc
  have hi_xk (k : ℕ) := integrable_signed_of_continuous_compact (μ_x k) hζ hζc
  have hi_t := integrable_signed_of_continuous_compact ν_t hζ hζc
  have hi_x := integrable_signed_of_continuous_compact ν_x hζ hζc
  obtain ⟨hi_tp, hi_tn⟩ := (integrable_jordan_iff ν_t ζ).mp hi_t
  obtain ⟨hi_xp, hi_xn⟩ := (integrable_jordan_iff ν_x ζ).mp hi_x
  have ht_t := tendsto_coord_signedMeasure 0 hf hvar hL1 hμ_t_disj
    (fun k ψ hψr hψc hψs => (hμ_ibp k ψ hψr hψc hψs).1)
    hν_t_disj (fun ψ hψr hψc hψs => (hν_ibp ψ hψr hψc hψs).1) hζ hζc hζs
  have ht_x := tendsto_coord_signedMeasure 1 hf hvar hL1 hμ_x_disj
    (fun k ψ hψr hψc hψs => (hμ_ibp k ψ hψr hψc hψs).2)
    hν_x_disj (fun ψ hψr hψc hψs => (hν_ibp ψ hψr hψc hψs).2) hζ hζc hζs
  refine ⟨hflim_bv,
    fun k => ⟨((integrable_jordan_iff (μ_t k) ζ).mp (hi_tk k)).1,
      ((integrable_jordan_iff (μ_t k) ζ).mp (hi_tk k)).2,
      ((integrable_jordan_iff (μ_x k) ζ).mp (hi_xk k)).1,
      ((integrable_jordan_iff (μ_x k) ζ).mp (hi_xk k)).2⟩,
    hi_tp, hi_tn, hi_xp, hi_xn, ?_, ?_⟩
  · simpa only [fun k => integral_eq_jordanIntegral (μ_t k) (hi_tk k),
      integral_eq_jordanIntegral ν_t hi_t, jordanIntegral] using ht_t
  · simpa only [fun k => integral_eq_jordanIntegral (μ_x k) (hi_xk k),
      integral_eq_jordanIntegral ν_x hi_x, jordanIntegral] using ht_x

/-! ### Result (3): Passage to the limit of signed-measure nonnegativity -/

private theorem negPart_eq_zero_of_nonneg {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) (hσ : ∀ A, MeasurableSet A → 0 ≤ σ A) :
    σ.toJordanDecomposition.negPart = 0 := by
  let j := σ.toJordanDecomposition
  let S := j.mutuallySingular.nullSet
  have hS : MeasurableSet S := j.mutuallySingular.measurableSet_nullSet
  have hpS : j.posPart S = 0 := j.mutuallySingular.measure_nullSet
  have hnSc : j.negPart Sᶜ = 0 := j.mutuallySingular.measure_compl_nullSet
  ext A hA
  simp only [Measure.coe_zero, Pi.zero_apply]
  have hsplit : A = (A ∩ S) ∪ (A \ S) := by simp
  have hAS_pos : j.posPart (A ∩ S) = 0 :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq hpS) zero_le
  have hAS_real : 0 ≤ j.posPart.real (A ∩ S) - j.negPart.real (A ∩ S) := by
    rw [← σ.apply_eq_posPart_real_sub_negPart_real (hA.inter hS)]
    exact hσ (A ∩ S) (hA.inter hS)
  have hp_real_zero : j.posPart.real (A ∩ S) = 0 := by simp [Measure.real, hAS_pos]
  have hn_real_zero : j.negPart.real (A ∩ S) = 0 := by
    have h1 : 0 ≤ j.negPart.real (A ∩ S) := measureReal_nonneg
    linarith
  have hn_AS : j.negPart (A ∩ S) = 0 :=
    (measureReal_eq_zero_iff (μ := j.negPart)).mp hn_real_zero
  have hn_diff : j.negPart (A \ S) = 0 :=
    le_antisymm ((measure_mono (sdiff_subset_compl A S)).trans_eq hnSc) zero_le
  change j.negPart A = 0
  conv_lhs => rw [hsplit]
  rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hA.diff hS),
    hn_AS, hn_diff, add_zero]

private theorem integral_nonneg_of_signed_nonneg {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) (hσ : ∀ A, MeasurableSet A → 0 ≤ σ A)
    {ζ : α → ℝ} (hζi : σ.Integrable ζ) (hζ_nn : ∀ z, 0 ≤ ζ z) :
    0 ≤ ∫ᵛ z, ζ z ∂•σ := by
  rw [integral_eq_jordanIntegral σ hζi]
  unfold jordanIntegral
  rw [negPart_eq_zero_of_nonneg σ hσ, integral_zero_measure, sub_zero]
  exact integral_nonneg hζ_nn

private theorem withDensityᵥ_restrict_apply {Ω : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g Ω volume) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ((volume.restrict Ω).withDensityᵥ g) A = ∫ z in A ∩ Ω, g z := by
  rw [withDensityᵥ_apply hg hA, Measure.restrict_restrict hA]

private theorem integral_withDensityᵥ_restrict {Ω : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g Ω volume)
    {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) :
    ((volume.restrict Ω).withDensityᵥ g).Integrable ζ ∧
      IntegrableOn (fun z => ζ z * g z) Ω volume ∧
      (∫ᵛ z, ζ z ∂•((volume.restrict Ω).withDensityᵥ g)) = ∫ z in Ω, ζ z * g z := by
  obtain ⟨C, hC⟩ := (hζc.isCompact_range hζ).isBounded.exists_norm_le
  have hb : ∀ᵐ z ∂volume.restrict Ω, ‖ζ z‖ ≤ C :=
    Eventually.of_forall fun z => hC _ (mem_range_self z)
  obtain ⟨hi, he⟩ := integral_withDensityᵥ_eq_integral_mul (ρ := volume.restrict Ω) hg
    hζ.aestronglyMeasurable hb
  exact ⟨hi, hg.bdd_mul hζ.aestronglyMeasurable hb, he⟩

/-- **Passage to the limit of signed-measure nonnegativity on a rectangle** (Corollary 3.20,
`cor:compactness`, `main.tex` lines 1305–1312, specifically lines 1309–1312 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f_k → f_lim` in `L¹(Ω)` on
`Ω = Ioo a b ×ˢ Ioo c d` with uniformly bounded BV variations, `g ∈ L¹(Ω)`, and the spatial
derivative measures satisfy `μ_x^k(A) + ∫_{A ∩ Ω} g ≥ 0` for every `k` and every measurable set
`A`, then the limit spatial derivative measure `ν_x` satisfies `ν_x(A) + ∫_{A ∩ Ω} g ≥ 0` for
every measurable set `A` as well as nonnegativity against every nonnegative `C_c(Ω)` test
function. Setwise nonnegativity on measurable sets and distributional nonnegativity against
nonnegative `C_c(Ω)` tests are equivalent for finite signed measures supported in `Ω` by Jordan
decomposition and inner/outer Borel regularity on `ℝ × ℝ`. -/
theorem rectangle_bv_deriv_x_add_density_nonneg_of_tendsto {a b c d : ℝ}
    {f : ℕ → ℝ × ℝ → ℝ} {f_lim g : ℝ × ℝ → ℝ}
    {μ_x : ℕ → SignedMeasure (ℝ × ℝ)} {ν_x : SignedMeasure (ℝ × ℝ)}
    (hf : ∀ k, MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1)))
    (hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f k (x 0, x 1))) < ⊤)
    (hL1 : Tendsto (fun k => eLpNorm (f k - f_lim) 1
      (volume.restrict (Ioo a b ×ˢ Ioo c d))) atTop (𝓝 0))
    (hg : IntegrableOn g (Ioo a b ×ˢ Ioo c d) volume)
    (hμ_x_disj : ∀ k A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x k A = 0)
    (hμ_x_ibp : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f k z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(μ_x k).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(μ_x k).toJordanDecomposition.negPart))
    (hν_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → ν_x A = 0)
    (hν_x_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f_lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart))
    (hnonneg : ∀ k A, MeasurableSet A →
      0 ≤ μ_x k A + ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), g z) :
    (∀ A, MeasurableSet A →
      IntegrableOn g (A ∩ (Ioo a b ×ˢ Ioo c d)) volume ∧
      0 ≤ ν_x A + ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), g z) ∧
    ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d → (∀ z, 0 ≤ ζ z) →
      Integrable ζ ν_x.toJordanDecomposition.posPart ∧
      Integrable ζ ν_x.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * g z) (Ioo a b ×ˢ Ioo c d) volume ∧
      0 ≤ ((∫ z, ζ z ∂ν_x.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂ν_x.toJordanDecomposition.negPart) +
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g z := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  let γ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ g
  have htest_lim : ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → (∀ z, 0 ≤ ζ z) →
      Integrable ζ ν_x.toJordanDecomposition.posPart ∧
      Integrable ζ ν_x.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * g z) Ω volume ∧
      0 ≤ jordanIntegral ν_x ζ + ∫ z in Ω, ζ z * g z := by
    intro ζ hζ hζc hζs hζ_nn
    have hi_ν : ν_x.Integrable ζ := integrable_signed_of_continuous_compact ν_x hζ hζc
    obtain ⟨hi_νp, hi_νn⟩ := (integrable_jordan_iff ν_x ζ).mp hi_ν
    obtain ⟨hi_γ, hζg_int, hγ_int⟩ := integral_withDensityᵥ_restrict hg hζ hζc
    refine ⟨hi_νp, hi_νn, hζg_int, ?_⟩
    have ht_x := tendsto_coord_signedMeasure 1 hf hvar hL1 hμ_x_disj hμ_x_ibp
      hν_x_disj hν_x_ibp hζ hζc hζs
    have ht_sum : Tendsto (fun k => (∫ᵛ z, ζ z ∂•(μ_x k)) + ∫ z in Ω, ζ z * g z) atTop
        (𝓝 ((∫ᵛ z, ζ z ∂•ν_x) + ∫ z in Ω, ζ z * g z)) :=
      ht_x.add tendsto_const_nhds
    have hk_nn (k : ℕ) : 0 ≤ (∫ᵛ z, ζ z ∂•(μ_x k)) + ∫ z in Ω, ζ z * g z := by
      let σ_k : SignedMeasure (ℝ × ℝ) := μ_x k + γ
      have hσ_k_nn : ∀ A, MeasurableSet A → 0 ≤ σ_k A := by
        intro A hA
        change 0 ≤ μ_x k A + γ A
        rw [withDensityᵥ_restrict_apply hg hA]
        exact hnonneg k A hA
      have hi_μk : (μ_x k).Integrable ζ :=
        integrable_signed_of_continuous_compact (μ_x k) hζ hζc
      have hi_σk : σ_k.Integrable ζ := hi_μk.add_vectorMeasure hi_γ
      have h0 := integral_nonneg_of_signed_nonneg σ_k hσ_k_nn hi_σk hζ_nn
      rwa [VectorMeasure.integral_add_vectorMeasure hi_μk hi_γ, hγ_int] at h0
    have hlim_nn := ge_of_tendsto' ht_sum hk_nn
    rwa [integral_eq_jordanIntegral ν_x hi_ν] at hlim_nn
  refine ⟨fun A hA => ⟨hg.mono_set inter_subset_right, ?_⟩, htest_lim⟩
  let σ_lim : SignedMeasure (ℝ × ℝ) := ν_x + γ
  have hσ_disj : ∀ B, MeasurableSet B → Disjoint B Ω → σ_lim B = 0 := by
    intro B hB hd
    change ν_x B + γ B = 0
    rw [hν_x_disj B hB hd, withDensityᵥ_restrict_apply hg hB,
      hd.inter_eq, setIntegral_empty, add_zero]
  have hσ_test : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ω → (∀ z, 0 ≤ ζ z) → 0 ≤ ∫ᵛ z, ζ z ∂•σ_lim := by
    intro ζ hζr hζc hζs hζ_nn
    have hi_ν : ν_x.Integrable ζ := integrable_signed_of_continuous_compact ν_x hζr.continuous hζc
    obtain ⟨hi_γ, _, hγ_int⟩ := integral_withDensityᵥ_restrict hg hζr.continuous hζc
    rw [VectorMeasure.integral_add_vectorMeasure hi_ν hi_γ,
      integral_eq_jordanIntegral ν_x hi_ν, hγ_int]
    exact (htest_lim ζ hζr.continuous hζc hζs hζ_nn).2.2.2
  have hA_nn := nonneg_of_c1_test_nonneg hΩ σ_lim hσ_disj hσ_test A hA
  change 0 ≤ ν_x A + γ A at hA_nn
  rwa [withDensityᵥ_restrict_apply hg hA] at hA_nn

/-! ### Result (4): `W^{1,1}` identification of rectangle BV derivative measures -/

/-- **`W^{1,1}` identification of BV derivative measures on a rectangle** (Definition 3.4,
`BV_functions`, `main.tex` lines 901–909, and Corollary 3.20, `cor:compactness`, lines 1309–1311
of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f, f_t, f_x` are
integrable on `Ω = Ioo a b ×ˢ Ioo c d` and satisfy the weak-derivative integration-by-parts
identities against `C_c^1(Ω)`, then `f` belongs to `MemBV` on `Ω` with variation bounded by
`∫_Ω |f_t| + ∫_Ω |f_x|`, and the signed measures `μ_t₀ = (volume.restrict Ω).withDensityᵥ f_t`
and `μ_x₀ = (volume.restrict Ω).withDensityᵥ f_x` evaluate on measurable sets `A` to
`∫_{A ∩ Ω} f_t` and `∫_{A ∩ Ω} f_x`, vanish on measurable sets disjoint from `Ω`, integrate
continuous compactly supported functions as `∫_Ω ζ f_t` and `∫_Ω ζ f_x`, and uniquely coincide
with any signed derivative measures of `f` on `Ω`. -/
theorem rectangle_bv_derivatives_of_weakDeriv {a b c d : ℝ}
    {f f_t f_x : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hft : IntegrableOn f_t (Ioo a b ×ˢ Ioo c d) volume)
    (hfx : IntegrableOn f_x (Ioo a b ×ˢ Ioo c d) volume)
    (hibp_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, f_t z * ζ z))
    (hibp_x : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, f_x z * ζ z)) :
    let μ_t₀ : SignedMeasure (ℝ × ℝ) :=
      (volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ f_t
    let μ_x₀ : SignedMeasure (ℝ × ℝ) :=
      (volume.restrict (Ioo a b ×ˢ Ioo c d)).withDensityᵥ f_x
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)) ∧
    variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)) ≤
        (∫⁻ z in Ioo a b ×ˢ Ioo c d, ‖f_t z‖ₑ) +
          ∫⁻ z in Ioo a b ×ˢ Ioo c d, ‖f_x z‖ₑ ∧
    (∀ A, MeasurableSet A →
      μ_t₀ A = ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), f_t z) ∧
    (∀ A, MeasurableSet A →
      μ_x₀ A = ∫ z in A ∩ (Ioo a b ×ˢ Ioo c d), f_x z) ∧
    (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) →
      μ_t₀ A = 0 ∧ μ_x₀ A = 0) ∧
    (∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      Integrable ζ μ_t₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_t₀.toJordanDecomposition.negPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * f_t z) (Ioo a b ×ˢ Ioo c d) volume ∧
      IntegrableOn (fun z => ζ z * f_x z) (Ioo a b ×ˢ Ioo c d) volume ∧
      ((∫ z, ζ z ∂μ_t₀.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂μ_t₀.toJordanDecomposition.negPart) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * f_t z ∧
      ((∫ z, ζ z ∂μ_x₀.toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂μ_x₀.toJordanDecomposition.negPart) =
        ∫ z in Ioo a b ×ˢ Ioo c d, ζ z * f_x z) ∧
    ∀ μ_t μ_x : SignedMeasure (ℝ × ℝ),
      (∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) →
        μ_t A = 0 ∧ μ_x A = 0) →
      (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
          -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) →
      μ_t = μ_t₀ ∧ μ_x = μ_x₀ := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  let μ_t₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_t
  let μ_x₀ : SignedMeasure (ℝ × ℝ) := (volume.restrict Ω).withDensityᵥ f_x
  have hf_E : Integrable (fun x : E 2 => f (planeCLE x)) (volume.restrict (planeCLE ⁻¹' Ω)) :=
    (integrableOn_comp_planeCLE_iff hΩ.measurableSet).mpr hf
  have hvar_le : variation (planeCLE ⁻¹' Ω) (fun x => f (planeCLE x)) ≤
      (∫⁻ z in Ω, ‖f_t z‖ₑ) + ∫⁻ z in Ω, ‖f_x z‖ₑ := by
    refine iSup_le fun φ => ?_
    let ζ₀ : ℝ × ℝ → ℝ := fun z => φ.val (planeCLE.symm z) 0
    let ζ₁ : ℝ × ℝ → ℝ := fun z => φ.val (planeCLE.symm z) 1
    have hζ_reg (i : Fin 2) : ContDiff ℝ 1 (fun z => φ.val (planeCLE.symm z) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (φ.regular.comp planeCLE.symm.contDiff)
    have hζ_comp (i : Fin 2) : HasCompactSupport (fun z => φ.val (planeCLE.symm z) i) :=
      (φ.compact.comp_homeomorph planeCLE.symm.toHomeomorph).comp_left
        (g := fun y : E 2 => y i) rfl
    have hζ_supp (i : Fin 2) : tsupport (fun z => φ.val (planeCLE.symm z) i) ⊆ Ω := by
      intro z hz
      have hz1 : z ∈ tsupport (φ.val ∘ planeCLE.symm.toHomeomorph) :=
        (tsupport_comp_subset (g := fun y : E 2 => y i) rfl _) hz
      rw [tsupport_comp_eq_preimage φ.val planeCLE.symm.toHomeomorph] at hz1
      have hmem := φ.inside hz1
      change planeCLE (planeCLE.symm z) ∈ Ω at hmem
      rwa [planeCLE.apply_symm_apply] at hmem
    have hζ_bd (i : Fin 2) (z : ℝ × ℝ) : ‖φ.val (planeCLE.symm z) i‖ ≤ 1 :=
      (PiLp.norm_apply_le (φ.val (planeCLE.symm z)) i).trans (φ.bound (planeCLE.symm z))
    have hdiv_eq (x : E 2) : div φ.val x =
        fderiv ℝ ζ₀ (planeCLE x) (1, 0) + fderiv ℝ ζ₁ (planeCLE x) (0, 1) := by
      have heq0 : (fun y => φ.val y 0) = fun y => ζ₀ (planeCLE y) := by
        ext y; simp [ζ₀]
      have heq1 : (fun y => φ.val y 1) = fun y => ζ₁ (planeCLE y) := by
        ext y; simp [ζ₁]
      rw [div, Fin.sum_univ_two, heq0, heq1,
        coordDeriv_comp_planeCLE (hζ_reg 0) 0 x, coordDeriv_comp_planeCLE (hζ_reg 1) 1 x]
      rfl
    have hint_d (i : Fin 2) :
        IntegrableOn (fun z => f z * fderiv ℝ (fun w => φ.val (planeCLE.symm w) i) z (basisDir i))
          Ω volume := by
      let g_i := fun z => fderiv ℝ (fun w => φ.val (planeCLE.symm w) i) z (basisDir i)
      have hgi_c : Continuous g_i :=
        ((hζ_reg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hgi_k : HasCompactSupport g_i := (hζ_comp i).fderiv_apply ℝ (basisDir i)
      obtain ⟨C, hC⟩ := (hgi_k.isCompact_range hgi_c).isBounded.exists_norm_le
      have h1 : IntegrableOn (fun z => g_i z * f z) Ω volume :=
        hf.bdd_mul hgi_c.aestronglyMeasurable
          (Eventually.of_forall fun z => hC _ (mem_range_self z))
      exact h1.congr_fun (fun z _ => mul_comm _ _) hΩ.measurableSet
    have h_pairing : (∫ x in planeCLE ⁻¹' Ω, f (planeCLE x) * div φ.val x) =
        -(∫ z in Ω, f_t z * ζ₀ z) - ∫ z in Ω, f_x z * ζ₁ z := by
      simp_rw [hdiv_eq]
      have heq_fn : (fun x : E 2 => f (planeCLE x) *
          (fderiv ℝ ζ₀ (planeCLE x) (1, 0) + fderiv ℝ ζ₁ (planeCLE x) (0, 1))) =
          fun x : E 2 => (fun z => f z * fderiv ℝ ζ₀ z (1, 0) +
            f z * fderiv ℝ ζ₁ z (0, 1)) (planeCLE x) := by
        ext x; ring
      have hint0 : IntegrableOn (fun z => f z * fderiv ℝ ζ₀ z (1, 0)) Ω volume := hint_d 0
      have hint1 : IntegrableOn (fun z => f z * fderiv ℝ ζ₁ z (0, 1)) Ω volume := hint_d 1
      rw [heq_fn, setIntegral_comp_planeCLE hΩ.measurableSet
        (fun z => f z * fderiv ℝ ζ₀ z (1, 0) + f z * fderiv ℝ ζ₁ z (0, 1)),
        integral_add hint0 hint1,
        hibp_t ζ₀ (hζ_reg 0) (hζ_comp 0) (hζ_supp 0),
        hibp_x ζ₁ (hζ_reg 1) (hζ_comp 1) (hζ_supp 1), sub_eq_add_neg]
    rw [h_pairing]
    have h_abs : -(∫ z in Ω, f_t z * ζ₀ z) - (∫ z in Ω, f_x z * ζ₁ z) ≤
        ‖∫ z in Ω, f_t z * ζ₀ z‖ + ‖∫ z in Ω, f_x z * ζ₁ z‖ := by
      have h1 := neg_le_abs (∫ z in Ω, f_t z * ζ₀ z)
      have h2 := neg_le_abs (∫ z in Ω, f_x z * ζ₁ z)
      simp only [Real.norm_eq_abs]
      linarith
    calc
      ENNReal.ofReal (-(∫ z in Ω, f_t z * ζ₀ z) - ∫ z in Ω, f_x z * ζ₁ z)
          ≤ ENNReal.ofReal (‖∫ z in Ω, f_t z * ζ₀ z‖ + ‖∫ z in Ω, f_x z * ζ₁ z‖) :=
        ENNReal.ofReal_le_ofReal h_abs
      _ = ‖∫ z in Ω, f_t z * ζ₀ z‖ₑ + ‖∫ z in Ω, f_x z * ζ₁ z‖ₑ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      _ ≤ (∫⁻ z in Ω, ‖f_t z * ζ₀ z‖ₑ) + ∫⁻ z in Ω, ‖f_x z * ζ₁ z‖ₑ :=
        add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _)
      _ ≤ (∫⁻ z in Ω, ‖f_t z‖ₑ) + ∫⁻ z in Ω, ‖f_x z‖ₑ := by
        refine add_le_add (lintegral_mono fun z => ?_) (lintegral_mono fun z => ?_)
        · have hb0 : ‖ζ₀ z‖ₑ ≤ 1 := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_one.mpr (hζ_bd 0 z)
          rw [enorm_mul]
          exact (mul_le_mul' le_rfl hb0).trans_eq (mul_one _)
        · have hb1 : ‖ζ₁ z‖ₑ ≤ 1 := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_one.mpr (hζ_bd 1 z)
          rw [enorm_mul]
          exact (mul_le_mul' le_rfl hb1).trans_eq (mul_one _)
  have hvar_lt_top : variation (planeCLE ⁻¹' Ω) (fun x => f (planeCLE x)) < ⊤ :=
    hvar_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hft.2, hfx.2⟩)
  have h_apply_t : ∀ A, MeasurableSet A → μ_t₀ A = ∫ z in A ∩ Ω, f_t z :=
    fun _ hA => withDensityᵥ_restrict_apply hft hA
  have h_apply_x : ∀ A, MeasurableSet A → μ_x₀ A = ∫ z in A ∩ Ω, f_x z :=
    fun _ hA => withDensityᵥ_restrict_apply hfx hA
  have h_disj : ∀ A, MeasurableSet A → Disjoint A Ω → μ_t₀ A = 0 ∧ μ_x₀ A = 0 := by
    intro A hA hd
    simp [h_apply_t A hA, h_apply_x A hA, hd.inter_eq]
  have h_jordan : ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      Integrable ζ μ_t₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_t₀.toJordanDecomposition.negPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.posPart ∧
      Integrable ζ μ_x₀.toJordanDecomposition.negPart ∧
      IntegrableOn (fun z => ζ z * f_t z) Ω volume ∧
      IntegrableOn (fun z => ζ z * f_x z) Ω volume ∧
      jordanIntegral μ_t₀ ζ = ∫ z in Ω, ζ z * f_t z ∧
      jordanIntegral μ_x₀ ζ = ∫ z in Ω, ζ z * f_x z := by
    intro ζ hζ hζc
    obtain ⟨hi_t, hζft_int, hint_t⟩ := integral_withDensityᵥ_restrict hft hζ hζc
    obtain ⟨hi_x, hζfx_int, hint_x⟩ := integral_withDensityᵥ_restrict hfx hζ hζc
    obtain ⟨hi_tp, hi_tn⟩ := (integrable_jordan_iff μ_t₀ ζ).mp hi_t
    obtain ⟨hi_xp, hi_xn⟩ := (integrable_jordan_iff μ_x₀ ζ).mp hi_x
    rw [integral_eq_jordanIntegral μ_t₀ hi_t] at hint_t
    rw [integral_eq_jordanIntegral μ_x₀ hi_x] at hint_x
    exact ⟨hi_tp, hi_tn, hi_xp, hi_xn, hζft_int, hζfx_int, hint_t, hint_x⟩
  refine ⟨⟨hf_E, hvar_lt_top⟩, hvar_le, h_apply_t, h_apply_x, h_disj, h_jordan, ?_⟩
  intro μ_t μ_x hμ_disj hμ_ibp
  refine rectangle_bv_derivatives_unique
    (fun A hA hd => (hμ_disj A hA hd).1)
    (fun A hA hd => (hμ_disj A hA hd).2)
    (fun A hA hd => (h_disj A hA hd).1)
    (fun A hA hd => (h_disj A hA hd).2)
    hμ_ibp (fun ζ hζr hζc hζs => ⟨?_, ?_⟩)
  · rw [hibp_t ζ hζr hζc hζs]
    have hj := (h_jordan ζ hζr.continuous hζc).2.2.2.2.2.2.1
    change _ = -jordanIntegral μ_t₀ ζ
    rw [hj]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  · rw [hibp_x ζ hζr hζc hζs]
    have hj := (h_jordan ζ hζr.continuous hζc).2.2.2.2.2.2.2
    change _ = -jordanIntegral μ_x₀ ζ
    rw [hj]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

end

end AnalysisBase.BoundedVariation
