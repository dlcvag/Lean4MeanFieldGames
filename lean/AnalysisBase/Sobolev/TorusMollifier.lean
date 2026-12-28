/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusSmoothing
import AnalysisBase.Lp.Young
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusW2p

/-!
# Smooth periodic mollifiers and commutation with weak derivatives on the torus

We develop smooth periodic mollification `ρ ⋆ u` on the normalized torus `UnitAddTorus (Fin d)`
and its Euclidean lift using `AnalysisBase.Sobolev.TorusDensity.smoothConvolution`,
`AnalysisBase.Lp.young_convolution`, and `AnalysisBase.Sobolev.TorusW2p`, corresponding to
L. C. Evans, *Partial Differential Equations*, 2nd ed., Sections 5.2–5.3, and D. Gilbarg and
N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Sections 7.2 and 7.5.

Note that the density of smooth periodic test functions in establishing weak derivatives
(`HasWeakDeriv`) is already proved in `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq` and
is therefore not duplicated here.

## Main declarations

`torusMollifier`, `smoothConvolutionLp`, `eLpNorm_smoothConvolution_le`,
`tendsto_mollify_Lp`, `tendstoUniformly_mollify`, `partialDeriv_smoothConvolution_eq`,
`secondDeriv_smoothConvolution_eq`, `laplacian_smoothConvolution_w2p_eq`,
`smoothLaplacian_smoothConvolution_of_hasWeakLaplacian`,
`tendsto_mollify_W1p`, `tendsto_mollify_W2p`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal Convolution ContDiff
open AnalysisBase.Domains AnalysisBase.Lp AnalysisBase.Sobolev AnalysisBase.Sobolev.TorusDensity

namespace AnalysisBase.Sobolev.TorusMollifier

noncomputable section

private instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant where
  neg_eq_self := by
    change Measure.map Neg.neg (Measure.pi fun _ : Fin d => AddCircle.haarAddCircle) = _
    exact (measurePreserving_pi _ _ fun _ => Measure.measurePreserving_neg _).map_eq

/-! ### Smooth convolution basics and `Lp` packaging -/

/-- Pointwise evaluation of `(smoothConvolution ρ u).toTorus` equals the torus convolution of
`ρ.toTorus` with the `Lp` representative `u`. -/
theorem smoothConvolution_toTorus {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    (u : Lp ℝ p (torusMeasure d)) (z : UnitAddTorus (Fin d)) :
    (smoothConvolution ρ u).toTorus z =
      (ρ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) z := by
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  rw [(smoothConvolution ρ u).toTorus_lift]
  rfl

/-- Convolution with a smooth periodic kernel depends on `u` only through its Haar a.e.
equivalence class, pointwise on `EuclideanSpace ℝ (Fin d)`. -/
theorem smoothConvolution_eq_of_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ρ : SmoothPeriodic d) {u : Lp ℝ p (torusMeasure d)} {v : Lp ℝ q (torusMeasure d)}
    (huv : (u : _ → ℝ) =ᵐ[torusMeasure d] v) (x : EuclideanSpace ℝ (Fin d)) :
    smoothConvolution ρ u x = smoothConvolution ρ v x := by
  change (∫ y, ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y) (u (torusQuotient d x - y))
      ∂torusMeasure d) =
    ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y) (v (torusQuotient d x - y)) ∂torusMeasure d
  refine integral_congr_ae ?_
  have hsub := (Measure.measurePreserving_sub_left (torusMeasure d)
    (torusQuotient d x)).quasiMeasurePreserving.ae huv
  exact hsub.mono fun y hy => congrArg (ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y)) hy

private theorem smoothPartialDeriv_eq_of_pointwise {d : ℕ} (φ ψ : SmoothPeriodic d)
    (hfun : ∀ x, φ x = ψ x) : φ = ψ := by
  cases φ with | mk f _ _ =>
  cases ψ with | mk g _ _ =>
  have h : f = g := funext hfun
  subst h
  rfl

private theorem smoothConvolution_ext_of_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ρ : SmoothPeriodic d) {u : Lp ℝ p (torusMeasure d)} {v : Lp ℝ q (torusMeasure d)}
    (huv : (u : _ → ℝ) =ᵐ[torusMeasure d] v) :
    smoothConvolution ρ u = smoothConvolution ρ v :=
  smoothPartialDeriv_eq_of_pointwise _ _ (smoothConvolution_eq_of_ae ρ huv)

/-- Convolution with a smooth periodic kernel depends on `u` only through its Haar a.e.
equivalence class, pointwise on `UnitAddTorus (Fin d)`. -/
theorem smoothConvolution_toTorus_eq_of_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ρ : SmoothPeriodic d) {u : Lp ℝ p (torusMeasure d)} {v : Lp ℝ q (torusMeasure d)}
    (huv : (u : _ → ℝ) =ᵐ[torusMeasure d] v) (z : UnitAddTorus (Fin d)) :
    (smoothConvolution ρ u).toTorus z = (smoothConvolution ρ v).toTorus z := by
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  simpa [(smoothConvolution _ _).toTorus_lift] using smoothConvolution_eq_of_ae ρ huv x

private theorem smoothConvolution_toTorus_eq_integral {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (uLp : Lp ℝ p (torusMeasure d)) {u : UnitAddTorus (Fin d) → ℝ}
    (huLp : (uLp : _ → ℝ) =ᵐ[torusMeasure d] u) (z : UnitAddTorus (Fin d)) :
    (smoothConvolution ρ uLp).toTorus z = ∫ y, ρ.toTorus y * u (z - y) ∂torusMeasure d := by
  rw [smoothConvolution_toTorus, convolution_def]
  exact integral_congr_ae (((Measure.measurePreserving_sub_left (torusMeasure d)
    z).quasiMeasurePreserving.ae huLp).mono fun y hy => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hy])

/-- Mollification of any `L^p` function (`1 ≤ p ≤ ∞`) by a smooth periodic kernel is `C^∞` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem smoothConvolution_contDiff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    (u : Lp ℝ p (torusMeasure d)) :
    ContDiff ℝ ∞ (smoothConvolution ρ u) :=
  (smoothConvolution ρ u).smooth

/-- Mollification of any `L^p` function (`1 ≤ p ≤ ∞`) descends to a continuous function on
`UnitAddTorus (Fin d)`. -/
theorem smoothConvolution_continuous_toTorus {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) :
    Continuous (smoothConvolution ρ u).toTorus :=
  continuous_toTorus (smoothConvolution ρ u)

/-- Package `(smoothConvolution ρ u).toTorus` as an element of `Lp ℝ p (torusMeasure d)` for any
`1 ≤ p ≤ ∞`. -/
def smoothConvolutionLp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (torusMeasure d)) :
    Lp ℝ p (torusMeasure d) :=
  ((smoothConvolution ρ u).toTorus_memLp_top.mono_exponent le_top).toLp
    (smoothConvolution ρ u).toTorus

/-- The `Lp` representative of `smoothConvolutionLp p ρ u` agrees a.e. with
`(smoothConvolution ρ u).toTorus`. -/
theorem smoothConvolutionLp_ae {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (torusMeasure d)) :
    (smoothConvolutionLp p ρ u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      (smoothConvolution ρ u).toTorus :=
  MemLp.coeFn_toLp ((smoothConvolution ρ u).toTorus_memLp_top.mono_exponent le_top)

/-- `smoothConvolutionLp p ρ u` equals
`TorusW2p.value (TorusW2p.ofSmooth p (smoothConvolution ρ u))`. -/
theorem smoothConvolutionLp_eq_value_ofSmooth_w2p {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (torusMeasure d)) :
    smoothConvolutionLp p ρ u = TorusW2p.value (TorusW2p.ofSmooth p (smoothConvolution ρ u)) :=
  Lp.ext ((smoothConvolutionLp_ae p ρ u).trans (TorusW2p.value_ofSmooth p _).symm)

/-- `smoothConvolutionLp p ρ u` equals `Torus.value (Torus.ofSmooth p (smoothConvolution ρ u))`. -/
theorem smoothConvolutionLp_eq_value_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (torusMeasure d)) :
    smoothConvolutionLp p ρ u = Torus.value (Torus.ofSmooth p (smoothConvolution ρ u)) :=
  Lp.ext ((smoothConvolutionLp_ae p ρ u).trans (Torus.value_ofSmooth p _).symm)

/-- For finite exponents `p ≠ ⊤`, `smoothConvolutionLp p ρ u` coincides with `torusAverage`. -/
theorem smoothConvolutionLp_eq_torusAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ρ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) :
    smoothConvolutionLp p ρ u = torusAverage ρ.toTorus u :=
  Lp.ext ((smoothConvolutionLp_ae p ρ u).trans (torusAverage_ae_eq_smoothConvolution hp ρ u).symm)

/-! ### Young `L^p` bounds (`1 ≤ p ≤ ∞`) -/

/-- Young convolution bound on `UnitAddTorus (Fin d)`: for every `1 ≤ p ≤ ∞`,
`eLpNorm (ρ ⋆ u) p ≤ eLpNorm ρ 1 * eLpNorm u p`. -/
theorem eLpNorm_smoothConvolution_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    (u : Lp ℝ p (torusMeasure d)) :
    eLpNorm (smoothConvolution ρ u).toTorus p (torusMeasure d) ≤
      eLpNorm ρ.toTorus 1 (torusMeasure d) * eLpNorm u p (torusMeasure d) := by
  have hy := young_convolution (μ := torusMeasure d) (p := 1) (q := p) (r := p)
    le_rfl (Fact.out : 1 ≤ p) (by simp : (1 : ℝ≥0∞) + p⁻¹ = (1 : ℝ≥0∞)⁻¹ + p⁻¹)
    (ρ.toTorus_memLp_top.mono_exponent le_top) (Lp.memLp u)
  rw [show (smoothConvolution ρ u).toTorus =
    (ρ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) from
      funext (smoothConvolution_toTorus ρ u)]
  exact hy.2.2

/-- Nonnegativity and unit mass give `L^p` contraction `eLpNorm (ρ ⋆ u) p ≤ eLpNorm u p` for all
`1 ≤ p ≤ ∞`. -/
theorem eLpNorm_smoothConvolution_le_of_nonneg {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (hn : ∀ z, 0 ≤ ρ.toTorus z)
    (hi : ∫ z, ρ.toTorus z ∂torusMeasure d = 1) (u : Lp ℝ p (torusMeasure d)) :
    eLpNorm (smoothConvolution ρ u).toTorus p (torusMeasure d) ≤ eLpNorm u p (torusMeasure d) := by
  have h1 : eLpNorm ρ.toTorus 1 (torusMeasure d) = 1 := by
    have h_enorm : (∫⁻ z, ‖ρ.toTorus z‖ₑ ∂torusMeasure d) =
        ∫⁻ z, ENNReal.ofReal (ρ.toTorus z) ∂torusMeasure d :=
      lintegral_congr fun z => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn z)]
    rw [eLpNorm_one_eq_lintegral_enorm (continuous_toTorus ρ).aestronglyMeasurable, h_enorm,
      ← ofReal_integral_eq_lintegral_ofReal
        ((ρ.toTorus_memLp_top.mono_exponent le_top).integrable le_rfl) (Eventually.of_forall hn),
      hi, ENNReal.ofReal_one]
  exact (eLpNorm_smoothConvolution_le ρ u).trans (by rw [h1, one_mul])

/-- `Lp` norm contraction `‖smoothConvolutionLp p ρ u‖ ≤ ‖u‖` for any nonnegative unit-mass smooth
periodic kernel and any `1 ≤ p ≤ ∞`. -/
theorem norm_smoothConvolutionLp_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    (hn : ∀ z, 0 ≤ ρ.toTorus z) (hi : ∫ z, ρ.toTorus z ∂torusMeasure d = 1)
    (u : Lp ℝ p (torusMeasure d)) :
    ‖smoothConvolutionLp p ρ u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (smoothConvolutionLp_ae p ρ u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_smoothConvolution_le_of_nonneg ρ hn hi u)

/-! ### Canonical smooth periodic mollifier family `torusMollifier` -/

private def unnormMollifier (d : ℕ) (ε : ℝ) : SmoothPeriodic d where
  toFun x :=
    Real.exp ((if 0 < ε then ε⁻¹ else 1) * ∑ i : Fin d, (Real.cos (2 * Real.pi * x i) - 1))
  smooth := by
    refine Real.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
    refine (Real.contDiff_cos.comp (contDiff_const.mul ?_)).sub contDiff_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  periodic k x := by
    dsimp only
    refine congrArg (fun s : ℝ => Real.exp ((if 0 < ε then ε⁻¹ else 1) * s))
      (Finset.sum_congr rfl fun i _ => ?_)
    have hshift : 2 * Real.pi * (x i + (k i : ℝ)) =
        2 * Real.pi * x i + (k i : ℤ) * (2 * Real.pi) := by ring
    change Real.cos (2 * Real.pi * (x i + (k i : ℝ))) - 1 = _
    rw [hshift, Real.cos_add_int_mul_two_pi]

private theorem unnormMollifier_toTorus_eq_rpow (d : ℕ) (ε : ℝ) (z : UnitAddTorus (Fin d)) :
    (unnormMollifier d ε).toTorus z =
      ((torusSmoothPeak d).toTorus z) ^ (if 0 < ε then ε⁻¹ else 1) := by
  let r : ℝ := if 0 < ε then ε⁻¹ else 1
  let s : ℝ := ∑ i : Fin d, (Real.cos (2 * Real.pi * torusSection d z i) - 1)
  change Real.exp (r * s) = (Real.exp s) ^ r
  rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, mul_comm s r]

private theorem torusSmoothPeak_toTorus_pos (d : ℕ) (z : UnitAddTorus (Fin d)) :
    0 < (torusSmoothPeak d).toTorus z :=
  Real.exp_pos _

private theorem torusSmoothPeak_toTorus_zero (d : ℕ) :
    (torusSmoothPeak d).toTorus 0 = 1 := by
  rw [show (0 : UnitAddTorus (Fin d)) = torusQuotient d 0 from by funext i; simp [torusQuotient],
    (torusSmoothPeak d).toTorus_lift]
  simp [torusSmoothPeak]

private theorem torusSmoothPeak_toTorus_lt_one {d : ℕ} {z : UnitAddTorus (Fin d)} (hz : z ≠ 0) :
    (torusSmoothPeak d).toTorus z < 1 := by
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  rw [(torusSmoothPeak d).toTorus_lift]
  change Real.exp (∑ i : Fin d, (Real.cos (2 * Real.pi * x i) - 1)) < 1
  rw [Real.exp_lt_one_iff]
  have hle : ∀ i : Fin d, Real.cos (2 * Real.pi * x i) - 1 ≤ 0 := fun i =>
    sub_nonpos.mpr (Real.cos_le_one _)
  have hne : ∃ i : Fin d, Real.cos (2 * Real.pi * x i) - 1 < 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp
      (le_antisymm (Real.cos_le_one _) (by linarith [h i]))
    have hxi : x i = (n : ℝ) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    change ((x i : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hxi, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  obtain ⟨i, hi⟩ := hne
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  exact add_lt_of_lt_of_nonpos hi (Finset.sum_nonpos fun j _ => hle j)

private theorem unnormMollifier_pos (d : ℕ) (ε : ℝ) (z : UnitAddTorus (Fin d)) :
    0 < (unnormMollifier d ε).toTorus z :=
  Real.exp_pos _

private noncomputable def unnormMollifierMass (d : ℕ) (ε : ℝ) : ℝ :=
  ∫ z, (unnormMollifier d ε).toTorus z ∂torusMeasure d

private theorem unnormMollifierMass_pos (d : ℕ) (ε : ℝ) : 0 < unnormMollifierMass d ε :=
  (continuous_toTorus (unnormMollifier d ε)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun z => (unnormMollifier_pos d ε z).le)
    (unnormMollifier_pos d ε 0).ne'

/-- Canonical normalized smooth periodic mollifier `ρ_ε` on `UnitAddTorus (Fin d)`. For `ε > 0`,
`ρ_ε` concentrates near `0` as `ε → 0⁺` (`𝓝[>] 0`). -/
def torusMollifier (d : ℕ) (ε : ℝ) : SmoothPeriodic d where
  toFun x := (unnormMollifierMass d ε)⁻¹ * unnormMollifier d ε x
  smooth := contDiff_const.mul (unnormMollifier d ε).smooth
  periodic k x := by dsimp only; rw [(unnormMollifier d ε).periodic k x]

/-- Every canonical torus mollifier is strictly positive everywhere. -/
theorem torusMollifier_pos (d : ℕ) (ε : ℝ) (z : UnitAddTorus (Fin d)) :
    0 < (torusMollifier d ε).toTorus z :=
  mul_pos (inv_pos.mpr (unnormMollifierMass_pos d ε)) (unnormMollifier_pos d ε z)

/-- Every canonical torus mollifier is nonnegative everywhere. -/
theorem torusMollifier_nonneg (d : ℕ) (ε : ℝ) (z : UnitAddTorus (Fin d)) :
    0 ≤ (torusMollifier d ε).toTorus z :=
  (torusMollifier_pos d ε z).le

/-- Every canonical torus mollifier has unit integral over `torusMeasure d`. -/
theorem integral_torusMollifier (d : ℕ) (ε : ℝ) :
    ∫ z, (torusMollifier d ε).toTorus z ∂torusMeasure d = 1 := by
  change (∫ z, (unnormMollifierMass d ε)⁻¹ * (unnormMollifier d ε).toTorus z ∂torusMeasure d) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (unnormMollifierMass_pos d ε).ne'

/-- Off any open neighborhood of `0`, the canonical torus mollifier converges uniformly to `0` as
`ε → 0⁺` (`𝓝[>] 0`). -/
theorem tendstoUniformlyOn_torusMollifier_compl (d : ℕ) (s : Set (UnitAddTorus (Fin d)))
    (hs : IsOpen s) (h0 : 0 ∈ s) :
    TendstoUniformlyOn (fun ε => (torusMollifier d ε).toTorus) 0 (𝓝[>] 0) sᶜ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  by_cases hne : sᶜ.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hs.isClosed_compl.isCompact.exists_isMaxOn hne
      (continuous_toTorus (torusSmoothPeak d)).continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h => hz₀ (h ▸ h0)
    set m : ℝ := (torusSmoothPeak d).toTorus z₀
    have hm_pos : 0 < m := torusSmoothPeak_toTorus_pos d z₀
    have hm_lt : m < 1 := torusSmoothPeak_toTorus_lt_one hz₀_ne
    set r : ℝ := (m + 1) / 2
    set r' : ℝ := (r + 1) / 2
    have hm_r : m < r := by dsimp [r]; linarith
    have hr_r' : r < r' := by dsimp [r, r']; linarith
    have hr'_lt : r' < 1 := by dsimp [r, r']; linarith
    have hr_pos : 0 < r := hm_pos.trans hm_r
    have hr'_pos : 0 < r' := hr_pos.trans hr_r'
    let U : Set (UnitAddTorus (Fin d)) := {a | r' < (torusSmoothPeak d).toTorus a}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_toTorus _)
    have hU_mem : (0 : UnitAddTorus (Fin d)) ∈ U := by
      change r' < (torusSmoothPeak d).toTorus 0
      rw [torusSmoothPeak_toTorus_zero]
      exact hr'_lt
    have hU_pos : 0 < (torusMeasure d).real U := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hU_open.measure_pos (torusMeasure d) ⟨0, hU_mem⟩).ne'
        (measure_ne_top (torusMeasure d) U)
    have hbase : Tendsto (fun ε : ℝ => ((torusMeasure d).real U)⁻¹ * (r / r') ^ ε⁻¹)
        (𝓝[>] 0) (𝓝 (((torusMeasure d).real U)⁻¹ * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_rpow_atTop_of_base_lt_one (r / r') (by linarith [div_pos hr_pos hr'_pos])
          ((div_lt_one hr'_pos).mpr hr_r')).comp tendsto_inv_nhdsGT_zero)
    rw [mul_zero] at hbase
    filter_upwards [self_mem_nhdsWithin, hbase.eventually (gt_mem_nhds hδ)] with ε hε hbound z hz
    have hε' : 0 < ε := hε
    have hunnorm_le : (unnormMollifier d ε).toTorus z ≤ r ^ ε⁻¹ := by
      simp only [unnormMollifier_toTorus_eq_rpow, hε', ↓reduceIte]
      exact Real.rpow_le_rpow (torusSmoothPeak_toTorus_pos d z).le ((hmax hz).trans hm_r.le)
        (inv_nonneg.mpr hε'.le)
    have hmass_ge : (torusMeasure d).real U * r' ^ ε⁻¹ ≤ unnormMollifierMass d ε := by
      have h_int : Integrable (unnormMollifier d ε).toTorus (torusMeasure d) :=
        ((unnormMollifier d ε).toTorus_memLp_top.mono_exponent le_top).integrable le_rfl
      have hconst_le : ∫ _ in U, r' ^ ε⁻¹ ∂torusMeasure d ≤
          ∫ a in U, (unnormMollifier d ε).toTorus a ∂torusMeasure d := by
        refine setIntegral_mono_on integrableOn_const h_int.integrableOn hU_open.measurableSet
          fun a ha => ?_
        simp only [unnormMollifier_toTorus_eq_rpow, hε', ↓reduceIte]
        exact Real.rpow_le_rpow hr'_pos.le (le_of_lt ha) (inv_nonneg.mpr hε'.le)
      rw [setIntegral_const, smul_eq_mul] at hconst_le
      exact hconst_le.trans (setIntegral_le_integral h_int
        (Eventually.of_forall fun a => (unnormMollifier_pos d ε a).le))
    have hmoll_le :
        (torusMollifier d ε).toTorus z ≤ ((torusMeasure d).real U)⁻¹ * (r / r') ^ ε⁻¹ := by
      have hdenom_pos : 0 < (torusMeasure d).real U * r' ^ ε⁻¹ :=
        mul_pos hU_pos (Real.rpow_pos_of_pos hr'_pos _)
      change (unnormMollifierMass d ε)⁻¹ * (unnormMollifier d ε).toTorus z ≤ _
      calc
        (unnormMollifierMass d ε)⁻¹ * (unnormMollifier d ε).toTorus z ≤
            ((torusMeasure d).real U * r' ^ ε⁻¹)⁻¹ * r ^ ε⁻¹ :=
          mul_le_mul (inv_anti₀ hdenom_pos hmass_ge) hunnorm_le
            (unnormMollifier_pos d ε z).le (inv_nonneg.mpr hdenom_pos.le)
        _ = ((torusMeasure d).real U)⁻¹ * (r / r') ^ ε⁻¹ := by
          rw [mul_inv, mul_assoc, mul_comm (r' ^ ε⁻¹)⁻¹, ← div_eq_mul_inv,
            Real.div_rpow hr_pos.le hr'_pos.le]
    rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (torusMollifier_nonneg d ε z)]
    exact hmoll_le.trans_lt hbound
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Eventually.of_forall fun _ _ hz => hz.elim

/-- For any `1 ≤ p ≤ ∞` and any `ε : ℝ`, `‖torusMollifier d ε ⋆ u‖_p ≤ ‖u‖_p`. -/
theorem norm_mollify_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ε : ℝ)
    (u : Lp ℝ p (torusMeasure d)) :
    ‖smoothConvolutionLp p (torusMollifier d ε) u‖ ≤ ‖u‖ :=
  norm_smoothConvolutionLp_le (torusMollifier d ε) (torusMollifier_nonneg d ε)
    (integral_torusMollifier d ε) u

/-! ### `L^p` convergence (`p < ∞`) and uniform convergence for continuous functions -/

/-- General approximate-identity convergence in `L^p(𝕋ᵈ)` (`1 ≤ p < ∞`) for smooth periodic
kernels. -/
theorem tendsto_smoothConvolution_Lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ι : Type*} {l : Filter ι} {κ : ι → SmoothPeriodic d}
    (hn : ∀ᶠ i in l, ∀ z, 0 ≤ (κ i).toTorus z)
    (hi : ∀ i, ∫ z, (κ i).toTorus z ∂torusMeasure d = 1)
    (hl : ∀ s : Set (UnitAddTorus (Fin d)), IsOpen s → 0 ∈ s →
      TendstoUniformlyOn (fun i => (κ i).toTorus) 0 l sᶜ)
    (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun i => smoothConvolutionLp p (κ i) u) l (𝓝 u) := by
  have heq : (fun i => smoothConvolutionLp p (κ i) u) = fun i => torusAverage (κ i).toTorus u :=
    funext fun i => smoothConvolutionLp_eq_torusAverage hp (κ i) u
  rw [heq]
  exact torusAverage_tendsto hp (fun i => continuous_toTorus (κ i)) hn hi hl u

/-- For every `1 ≤ p < ∞` and `u : L^p(𝕋ᵈ)`, canonical mollifiers satisfy
`torusMollifier d ε ⋆ u → u` in `L^p` as `ε → 0⁺`. -/
theorem tendsto_mollify_Lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun ε => smoothConvolutionLp p (torusMollifier d ε) u) (𝓝[>] 0) (𝓝 u) :=
  tendsto_smoothConvolution_Lp hp (Eventually.of_forall fun ε => torusMollifier_nonneg d ε)
    (integral_torusMollifier d) (tendstoUniformlyOn_torusMollifier_compl d) u

/-- Uniform convergence `κ i ⋆ u → u` on `UnitAddTorus (Fin d)` whenever `u` is continuous on the
torus (for any `1 ≤ p ≤ ∞` `Lp` representative of `u`). -/
theorem tendstoUniformly_smoothConvolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} {κ : ι → SmoothPeriodic d}
    (hn : ∀ᶠ i in l, ∀ z, 0 ≤ (κ i).toTorus z)
    (hi : ∀ᶠ i in l, ∫ z, (κ i).toTorus z ∂torusMeasure d = 1)
    (hl : ∀ s : Set (UnitAddTorus (Fin d)), IsOpen s → 0 ∈ s →
      TendstoUniformlyOn (fun i => (κ i).toTorus) 0 l sᶜ)
    {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u)
    (uLp : Lp ℝ p (torusMeasure d)) (huLp : (uLp : _ → ℝ) =ᵐ[torusMeasure d] u) :
    TendstoUniformly (fun i => (smoothConvolution (κ i) uLp).toTorus) u l := by
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have huc : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous hu
  have hmem : {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) |
      dist (u p.1) (u p.2) < η / 2} ∈ uniformity (UnitAddTorus (Fin d)) :=
    huc (Metric.dist_mem_uniformity (half_pos hη))
  rw [uniformity_eq_comap_nhds_zero (UnitAddTorus (Fin d)), mem_comap] at hmem
  obtain ⟨t, ht, hsub⟩ := hmem
  obtain ⟨s, hs_sub, hs_open, h0s⟩ := mem_nhds_iff.mp ht
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 (mem_univ 0))
  let C : ℝ := 2 * M + 1
  have hC : 0 < C := by positivity
  have htail := (Metric.tendstoUniformlyOn_iff.mp (hl s hs_open h0s)) (η / (3 * C))
    (div_pos hη (by positivity))
  filter_upwards [hn, hi, htail] with i hni hii hti
  intro z
  have hκ_int : Integrable (κ i).toTorus (torusMeasure d) :=
    ((κ i).toTorus_memLp_top.mono_exponent le_top).integrable le_rfl
  have hint1 : Integrable (fun y => (κ i).toTorus y * u (z - y)) (torusMeasure d) :=
    (hκ_int.bdd_mul (hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => hM (z - y) (mem_univ _))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have hint2 : Integrable (fun y => (κ i).toTorus y * u z) (torusMeasure d) :=
    hκ_int.mul_const (u z)
  have hint_diff : Integrable (fun y => (κ i).toTorus y * (u (z - y) - u z)) (torusMeasure d) :=
    (hint1.sub hint2).congr (Eventually.of_forall fun y => (mul_sub _ _ _).symm)
  have hdiff : (smoothConvolution (κ i) uLp).toTorus z - u z =
      ∫ y, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d := by
    have hu_eq : ∫ y, (κ i).toTorus y * u z ∂torusMeasure d = u z := by
      rw [integral_mul_const, hii, one_mul]
    calc
      (smoothConvolution (κ i) uLp).toTorus z - u z =
          (∫ y, (κ i).toTorus y * u (z - y) ∂torusMeasure d) -
            ∫ y, (κ i).toTorus y * u z ∂torusMeasure d := by
        rw [smoothConvolution_toTorus_eq_integral (κ i) uLp huLp z, hu_eq]
      _ = ∫ y, ((κ i).toTorus y * u (z - y) - (κ i).toTorus y * u z) ∂torusMeasure d :=
        (integral_sub hint1 hint2).symm
      _ = ∫ y, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d :=
        integral_congr_ae (Eventually.of_forall fun y => (mul_sub _ _ _).symm)
  have hsplit := integral_add_compl hs_open.measurableSet hint_diff
  have hs_abs : ‖∫ y in s, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ ≤ η / 2 := by
    have hnorm_le : ‖∫ y in s, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ ≤
        ∫ y in s, (κ i).toTorus y * (η / 2) ∂torusMeasure d := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        hint_diff.integrableOn.norm (hκ_int.mul_const _).integrableOn hs_open.measurableSet
        fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hni y), ← Real.dist_eq]
      have hz_mem : ((z - y, z) : UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) ∈
          (fun x => x.2 - x.1) ⁻¹' t := by
        change z - (z - y) ∈ t
        rw [show z - (z - y) = y by abel]
        exact hs_sub hy
      exact mul_le_mul_of_nonneg_left (hsub hz_mem).le (hni y)
    have hs_mass_le : ∫ y in s, (κ i).toTorus y ∂torusMeasure d ≤ 1 :=
      (setIntegral_le_integral hκ_int (Eventually.of_forall hni)).trans hii.le
    calc
      ‖∫ y in s, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ ≤
          (∫ y in s, (κ i).toTorus y ∂torusMeasure d) * (η / 2) := by
        simpa [integral_mul_const] using hnorm_le
      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hs_mass_le (by positivity)
      _ = η / 2 := one_mul _
  have hsc_abs : ‖∫ y in sᶜ, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ < η / 2 := by
    have hnorm_le : ‖∫ y in sᶜ, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ ≤
        ∫ y in sᶜ, (κ i).toTorus y * C ∂torusMeasure d := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        hint_diff.integrableOn.norm (hκ_int.mul_const C).integrableOn
        hs_open.measurableSet.compl fun y _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hni y)]
      refine mul_le_mul_of_nonneg_left ?_ (hni y)
      calc
        |u (z - y) - u z| ≤ |u (z - y)| + |u z| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM _ (mem_univ _)) (hM _ (mem_univ _))
        _ ≤ C := by dsimp [C]; linarith
    have htail_int : ∫ y in sᶜ, (κ i).toTorus y ∂torusMeasure d < η / (2 * C) := by
      have hb : ∀ y ∈ sᶜ, (κ i).toTorus y ≤ η / (3 * C) := fun y hy => by
        have hd := hti y hy
        rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hni y)] at hd
        exact hd.le
      have hsc_le : (torusMeasure d).real sᶜ ≤ 1 := by
        simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (subset_univ sᶜ)).trans_eq measure_univ)
      calc
        ∫ y in sᶜ, (κ i).toTorus y ∂torusMeasure d ≤
            ∫ _ in sᶜ, (η / (3 * C)) ∂torusMeasure d :=
          setIntegral_mono_on hκ_int.integrableOn integrableOn_const hs_open.measurableSet.compl hb
        _ = (torusMeasure d).real sᶜ * (η / (3 * C)) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ η / (3 * C) := by nlinarith [div_pos hη (by positivity : (0 : ℝ) < 3 * C)]
        _ < η / (2 * C) := div_lt_div_of_pos_left hη (by positivity) (by linarith)
    calc
      ‖∫ y in sᶜ, (κ i).toTorus y * (u (z - y) - u z) ∂torusMeasure d‖ ≤
          (∫ y in sᶜ, (κ i).toTorus y ∂torusMeasure d) * C := by
        simpa [integral_mul_const] using hnorm_le
      _ < (η / (2 * C)) * C := mul_lt_mul_of_pos_right htail_int hC
      _ = η / 2 := by field_simp
  rw [dist_comm, Real.dist_eq, hdiff, ← hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hs_abs hsc_abs).trans_eq (add_halves η))

/-- Uniform convergence `κ i ⋆ u → u` lifted to `EuclideanSpace ℝ (Fin d)` whenever `u` is
continuous on `UnitAddTorus (Fin d)`. -/
theorem tendstoUniformly_smoothConvolution_lift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} {κ : ι → SmoothPeriodic d}
    (hn : ∀ᶠ i in l, ∀ z, 0 ≤ (κ i).toTorus z)
    (hi : ∀ᶠ i in l, ∫ z, (κ i).toTorus z ∂torusMeasure d = 1)
    (hl : ∀ s : Set (UnitAddTorus (Fin d)), IsOpen s → 0 ∈ s →
      TendstoUniformlyOn (fun i => (κ i).toTorus) 0 l sᶜ)
    {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u)
    (uLp : Lp ℝ p (torusMeasure d)) (huLp : (uLp : _ → ℝ) =ᵐ[torusMeasure d] u) :
    TendstoUniformly (fun i x => smoothConvolution (κ i) uLp x)
      (fun x => u (torusQuotient d x)) l := by
  have ht := tendstoUniformly_smoothConvolution hn hi hl hu uLp huLp
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro δ hδ
  filter_upwards [ht δ hδ] with i hi x
  rw [← (smoothConvolution (κ i) uLp).toTorus_lift]
  exact hi (torusQuotient d x)

/-- Canonical mollifiers converge uniformly to any continuous function on `UnitAddTorus (Fin d)`
as `ε → 0⁺`. -/
theorem tendstoUniformly_mollify {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u)
    (uLp : Lp ℝ p (torusMeasure d)) (huLp : (uLp : _ → ℝ) =ᵐ[torusMeasure d] u) :
    TendstoUniformly (fun ε => (smoothConvolution (torusMollifier d ε) uLp).toTorus) u
      (𝓝[>] 0) :=
  tendstoUniformly_smoothConvolution (Eventually.of_forall fun ε => torusMollifier_nonneg d ε)
    (Eventually.of_forall fun ε => integral_torusMollifier d ε)
    (tendstoUniformlyOn_torusMollifier_compl d) hu uLp huLp

/-- Canonical mollifiers converge uniformly to any continuous periodic function lifted from the
torus as `ε → 0⁺`. -/
theorem tendstoUniformly_mollify_lift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u)
    (uLp : Lp ℝ p (torusMeasure d)) (huLp : (uLp : _ → ℝ) =ᵐ[torusMeasure d] u) :
    TendstoUniformly (fun ε x => smoothConvolution (torusMollifier d ε) uLp x)
      (fun x => u (torusQuotient d x)) (𝓝[>] 0) :=
  tendstoUniformly_smoothConvolution_lift (Eventually.of_forall fun ε => torusMollifier_nonneg d ε)
    (Eventually.of_forall fun ε => integral_torusMollifier d ε)
    (tendstoUniformlyOn_torusMollifier_compl d) hu uLp huLp

private theorem continuous_memLp_top_torus {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : Continuous u) : MemLp u ⊤ (torusMeasure d) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable M (Eventually.of_forall fun z => hM z (mem_univ z))

/-- Canonical mollifiers converge uniformly to any continuous function
`u : C(UnitAddTorus (Fin d), ℝ)` packaged into `Lp ℝ p (torusMeasure d)` via its canonical `MemLp`.
-/
theorem tendstoUniformly_mollify_continuousMap {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : C(UnitAddTorus (Fin d), ℝ)) :
    TendstoUniformly
      (fun ε => (smoothConvolution (torusMollifier d ε)
        (((continuous_memLp_top_torus u.continuous).mono_exponent
          (le_top : p ≤ ⊤)).toLp u)).toTorus)
      u (𝓝[>] 0) :=
  tendstoUniformly_mollify u.continuous
    (((continuous_memLp_top_torus u.continuous).mono_exponent (le_top : p ≤ ⊤)).toLp u)
    (MemLp.coeFn_toLp ((continuous_memLp_top_torus u.continuous).mono_exponent (le_top : p ≤ ⊤)))

/-! ### Commutation with weak gradient, weak Hessian, and distributional Laplacian -/

private def smoothReflect {d : ℕ} (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := φ (-x)
  smooth := φ.smooth.comp contDiff_neg
  periodic k x := by
    dsimp only
    rw [show -(x + WithLp.toLp 2 (fun i => (k i : ℝ))) =
        (-x) + WithLp.toLp 2 (fun i => ((-k i : ℤ) : ℝ)) by
      ext i; simp [add_comm]]
    exact φ.periodic (-k) (-x)

private theorem smoothReflect_toTorus {d : ℕ} (φ : SmoothPeriodic d)
    (z : UnitAddTorus (Fin d)) :
    (smoothReflect φ).toTorus z = φ.toTorus (-z) := by
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  have hneg : -(torusQuotient d x) = torusQuotient d (-x) := by funext i; simp [torusQuotient]
  rw [(smoothReflect φ).toTorus_lift, hneg, φ.toTorus_lift]
  rfl

/-- Commutation of mollification with the weak gradient pointwise on `UnitAddTorus (Fin d)` for
every `u ∈ W^{1,p}(𝕋ᵈ)` and every `1 ≤ p ≤ ∞`. -/
theorem derivToTorus_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : Torus.W1p d p) (i : Fin d) (z : UnitAddTorus (Fin d)) :
    (smoothConvolution ρ (Torus.value u)).derivToTorus i z =
      (smoothConvolution ρ (Torus.gradient i u)).toTorus z := by
  let u₁ : Torus.W1p d 1 := TorusW2p.monoExponentW1p (Fact.out : 1 ≤ p) u
  have hv_ae : (Torus.value u₁ : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u :=
    TorusW2p.monoExponentLp_ae (Fact.out : 1 ≤ p) (Torus.value u)
  have hg_ae : (Torus.gradient i u₁ : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      Torus.gradient i u :=
    TorusW2p.monoExponentLp_ae (Fact.out : 1 ≤ p) (Torus.gradient i u)
  have hconv_eq : smoothConvolution ρ (Torus.value u₁) =
      smoothConvolution ρ (Torus.value u) :=
    smoothConvolution_ext_of_ae ρ hv_ae
  have hgrad1 := TorusDensity.gradient_ofSmooth_smoothConvolution ENNReal.one_ne_top ρ u₁ i
  have hae1 : (smoothConvolution ρ (Torus.value u)).derivToTorus i =ᵐ[torusMeasure d]
      (Torus.gradient i (Torus.ofSmooth 1 (smoothConvolution ρ (Torus.value u₁))) : _ → ℝ) := by
    have hgs := Torus.gradient_ofSmooth 1 (smoothConvolution ρ (Torus.value u₁)) i
    filter_upwards [hgs] with w hw
    exact (congrArg (fun φ : SmoothPeriodic d => φ.derivToTorus i w) hconv_eq.symm).trans hw.symm
  have hae2 : (Torus.gradient i (Torus.ofSmooth 1 (smoothConvolution ρ (Torus.value u₁))) :
      _ → ℝ) =ᵐ[torusMeasure d] (smoothConvolution ρ (Torus.gradient i u)).toTorus := by
    rw [hgrad1]
    filter_upwards [TorusDensity.torusAverage_ae_eq_smoothConvolution ENNReal.one_ne_top ρ
      (Torus.gradient i u₁)] with w hw
    rw [hw]
    exact smoothConvolution_toTorus_eq_of_ae ρ hg_ae w
  have hae := hae1.trans hae2
  have hc1 : Continuous ((smoothConvolution ρ (Torus.value u)).derivToTorus i) :=
    continuous_toTorus (TorusW2p.smoothPartialDeriv i (smoothConvolution ρ (Torus.value u)))
  have hc2 : Continuous (smoothConvolution ρ (Torus.gradient i u)).toTorus :=
    continuous_toTorus _
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := torusMeasure d) hc1 hc2).mp hae) z

/-- Commutation of mollification with the weak gradient pointwise on `EuclideanSpace ℝ (Fin d)`
for every `u ∈ W^{1,p}(𝕋ᵈ)` and every `1 ≤ p ≤ ∞`. -/
theorem partialDeriv_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : Torus.W1p d p) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (smoothConvolution ρ (Torus.value u)) x =
      smoothConvolution ρ (Torus.gradient i u) x := by
  have h := derivToTorus_smoothConvolution_eq ρ u i (torusQuotient d x)
  rwa [(smoothConvolution ρ (Torus.value u)).derivToTorus_lift,
    (smoothConvolution ρ (Torus.gradient i u)).toTorus_lift] at h

/-- Commutation of mollification with `Torus.gradient` in `Lp ℝ p (torusMeasure d)` for all
`1 ≤ p ≤ ∞`. -/
theorem gradient_ofSmooth_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : Torus.W1p d p) (i : Fin d) :
    Torus.gradient i (Torus.ofSmooth p (smoothConvolution ρ (Torus.value u))) =
      smoothConvolutionLp p ρ (Torus.gradient i u) := by
  apply Lp.ext
  have h1 := Torus.gradient_ofSmooth p (smoothConvolution ρ (Torus.value u)) i
  have h2 := smoothConvolutionLp_ae p ρ (Torus.gradient i u)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  exact derivToTorus_smoothConvolution_eq ρ u i z

/-- Commutation of mollification with `TorusW2p.gradient` in `Lp ℝ p (torusMeasure d)` for all
`1 ≤ p ≤ ∞`. -/
theorem gradient_ofSmooth_smoothConvolution_w2p_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) (i : Fin d) :
    TorusW2p.gradient i (TorusW2p.ofSmooth p (smoothConvolution ρ (TorusW2p.value u))) =
      smoothConvolutionLp p ρ (TorusW2p.gradient i u) := by
  apply Lp.ext
  filter_upwards [TorusW2p.gradient_ofSmooth p (smoothConvolution ρ (TorusW2p.value u)) i,
    smoothConvolutionLp_ae p ρ (TorusW2p.gradient i u)] with z hz1 hz2
  rw [hz1, hz2]
  exact derivToTorus_smoothConvolution_eq ρ (TorusW2p.toW1p u) i z

private theorem integral_smoothConvolution_mul {d : ℕ} (ρ φ : SmoothPeriodic d)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d)) :
    (∫ z, (smoothConvolution ρ ((memLp_one_iff_integrable.mpr hf).toLp f)).toTorus z *
        φ.toTorus z ∂torusMeasure d) =
      ∫ w, f w * (smoothConvolution (smoothReflect ρ)
        (Torus.value (Torus.ofSmooth 1 φ))).toTorus w ∂torusMeasure d := by
  let fLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hf).toLp f
  have hρ_int : Integrable ρ.toTorus (torusMeasure d) :=
    (ρ.toTorus_memLp_top.mono_exponent le_top).integrable le_rfl
  obtain ⟨Cφ, hCφ⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_toTorus φ).continuousOn
  obtain ⟨Cρ, hCρ⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_toTorus ρ).continuousOn
  have hφ_ae : (Torus.value (Torus.ofSmooth 1 φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      φ.toTorus := Torus.value_ofSmooth 1 φ
  have hf_ae : (fLp : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] f := MemLp.coeFn_toLp _
  have hint_conv : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ρ.toTorus p.2 * f (p.1 - p.2)) ((torusMeasure d).prod (torusMeasure d)) := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      hρ_int.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hF : Integrable (Function.uncurry fun z y : UnitAddTorus (Fin d) =>
      ρ.toTorus y * f (z - y) * φ.toTorus z) ((torusMeasure d).prod (torusMeasure d)) :=
    (hint_conv.bdd_mul ((continuous_toTorus φ).aestronglyMeasurable.comp_fst)
      (Eventually.of_forall fun p => hCφ p.1 (mem_univ _))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have hG_meas : AEStronglyMeasurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ρ.toTorus p.2 * φ.toTorus (p.1 + p.2)) ((torusMeasure d).prod (torusMeasure d)) :=
    (((continuous_toTorus ρ).comp continuous_snd).mul
      ((continuous_toTorus φ).comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
  have hG : Integrable (Function.uncurry fun w y : UnitAddTorus (Fin d) =>
      f w * (ρ.toTorus y * φ.toTorus (w + y))) ((torusMeasure d).prod (torusMeasure d)) := by
    have hf1 : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => f p.1)
        ((torusMeasure d).prod (torusMeasure d)) := by
      simpa using hf.mul_prod (integrable_const (1 : ℝ))
    exact (hf1.bdd_mul hG_meas (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCρ p.2 (mem_univ _)) (hCφ (p.1 + p.2) (mem_univ _))
        (abs_nonneg _) (le_trans (norm_nonneg _) (hCρ p.2 (mem_univ _))))).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  calc
    (∫ z, (smoothConvolution ρ fLp).toTorus z * φ.toTorus z ∂torusMeasure d) =
        ∫ z, ∫ y, ρ.toTorus y * f (z - y) * φ.toTorus z ∂torusMeasure d ∂torusMeasure d := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [smoothConvolution_toTorus_eq_integral ρ fLp hf_ae z, ← integral_mul_const]
    _ = ∫ y, ∫ z, ρ.toTorus y * f (z - y) * φ.toTorus z ∂torusMeasure d ∂torusMeasure d :=
      integral_integral_swap hF
    _ = ∫ y, ∫ w, f w * (ρ.toTorus y * φ.toTorus (w + y)) ∂torusMeasure d ∂torusMeasure d := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_add_right_eq_self (μ := torusMeasure d)
        (fun z => ρ.toTorus y * f (z - y) * φ.toTorus z) y]
      exact integral_congr_ae (Eventually.of_forall fun w => by
        dsimp only; simp only [add_sub_cancel_right]; ring)
    _ = ∫ w, ∫ y, f w * (ρ.toTorus y * φ.toTorus (w + y)) ∂torusMeasure d ∂torusMeasure d :=
      (integral_integral_swap hG).symm
    _ = ∫ w, f w * (smoothConvolution (smoothReflect ρ)
          (Torus.value (Torus.ofSmooth 1 φ))).toTorus w ∂torusMeasure d := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [integral_const_mul]
      refine congrArg (f w * ·) ?_
      rw [← integral_neg_eq_self (fun y => ρ.toTorus y * φ.toTorus (w + y)) (torusMeasure d),
        smoothConvolution_toTorus_eq_integral (smoothReflect ρ)
          (Torus.value (Torus.ofSmooth 1 φ)) hφ_ae w]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; simp [smoothReflect_toTorus, sub_eq_add_neg])

private theorem toTorus_eq_of_integral_test {d : ℕ} (a b : SmoothPeriodic d)
    (h : ∀ φ : SmoothPeriodic d,
      (∫ z, a.toTorus z * φ.toTorus z ∂torusMeasure d) =
        ∫ z, b.toTorus z * φ.toTorus z ∂torusMeasure d) :
    a.toTorus = b.toTorus :=
  (Continuous.ae_eq_iff_eq (μ := torusMeasure d) (continuous_toTorus a)
    (continuous_toTorus b)).mp (TorusW2p.ae_eq_of_forall_integral_smoothPeriodic_eq
      ((a.toTorus_memLp_top.mono_exponent le_top).integrable le_rfl)
      ((b.toTorus_memLp_top.mono_exponent le_top).integrable le_rfl) h)

/-- Commutation of mollification with `HasWeakDeriv` for arbitrary integrable torus functions. -/
theorem partialDeriv_smoothConvolution_of_hasWeakDeriv {d : ℕ} (ρ : SmoothPeriodic d)
    {u g : UnitAddTorus (Fin d) → ℝ} {i : Fin d} (hw : HasWeakDeriv i u g)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (smoothConvolution ρ ((memLp_one_iff_integrable.mpr hw.1).toLp u)) x =
      smoothConvolution ρ ((memLp_one_iff_integrable.mpr hw.2.1).toLp g) x := by
  let uLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hw.1).toLp u
  let gLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hw.2.1).toLp g
  have htorus : (TorusW2p.smoothPartialDeriv i (smoothConvolution ρ uLp)).toTorus =
      (smoothConvolution ρ gLp).toTorus := by
    refine toTorus_eq_of_integral_test _ _ fun φ => ?_
    have hibp := (TorusW2p.hasWeakDeriv_gradient
      (TorusW2p.ofSmooth 1 (smoothConvolution ρ uLp)) i).integral_eq φ
    have hibp' :
        (∫ z, (TorusW2p.smoothPartialDeriv i (smoothConvolution ρ uLp)).toTorus z *
            φ.toTorus z ∂torusMeasure d) =
          -∫ z, (smoothConvolution ρ uLp).toTorus z *
            (TorusW2p.smoothPartialDeriv i φ).toTorus z ∂torusMeasure d := by
      have hL := integral_congr_ae
        ((TorusW2p.gradient_ofSmooth 1 (smoothConvolution ρ uLp) i).mul (ae_eq_refl φ.toTorus))
      have hR := integral_congr_ae
        ((TorusW2p.value_ofSmooth 1 (smoothConvolution ρ uLp)).mul (ae_eq_refl (φ.derivToTorus i)))
      exact hL.symm.trans (hibp.trans (congrArg Neg.neg hR))
    have hψ : smoothConvolution (smoothReflect ρ)
        (Torus.value (Torus.ofSmooth 1 (TorusW2p.smoothPartialDeriv i φ))) =
        TorusW2p.smoothPartialDeriv i
          (smoothConvolution (smoothReflect ρ) (Torus.value (Torus.ofSmooth 1 φ))) := by
      have hgrad_ae :
          (Torus.gradient i (Torus.ofSmooth 1 φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
            (TorusW2p.smoothPartialDeriv i φ).toTorus := Torus.gradient_ofSmooth 1 φ i
      rw [smoothConvolution_ext_of_ae (smoothReflect ρ)
        ((Torus.value_ofSmooth 1 (TorusW2p.smoothPartialDeriv i φ)).trans hgrad_ae.symm)]
      exact smoothPartialDeriv_eq_of_pointwise _ _ fun y =>
        (partialDeriv_smoothConvolution_eq (smoothReflect ρ) (Torus.ofSmooth 1 φ) i y).symm
    rw [hibp', integral_smoothConvolution_mul ρ (TorusW2p.smoothPartialDeriv i φ) hw.1, hψ]
    have hw_test := hw.integral_eq
      (smoothConvolution (smoothReflect ρ) (Torus.value (Torus.ofSmooth 1 φ)))
    change -(∫ w, u w * (smoothConvolution (smoothReflect ρ)
        (Torus.value (Torus.ofSmooth 1 φ))).derivToTorus i w ∂torusMeasure d) = _
    rw [← hw_test]
    exact (integral_smoothConvolution_mul ρ φ hw.2.1).symm
  have hx := congrFun htorus (torusQuotient d x)
  rwa [SmoothPeriodic.toTorus_lift, (smoothConvolution ρ gLp).toTorus_lift] at hx

/-- Commutation of mollification with the weak Hessian pointwise on `EuclideanSpace ℝ (Fin d)` for
every `u ∈ W^{2,p}(𝕋ᵈ)` and every `1 ≤ p ≤ ∞`. -/
theorem secondDeriv_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (TorusW2p.smoothPartialDeriv j (smoothConvolution ρ (TorusW2p.value u))) x =
      smoothConvolution ρ (TorusW2p.hessian i j u) x := by
  have hfirst : TorusW2p.smoothPartialDeriv j (smoothConvolution ρ (TorusW2p.value u)) =
      smoothConvolution ρ (TorusW2p.gradient j u) :=
    smoothPartialDeriv_eq_of_pointwise _ _ fun y =>
      partialDeriv_smoothConvolution_eq ρ (TorusW2p.toW1p u) j y
  rw [hfirst, ← TorusW2p.gradW1p_value u j]
  exact partialDeriv_smoothConvolution_eq ρ (TorusW2p.gradW1p j u) i x

/-- Commutation of mollification with the weak Hessian pointwise on `UnitAddTorus (Fin d)` for
every `u ∈ W^{2,p}(𝕋ᵈ)` and every `1 ≤ p ≤ ∞`. -/
theorem secondDerivToTorus_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) (i j : Fin d) (z : UnitAddTorus (Fin d)) :
    TorusW2p.smoothSecondDerivToTorus i j (smoothConvolution ρ (TorusW2p.value u)) z =
      (smoothConvolution ρ (TorusW2p.hessian i j u)).toTorus z := by
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  rw [TorusW2p.smoothSecondDerivToTorus, SmoothPeriodic.derivToTorus_lift,
    (smoothConvolution ρ (TorusW2p.hessian i j u)).toTorus_lift]
  exact secondDeriv_smoothConvolution_eq ρ u i j x

/-- Commutation of mollification with `TorusW2p.hessian` in `Lp ℝ p (torusMeasure d)` for all
`1 ≤ p ≤ ∞`. -/
theorem hessian_ofSmooth_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) (i j : Fin d) :
    TorusW2p.hessian i j (TorusW2p.ofSmooth p (smoothConvolution ρ (TorusW2p.value u))) =
      smoothConvolutionLp p ρ (TorusW2p.hessian i j u) := by
  apply Lp.ext
  have h1 := TorusW2p.hessian_ofSmooth p (smoothConvolution ρ (TorusW2p.value u)) i j
  have h2 := smoothConvolutionLp_ae p ρ (TorusW2p.hessian i j u)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  exact secondDerivToTorus_smoothConvolution_eq ρ u i j z

/-- Commutation of mollification with the weak Laplacian of `u ∈ W^{2,p}(𝕋ᵈ)` (`1 ≤ p ≤ ∞`),
pointwise on `EuclideanSpace ℝ (Fin d)`. -/
theorem laplacian_smoothConvolution_w2p_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) (x : EuclideanSpace ℝ (Fin d)) :
    TorusW2p.smoothLaplacian (smoothConvolution ρ (TorusW2p.value u)) x =
      smoothConvolution ρ (TorusW2p.laplacian u) x := by
  have hsum_ae : (TorusW2p.laplacian u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      ∑ i : Fin d, (TorusW2p.hessian i i u : UnitAddTorus (Fin d) → ℝ) := by
    rw [show TorusW2p.laplacian u = ∑ i : Fin d, TorusW2p.hessian i i u from sum_apply _ _ _]
    exact Lp.coeFn_finsetSum Finset.univ fun i => TorusW2p.hessian i i u
  have hrhs : smoothConvolution ρ (TorusW2p.laplacian u) x =
      ∑ i : Fin d, smoothConvolution ρ (TorusW2p.hessian i i u) x := by
    change (∫ y, ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y)
        (TorusW2p.laplacian u (torusQuotient d x - y)) ∂torusMeasure d) =
      ∑ i : Fin d, ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y)
        (TorusW2p.hessian i i u (torusQuotient d x - y)) ∂torusMeasure d
    have hsub := (Measure.measurePreserving_sub_left (torusMeasure d)
      (torusQuotient d x)).quasiMeasurePreserving.ae hsum_ae
    have heq : (∫ y, ContinuousLinearMap.lsmul ℝ ℝ (ρ.toTorus y)
        (TorusW2p.laplacian u (torusQuotient d x - y)) ∂torusMeasure d) =
      ∫ y, ∑ i : Fin d, ρ.toTorus y * TorusW2p.hessian i i u (torusQuotient d x - y)
        ∂torusMeasure d :=
      integral_congr_ae (hsub.mono fun y hy => by
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hy, Finset.sum_apply,
          Finset.mul_sum])
    rw [heq, integral_finsetSum Finset.univ fun i _ => ?_]
    · rfl
    · simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (continuous_convolution (continuous_toTorus ρ) (TorusW2p.hessian i i u)).1
          (torusQuotient d x)
  change (∑ i : Fin d, partialDeriv i
    (TorusW2p.smoothPartialDeriv i (smoothConvolution ρ (TorusW2p.value u))) x) = _
  rw [hrhs]
  exact Finset.sum_congr rfl fun i _ => secondDeriv_smoothConvolution_eq ρ u i i x

/-- Commutation of mollification with `TorusW2p.laplacian` in `Lp ℝ p (torusMeasure d)` for all
`1 ≤ p ≤ ∞`. -/
theorem laplacian_ofSmooth_smoothConvolution_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (u : TorusW2p.W2p d p) :
    TorusW2p.laplacian (TorusW2p.ofSmooth p (smoothConvolution ρ (TorusW2p.value u))) =
      smoothConvolutionLp p ρ (TorusW2p.laplacian u) := by
  apply Lp.ext
  have h1 := TorusW2p.laplacian_ofSmooth p (smoothConvolution ρ (TorusW2p.value u))
  have h2 := smoothConvolutionLp_ae p ρ (TorusW2p.laplacian u)
  filter_upwards [h1, h2] with z hz1 hz2
  obtain ⟨x, rfl⟩ := (torusQuotient_isOpenQuotientMap d).surjective z
  rw [hz1, hz2, TorusW2p.smoothLaplacianToTorus, SmoothPeriodic.toTorus_lift,
    SmoothPeriodic.toTorus_lift]
  exact laplacian_smoothConvolution_w2p_eq ρ u x

/-- Commutation of mollification with the distributional Laplacian (`HasWeakLaplacian`) for any
integrable torus functions satisfying `∫ u Δφ = ∫ g φ`, pointwise on `UnitAddTorus (Fin d)`. -/
theorem smoothLaplacianToTorus_smoothConvolution_of_hasWeakLaplacian {d : ℕ} (ρ : SmoothPeriodic d)
    {u g : UnitAddTorus (Fin d) → ℝ} (hw : TorusW2p.HasWeakLaplacian u g)
    (z : UnitAddTorus (Fin d)) :
    TorusW2p.smoothLaplacianToTorus
        (smoothConvolution ρ ((memLp_one_iff_integrable.mpr hw.1).toLp u)) z =
      (smoothConvolution ρ ((memLp_one_iff_integrable.mpr hw.2.1).toLp g)).toTorus z := by
  let uLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hw.1).toLp u
  let gLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hw.2.1).toLp g
  refine congrFun (toTorus_eq_of_integral_test
    (TorusW2p.smoothLaplacian (smoothConvolution ρ uLp)) (smoothConvolution ρ gLp) fun φ => ?_) z
  have hibp := TorusW2p.integral_value_mul_laplacian_eq
    (TorusW2p.ofSmooth 1 (smoothConvolution ρ uLp)) φ
  have hibp' :
      (∫ w, (TorusW2p.smoothLaplacian (smoothConvolution ρ uLp)).toTorus w *
          φ.toTorus w ∂torusMeasure d) =
        ∫ w, (smoothConvolution ρ uLp).toTorus w *
          (TorusW2p.smoothLaplacian φ).toTorus w ∂torusMeasure d := by
    have hL := integral_congr_ae
      ((TorusW2p.laplacian_ofSmooth 1 (smoothConvolution ρ uLp)).mul (ae_eq_refl φ.toTorus))
    have hR := integral_congr_ae ((TorusW2p.value_ofSmooth 1 (smoothConvolution ρ uLp)).mul
      (ae_eq_refl (TorusW2p.smoothLaplacianToTorus φ)))
    exact hL.symm.trans (hibp.symm.trans hR)
  have hψ : smoothConvolution (smoothReflect ρ)
      (Torus.value (Torus.ofSmooth 1 (TorusW2p.smoothLaplacian φ))) =
      TorusW2p.smoothLaplacian
        (smoothConvolution (smoothReflect ρ) (Torus.value (Torus.ofSmooth 1 φ))) := by
    rw [smoothConvolution_ext_of_ae (smoothReflect ρ)
      ((Torus.value_ofSmooth 1 (TorusW2p.smoothLaplacian φ)).trans
        (TorusW2p.laplacian_ofSmooth 1 φ).symm),
      smoothConvolution_ext_of_ae (smoothReflect ρ)
        ((Torus.value_ofSmooth 1 φ).trans (TorusW2p.value_ofSmooth 1 φ).symm)]
    exact smoothPartialDeriv_eq_of_pointwise _ _ fun y =>
      (laplacian_smoothConvolution_w2p_eq (smoothReflect ρ) (TorusW2p.ofSmooth 1 φ) y).symm
  rw [hibp', integral_smoothConvolution_mul ρ (TorusW2p.smoothLaplacian φ) hw.1, hψ]
  change (∫ w, u w * TorusW2p.smoothLaplacianToTorus (smoothConvolution (smoothReflect ρ)
    (Torus.value (Torus.ofSmooth 1 φ))) w ∂torusMeasure d) = _
  rw [hw.2.2 (smoothConvolution (smoothReflect ρ) (Torus.value (Torus.ofSmooth 1 φ)))]
  exact (integral_smoothConvolution_mul ρ φ hw.2.1).symm

/-- Commutation of mollification with the distributional Laplacian (`HasWeakLaplacian`) for any
`u, g : Lp ℝ p (torusMeasure d)` (`1 ≤ p ≤ ∞`) satisfying `∫ u Δφ = ∫ g φ`, pointwise on
`EuclideanSpace ℝ (Fin d)`. -/
theorem smoothLaplacian_smoothConvolution_of_hasWeakLaplacian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) {u g : Lp ℝ p (torusMeasure d)}
    (hw : TorusW2p.HasWeakLaplacian u g) (x : EuclideanSpace ℝ (Fin d)) :
    TorusW2p.smoothLaplacian (smoothConvolution ρ u) x = smoothConvolution ρ g x := by
  let gLp : Lp ℝ 1 (torusMeasure d) := (memLp_one_iff_integrable.mpr hw.2.1).toLp g
  rw [smoothConvolution_ext_of_ae ρ (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hw.1)).symm,
    smoothConvolution_ext_of_ae ρ (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hw.2.1)).symm]
  have h := smoothLaplacianToTorus_smoothConvolution_of_hasWeakLaplacian ρ hw (torusQuotient d x)
  rwa [TorusW2p.smoothLaplacianToTorus, SmoothPeriodic.toTorus_lift,
    (smoothConvolution ρ gLp).toTorus_lift] at h

/-- `W^{1,p}` norm bound for mollification of a `W^{1,p}(𝕋ᵈ)` element (`1 ≤ p ≤ ∞`). -/
theorem norm_ofSmooth_smoothConvolution_W1p_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (hn : ∀ z, 0 ≤ ρ.toTorus z)
    (hi : ∫ z, ρ.toTorus z ∂torusMeasure d = 1) (u : Torus.W1p d p) :
    ‖Torus.ofSmooth p (smoothConvolution ρ (Torus.value u))‖ ≤ ‖u‖ := by
  rw [Torus.norm_eq]
  refine max_le (by rw [← smoothConvolutionLp_eq_value_ofSmooth]; exact
      (norm_smoothConvolutionLp_le ρ hn hi (Torus.value u)).trans (Torus.norm_value_le u))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => by
      rw [gradient_ofSmooth_smoothConvolution_eq]
      exact (norm_smoothConvolutionLp_le ρ hn hi (Torus.gradient i u)).trans
        (Torus.norm_gradient_le u i))

/-- `W^{2,p}` norm bound for mollification of a `W^{2,p}(𝕋ᵈ)` element (`1 ≤ p ≤ ∞`). -/
theorem norm_ofSmooth_smoothConvolution_W2p_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : SmoothPeriodic d) (hn : ∀ z, 0 ≤ ρ.toTorus z)
    (hi : ∫ z, ρ.toTorus z ∂torusMeasure d = 1) (u : TorusW2p.W2p d p) :
    ‖TorusW2p.ofSmooth p (smoothConvolution ρ (TorusW2p.value u))‖ ≤ ‖u‖ := by
  rw [TorusW2p.norm_eq]
  refine max_le (max_le
    (by rw [← smoothConvolutionLp_eq_value_ofSmooth_w2p]; exact
      (norm_smoothConvolutionLp_le ρ hn hi (TorusW2p.value u)).trans (TorusW2p.norm_value_le u))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => by
      rw [gradient_ofSmooth_smoothConvolution_w2p_eq]
      exact (norm_smoothConvolutionLp_le ρ hn hi (TorusW2p.gradient i u)).trans
        (TorusW2p.norm_gradient_le u i)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => by
        rw [hessian_ofSmooth_smoothConvolution_eq]
        exact (norm_smoothConvolutionLp_le ρ hn hi (TorusW2p.hessian i j u)).trans
          (TorusW2p.norm_hessian_le u i j))

/-- Canonical mollifiers converge to every `u : Torus.W1p d p` in the `W^{1,p}` norm for
`1 ≤ p < ∞`. -/
theorem tendsto_mollify_W1p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    Tendsto (fun ε => Torus.ofSmooth p (smoothConvolution (torusMollifier d ε) (Torus.value u)))
      (𝓝[>] 0) (𝓝 u) := by
  rw [tendsto_subtype_rng]
  exact ((tendsto_mollify_Lp hp (Torus.value u)).congr fun ε =>
      smoothConvolutionLp_eq_value_ofSmooth p _ _).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => (tendsto_mollify_Lp hp (Torus.gradient i u)).congr fun ε =>
      (gradient_ofSmooth_smoothConvolution_eq _ u i).symm)

/-- Canonical mollifiers converge to every `u : TorusW2p.W2p d p` in the `W^{2,p}` norm for
`1 ≤ p < ∞`. -/
theorem tendsto_mollify_W2p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : TorusW2p.W2p d p) :
    Tendsto
      (fun ε => TorusW2p.ofSmooth p (smoothConvolution (torusMollifier d ε) (TorusW2p.value u)))
      (𝓝[>] 0) (𝓝 u) := by
  have h1eq (ε : ℝ) :
      Torus.ofSmooth p (smoothConvolution (torusMollifier d ε) (Torus.value (TorusW2p.toW1p u))) =
        (TorusW2p.ofSmooth p
          (smoothConvolution (torusMollifier d ε) (TorusW2p.value u))).val.1 :=
    Torus.value_injective
      (Lp.ext ((Torus.value_ofSmooth p _).trans (TorusW2p.value_ofSmooth p _).symm))
  have h2eq (j : Fin d) (ε : ℝ) :
      Torus.ofSmooth p
          (smoothConvolution (torusMollifier d ε) (Torus.value (TorusW2p.gradW1p j u))) =
        (TorusW2p.ofSmooth p
          (smoothConvolution (torusMollifier d ε) (TorusW2p.value u))).val.2 j := by
    apply Torus.value_injective
    change _ = Torus.value (TorusW2p.gradW1p j
      (TorusW2p.ofSmooth p (smoothConvolution (torusMollifier d ε) (TorusW2p.value u))))
    rw [TorusW2p.gradW1p_value, TorusW2p.gradW1p_value,
      gradient_ofSmooth_smoothConvolution_w2p_eq, ← smoothConvolutionLp_eq_value_ofSmooth]
  rw [tendsto_subtype_rng]
  exact ((tendsto_mollify_W1p hp (TorusW2p.toW1p u)).congr h1eq).prodMk_nhds
    (tendsto_pi_nhds.mpr fun j =>
      (tendsto_mollify_W1p hp (TorusW2p.gradW1p j u)).congr (h2eq j))

end

end AnalysisBase.Sobolev.TorusMollifier
