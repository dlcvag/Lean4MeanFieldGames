/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.ConvexNormal

/-!
# The trace inequality for `C¹` functions on a convex `C²` domain

Let `Ω` be a bounded convex `C²` domain (`C2Collar Ω δ U`), `μ` an additive Haar measure and
`σ = collarSurfaceMeasure Ω μ`.  Suppose `ball x₀ ρ ⊆ Ω` and `Ω ⊆ closedBall x₀ R`.

* `integral_abs_le_of_contDiff`: for every `φ : E → ℝ` of class `C¹`,
  `ρ ∫ |φ| dσ ≤ n ∫_Ω |φ| dμ + R ∫_Ω ‖Dφ‖ dμ`, where `n = dim E`.
* `exists_trace_constant`: a constant `C` with `∫ |φ| dσ ≤ C (∫_Ω |φ| + ∫_Ω ‖Dφ‖)`.

The proof applies the Gauss–Green formula `gaussGreen_vector` to the field
`F(x) = ψ_η(φ x) • (x - x₀)`, where `ψ_η(s) = √(s² + η²)` is a `C¹` approximation of `|·|`, and uses
`⟪x - x₀, ν⟫ ≥ ρ` on the frontier (`le_inner_sub_outerNormal`).
-/

open MeasureTheory Set Filter Topology Metric

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

/-- The smooth approximation `√(s² + η²)` of `|s|`. -/
def smoothAbs (η s : ℝ) : ℝ := Real.sqrt (s ^ 2 + η ^ 2)

theorem smoothAbs_pos {η : ℝ} (hη : 0 < η) (s : ℝ) : 0 < smoothAbs η s :=
  Real.sqrt_pos.2 (by positivity)

theorem abs_le_smoothAbs (η s : ℝ) : |s| ≤ smoothAbs η s := by
  unfold smoothAbs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])

theorem smoothAbs_le {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : smoothAbs η s ≤ |s| + η := by
  unfold smoothAbs
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs s, abs_nonneg s]

theorem contDiff_smoothAbs {η : ℝ} (hη : 0 < η) : ContDiff ℝ 1 (smoothAbs η) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun s => by
    change s ^ 2 + η ^ 2 ≠ 0
    positivity

theorem hasDerivAt_smoothAbs {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (smoothAbs η) (s / smoothAbs η s) s := by
  have hne : s ^ 2 + η ^ 2 ≠ 0 := by positivity
  have := ((hasDerivAt_pow 2 s).add_const (η ^ 2)).sqrt hne
  refine this.congr_deriv ?_
  have hs : Real.sqrt (s ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [smoothAbs]
  norm_num
  field_simp

theorem abs_div_smoothAbs_le {η : ℝ} (hη : 0 < η) (s : ℝ) : |s / smoothAbs η s| ≤ 1 := by
  rw [abs_div, abs_of_pos (smoothAbs_pos hη s), div_le_one (smoothAbs_pos hη s)]
  exact abs_le_smoothAbs η s

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- The divergence of `f • (x - x₀)` is `n f + D f (x - x₀)`. -/
theorem divergence_smul_sub {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x₀ x : E) :
    divergence (fun y => f y • (y - x₀)) x =
      f x * (Module.finrank ℝ E : ℝ) + fderiv ℝ f x (x - x₀) := by
  have hd : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hF : fderiv ℝ (fun y => f y • (y - x₀)) x =
      f x • ContinuousLinearMap.id ℝ E + (fderiv ℝ f x).smulRight (x - x₀) := by
    have hid : fderiv ℝ (fun y : E => y - x₀) x = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id x).sub_const x₀).fderiv
    rw [fderiv_fun_smul hd (by fun_prop), hid]
  rw [divergence_eq_sum]
  simp_rw [hF]
  set b := stdOrthonormalBasis ℝ E
  have h1 : ∀ i, inner ℝ (b i) ((f x • ContinuousLinearMap.id ℝ E +
      (fderiv ℝ f x).smulRight (x - x₀)) (b i)) =
      f x * inner ℝ (b i) (b i) + inner ℝ (b i) (x - x₀) * fderiv ℝ f x (b i) := fun i => by
    simp [ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right]
    try ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
    simp
  rw [h2]
  congr 1
  conv_rhs => rw [← b.sum_repr' (x - x₀)]
  simp [map_sum, map_smul, mul_comm]

variable [Nontrivial E] {δ : ℝ} {U : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A continuous function is integrable for the collar surface measure. -/
theorem integrable_collarSurfaceMeasure_of_continuous (h : C2Collar Ω δ U)
    (hbdd : Bornology.IsBounded Ω) {G : E → ℝ} (hG : Continuous G) :
    Integrable G (collarSurfaceMeasure Ω μ) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  have h1 : IntegrableOn G (frontier Ω) (collarSurfaceMeasure Ω μ) :=
    hG.continuousOn.integrableOn_compact h.isCompact_frontier
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_frontier (μ := μ) h hbdd)]
    at h1

/-- A continuous function is integrable on a bounded set. -/
theorem integrableOn_of_continuous (hbdd : Bornology.IsBounded Ω) {G : E → ℝ}
    (hG : Continuous G) : IntegrableOn G Ω μ :=
  (hG.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

/-- **Trace inequality for `C¹` functions** (auxiliary form with the smoothing parameter `η`). -/
theorem integral_abs_le_aux (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {x₀ : E} {ρ R : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω)
    (hR : ∀ x ∈ Ω, ‖x - x₀‖ ≤ R) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {η : ℝ} (hη : 0 < η) :
    ρ * ∫ x, |φ x| ∂(collarSurfaceMeasure Ω μ) ≤
      (Module.finrank ℝ E : ℝ) * ∫ x in Ω, |φ x| ∂μ + R * ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ +
        (Module.finrank ℝ E : ℝ) * η * μ.real Ω := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set σ := collarSurfaceMeasure Ω μ with hσ
  set f : E → ℝ := fun x => smoothAbs η (φ x) with hfdef
  have hf : ContDiff ℝ 1 f := (contDiff_smoothAbs hη).comp hφ
  have hf0 : ∀ x, 0 < f x := fun x => smoothAbs_pos hη _
  have hF : ContDiff ℝ 1 (fun y => f y • (y - x₀)) := hf.smul (contDiff_id.sub contDiff_const)
  have hG := gaussGreen_vector (μ := μ) h hbdd hF
  have hfc : Continuous f := hf.continuous
  have hφc : Continuous φ := hφ.continuous
  -- Step A: the boundary term
  have hA : ρ * ∫ x, |φ x| ∂σ ≤
      ∫ x, inner ℝ (f x • (x - x₀)) (outerNormal Ω x) ∂σ := by
    have i1 : Integrable (fun x => |φ x|) σ :=
      integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd hφc.abs
    have i2 : Integrable f σ := integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd hfc
    have h1 : ∫ x, |φ x| ∂σ ≤ ∫ x, f x ∂σ :=
      integral_mono i1 i2 fun x => abs_le_smoothAbs η (φ x)
    have i3 : Integrable (fun x => inner ℝ (f x • (x - x₀)) (outerNormal Ω x)) σ := by
      have hν : Measurable (outerNormal Ω) :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
          (measurable_fderiv ℝ (signedDist Ω))).neg
      have hm : AEStronglyMeasurable (fun x => inner ℝ (f x • (x - x₀)) (outerNormal Ω x)) σ :=
        (hF.continuous.measurable.inner hν).aestronglyMeasurable
      refine Integrable.mono' (g := fun x => ‖f x • (x - x₀)‖)
        (integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd hF.continuous.norm) hm ?_
      filter_upwards [ae_mem_frontier (μ := μ) h hbdd] with x hx
      have := norm_outerNormal_eq_one h hx
      calc ‖inner ℝ (f x • (x - x₀)) (outerNormal Ω x)‖ ≤ ‖f x • (x - x₀)‖ * ‖outerNormal Ω x‖ :=
          norm_inner_le_norm _ _
        _ = _ := by rw [this, mul_one]
    calc ρ * ∫ x, |φ x| ∂σ ≤ ρ * ∫ x, f x ∂σ := mul_le_mul_of_nonneg_left h1 hρ.le
      _ = ∫ x, ρ * f x ∂σ := (integral_const_mul _ _).symm
      _ ≤ _ := by
        refine integral_mono_ae (i2.const_mul ρ) i3 ?_
        filter_upwards [ae_mem_frontier (μ := μ) h hbdd] with x hx
        rw [real_inner_smul_left]
        have := le_inner_sub_outerNormal h hconv hbdd hρ hball hx
        nlinarith [hf0 x]
  -- Step B: the interior term
  have hB : ∫ x in Ω, divergence (fun y => f y • (y - x₀)) x ∂μ ≤
      n * ∫ x in Ω, |φ x| ∂μ + R * ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ + n * η * μ.real Ω := by
    have j1 : IntegrableOn (fun x => |φ x|) Ω μ := integrableOn_of_continuous hbdd hφc.abs
    have j2 : IntegrableOn (fun x => ‖fderiv ℝ φ x‖) Ω μ :=
      integrableOn_of_continuous hbdd (hφ.continuous_fderiv one_ne_zero).norm
    have hΩfin : μ Ω < ⊤ := hbdd.measure_lt_top
    have j3 : IntegrableOn (fun _ : E => n * η) Ω μ := integrableOn_const hΩfin.ne
    have jR : IntegrableOn (fun x => n * |φ x| + R * ‖fderiv ℝ φ x‖ + n * η) Ω μ :=
      ((j1.const_mul n).add (j2.const_mul R)).add j3
    have hmeas : MeasurableSet Ω := h.isOpen_domain.measurableSet
    have hd : IntegrableOn (fun x => divergence (fun y => f y • (y - x₀)) x) Ω μ := by
      have e : (fun x => divergence (fun y => f y • (y - x₀)) x) =
          fun x => f x * n + fderiv ℝ f x (x - x₀) := funext (divergence_smul_sub hf x₀)
      rw [e]
      exact integrableOn_of_continuous hbdd (hfc.mul_const n |>.add
        ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const)))
    calc ∫ x in Ω, divergence (fun y => f y • (y - x₀)) x ∂μ
        ≤ ∫ x in Ω, (n * |φ x| + R * ‖fderiv ℝ φ x‖ + n * η) ∂μ := by
          refine setIntegral_mono_on hd jR hmeas fun x hx => ?_
          rw [divergence_smul_sub hf]
          have hder : HasFDerivAt f ((φ x / smoothAbs η (φ x)) • fderiv ℝ φ x) x :=
            (hasDerivAt_smoothAbs hη (φ x)).comp_hasFDerivAt x
              ((hφ.differentiable one_ne_zero x).hasFDerivAt)
          rw [hder.fderiv]
          have e1 : f x ≤ |φ x| + η := smoothAbs_le hη.le _
          have e2 : |((φ x / smoothAbs η (φ x)) • fderiv ℝ φ x) (x - x₀)| ≤
              R * ‖fderiv ℝ φ x‖ := by
            rw [smul_apply, smul_eq_mul, abs_mul]
            have a1 := abs_div_smoothAbs_le hη (φ x)
            have a2 : |fderiv ℝ φ x (x - x₀)| ≤ ‖fderiv ℝ φ x‖ * R :=
              ((fderiv ℝ φ x).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _))
            calc _ ≤ 1 * (‖fderiv ℝ φ x‖ * R) :=
                  mul_le_mul a1 (by simpa using a2) (abs_nonneg _) zero_le_one
              _ = _ := by ring
          have e3 := (le_abs_self _).trans e2
          have : f x * n ≤ n * |φ x| + n * η := by nlinarith
          linarith
      _ = _ := by
          rw [integral_add (f := fun x => n * |φ x| + R * ‖fderiv ℝ φ x‖) (g := fun _ => n * η)
              ((j1.const_mul n).add (j2.const_mul R)) j3,
            integral_add (f := fun x => n * |φ x|) (g := fun x => R * ‖fderiv ℝ φ x‖)
              (j1.const_mul n) (j2.const_mul R), integral_const_mul,
            integral_const_mul, setIntegral_const]
          simp [Measure.real, smul_eq_mul]
          ring
  have hC : ∫ x in Ω, divergence (fun y => f y • (y - x₀)) x ∂μ =
      ∫ x, inner ℝ (f x • (x - x₀)) (outerNormal Ω x) ∂σ := hG
  linarith

/-- **Trace inequality for `C¹` functions.**  If `ball x₀ ρ ⊆ Ω ⊆ closedBall x₀ R`, then for every
`C¹` function `φ : E → ℝ`,
`ρ ∫ |φ| dσ ≤ n ∫_Ω |φ| dμ + R ∫_Ω ‖Dφ‖ dμ`, where `n = dim E`. -/
theorem integral_abs_le_of_contDiff (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {x₀ : E} {ρ R : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω)
    (hR : ∀ x ∈ Ω, ‖x - x₀‖ ≤ R) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ρ * ∫ x, |φ x| ∂(collarSurfaceMeasure Ω μ) ≤
      (Module.finrank ℝ E : ℝ) * ∫ x in Ω, |φ x| ∂μ + R * ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm : 0 ≤ μ.real Ω := measureReal_nonneg
  have hpos : 0 < n * μ.real Ω + 1 := by positivity
  have := integral_abs_le_aux h hconv hbdd hρ hball hR hφ (μ := μ) (η := ε / (n * μ.real Ω + 1))
    (div_pos hε hpos)
  refine this.trans ?_
  have e : n * (ε / (n * μ.real Ω + 1)) * μ.real Ω ≤ ε := by
    rw [show n * (ε / (n * μ.real Ω + 1)) * μ.real Ω = ε * (n * μ.real Ω) / (n * μ.real Ω + 1)
      by ring, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **A trace constant.**  For a nonempty bounded convex `C²` domain there is `C > 0` with
`∫ |φ| dσ ≤ C (∫_Ω |φ| dμ + ∫_Ω ‖Dφ‖ dμ)` for all `C¹` functions `φ : E → ℝ`. -/
theorem exists_trace_constant (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
      ∫ x, |φ x| ∂(collarSurfaceMeasure Ω μ) ≤
        C * (∫ x in Ω, |φ x| ∂μ + ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h.isOpen_domain x₀ hx₀
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
  have hR0 : 0 ≤ R := by simpa using hR hx₀
  have hn0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  refine ⟨(max (Module.finrank ℝ E : ℝ) R + 1) / ρ, by positivity, fun φ hφ => ?_⟩
  have key := integral_abs_le_of_contDiff (μ := μ) h hconv hbdd hρ hball
    (fun x hx => by simpa [dist_eq_norm] using hR hx) hφ
  have a0 : 0 ≤ ∫ x in Ω, |φ x| ∂μ := setIntegral_nonneg h.isOpen_domain.measurableSet
    fun x _ => abs_nonneg _
  have b0 : 0 ≤ ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ := setIntegral_nonneg h.isOpen_domain.measurableSet
    fun x _ => norm_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  have m1 := le_max_left (Module.finrank ℝ E : ℝ) R
  have m2 := le_max_right (Module.finrank ℝ E : ℝ) R
  nlinarith [mul_le_mul_of_nonneg_right m1 a0, mul_le_mul_of_nonneg_right m2 b0]

end Geometry

end

end AnalysisBase.Sobolev.OpenWeak
