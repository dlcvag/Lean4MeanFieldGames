/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Planar norms and complexification of real operators on `L¹` and `L∞`

Supporting lemmas for `AnalysisBase.Lp.riesz_thorin_interpolation`: the Euclidean norm `cNorm a b`
of a pair of reals (the modulus of `a + b i`), its representation as an average of
`|a cos θ + b sin θ|` over `θ ∈ [0, 2π]`, the resulting `L¹` and `L∞` bounds showing that a real
bounded operator acts on pairs of functions with the same operator norm (two-component
complexification), and the bound on the complex pairing of two such pairs.

All declarations live in the namespace `AnalysisBase.Lp.RieszThorin`. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp.RieszThorin

/-- Euclidean norm of a pair `(a, b) ∈ ℝ²`, realized as the modulus of `a + b i ∈ ℂ`. -/
def cNorm (a b : ℝ) : ℝ :=
  ‖(⟨a, b⟩ : ℂ)‖

/-- The planar norm `cNorm a b` is nonnegative. -/
lemma cNorm_nonneg (a b : ℝ) : 0 ≤ cNorm a b :=
  norm_nonneg _

/-- The planar norm of the origin is `0`. -/
@[simp]
lemma cNorm_zero : cNorm 0 0 = 0 :=
  norm_zero

/-- The planar norm is bounded by the sum of the absolute values of the coordinates. -/
lemma cNorm_le_add_abs (a b : ℝ) : cNorm a b ≤ |a| + |b| := by
  have heq : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [cNorm, heq]
  calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖
      ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |a| + |b| := by simp [Real.norm_eq_abs]

/-- The planar norm is continuous on `ℝ × ℝ`. -/
lemma continuous_cNorm : Continuous fun p : ℝ × ℝ => cNorm p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ => cNorm p.1 p.2) =
      fun p : ℝ × ℝ => ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ := by
    funext p
    have hmk : (⟨p.1, p.2⟩ : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [cNorm, hmk]
  rw [heq]
  fun_prop

/-- The projection `a cos θ + b sin θ` of `(a, b)` onto a direction has absolute value at most the
planar norm. -/
lemma abs_cos_sin_le_cNorm (θ a b : ℝ) :
    |Real.cos θ * a + Real.sin θ * b| ≤ cNorm a b := by
  let u : ℂ := ⟨Real.cos θ, -Real.sin θ⟩
  let z : ℂ := ⟨a, b⟩
  have hu : ‖u‖ = 1 := by
    have hsq : Complex.normSq u = 1 := by
      simp only [u, Complex.normSq_mk, mul_neg, neg_mul, neg_neg]
      simpa only [sq] using Real.cos_sq_add_sin_sq θ
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  have hre : (u * z).re = Real.cos θ * a + Real.sin θ * b := by
    simp [u, z, Complex.mul_re]
  calc |Real.cos θ * a + Real.sin θ * b|
      = |(u * z).re| := by rw [hre]
    _ ≤ ‖u * z‖ := Complex.abs_re_le_norm (u * z)
    _ = ‖u‖ * ‖z‖ := norm_mul u z
    _ = cNorm a b := by rw [hu, one_mul]; rfl

/-- The planar norm of a nonzero `(a, b)` is attained by projecting onto the direction of its
argument. -/
lemma cNorm_eq_cos_arg_add_sin_arg {a b : ℝ} (hz : (⟨a, b⟩ : ℂ) ≠ 0) :
    let z : ℂ := ⟨a, b⟩
    Real.cos z.arg * a + Real.sin z.arg * b = cNorm a b := by
  intro z
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : a = ‖z‖ * Real.cos z.arg := by
    have h := Complex.cos_arg hz
    have hre : z.re = a := rfl
    rw [hre, eq_div_iff hnorm_pos.ne'] at h
    linarith
  have hb : b = ‖z‖ * Real.sin z.arg := by
    have h := Complex.sin_arg z
    have him : z.im = b := rfl
    rw [him, eq_div_iff hnorm_pos.ne'] at h
    linarith
  calc Real.cos z.arg * a + Real.sin z.arg * b
      = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by
        rw [ha, hb]; ring
    _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = cNorm a b := rfl

/-- Averaging `|a cos θ + b sin θ|` over `[0, 2π]` yields a positive constant multiple of
`‖(a, b)‖₂`. -/
lemma intervalIntegral_abs_cos_sin (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ * a + Real.sin θ * b| =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) * cNorm a b := by
  let z : ℂ := ⟨a, b⟩
  by_cases hz : z = 0
  · have ha : a = 0 := congrArg Complex.re hz
    have hb : b = 0 := congrArg Complex.im hz
    subst ha hb
    simp
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have ha : a = ‖z‖ * Real.cos z.arg := by
      have h := Complex.cos_arg hz
      have hre : z.re = a := rfl
      rw [hre, eq_div_iff hnorm_pos.ne'] at h
      linarith
    have hb : b = ‖z‖ * Real.sin z.arg := by
      have h := Complex.sin_arg z
      have him : z.im = b := rfl
      rw [him, eq_div_iff hnorm_pos.ne'] at h
      linarith
    have hfun : (fun θ : ℝ => |Real.cos θ * a + Real.sin θ * b|) =
        fun θ : ℝ => ‖z‖ * |Real.cos (θ - z.arg)| := by
      funext θ
      have htrig : Real.cos θ * a + Real.sin θ * b = ‖z‖ * Real.cos (θ - z.arg) := by
        rw [ha, hb, Real.cos_sub]
        ring
      rw [htrig, abs_mul, abs_of_nonneg hnorm_pos.le]
    have hper : Function.Periodic (fun θ : ℝ => |Real.cos θ|) (2 * Real.pi) :=
      fun θ => by simp [Real.cos_add_two_pi]
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun θ : ℝ => |Real.cos θ|) z.arg]
    have hshift := hper.intervalIntegral_add_eq (-z.arg) 0
    have hsub : (0 : ℝ) - z.arg = -z.arg := by ring
    have hsub2 : 2 * Real.pi - z.arg = -z.arg + 2 * Real.pi := by ring
    rw [hsub, hsub2, hshift, zero_add, mul_comm]
    rfl

/-- The average of `|cos θ|` over a full period has a positive integral. -/
lemma integral_abs_cos_two_pi_pos :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| := by
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have hint1 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume (Real.pi / 2) (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : 1 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| := by
    have hcos : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ = 1 := by
      rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    rw [← hcos]
    exact intervalIntegral.integral_mono_on (by positivity)
      (Real.continuous_cos.intervalIntegrable _ _) hint1 fun θ _ => le_abs_self _
  have h2 : 0 ≤ ∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ| :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => abs_nonneg _
  linarith

/-- The planar norm of a pair of `L¹` functions is measurable. -/
lemma measurable_cNorm_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 1 μ) : Measurable fun x => cNorm (f x) (g x) :=
  continuous_cNorm.measurable.comp
    ((Lp.stronglyMeasurable f).measurable.prodMk (Lp.stronglyMeasurable g).measurable)

/-- The planar norm of a pair of `L¹` functions is integrable. -/
lemma integrable_cNorm_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 1 μ) : Integrable (fun x => cNorm (f x) (g x)) μ := by
  refine ((L1.integrable_coeFn f).abs.add (L1.integrable_coeFn g).abs).mono'
    (measurable_cNorm_L1 f g).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cNorm_nonneg _ _)]
  exact cNorm_le_add_abs _ _

/-- Two-component `L¹` complexification bound: a continuous real linear operator on `L¹(μ)`
preserves the `L¹` norm of `ℝ²`-valued pairs with the exact same operator norm. -/
lemma integral_cNorm_T1_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (u v : Lp ℝ 1 μ) :
    ∫ x, cNorm (T₁ u x) (T₁ v x) ∂μ ≤ ‖T₁‖ * ∫ x, cNorm (u x) (v x) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let C₀ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|
  have hC₀_pos : 0 < C₀ := integral_abs_cos_two_pi_pos
  have hlhs_meas {f g : Lp ℝ 1 μ} :
      Measurable (Function.uncurry fun (θ : ℝ) (x : α) =>
        ENNReal.ofReal |Real.cos θ * f x + Real.sin θ * g x|) := by
    have hf_m : Measurable (f : α → ℝ) := (Lp.stronglyMeasurable f).measurable
    have hg_m : Measurable (g : α → ℝ) := (Lp.stronglyMeasurable g).measurable
    have hreal : Measurable fun p : ℝ × α => Real.cos p.1 * f p.2 + Real.sin p.1 * g p.2 :=
      ((Real.continuous_cos.measurable.comp measurable_fst).mul (hf_m.comp measurable_snd)).add
        ((Real.continuous_sin.measurable.comp measurable_fst).mul (hg_m.comp measurable_snd))
    exact hreal.abs.ennreal_ofReal
  have hinner (a b : ℝ) :
      ∫⁻ θ, ENNReal.ofReal |Real.cos θ * a + Real.sin θ * b| ∂ν =
        ENNReal.ofReal C₀ * ENNReal.ofReal (cNorm a b) := by
    have hcont : Continuous (fun θ : ℝ => |Real.cos θ * a + Real.sin θ * b|) := by fun_prop
    have hint : Integrable (fun θ : ℝ => |Real.cos θ * a + Real.sin θ * b|) ν :=
      hcont.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral_abs_cos_sin a b, ENNReal.ofReal_mul hC₀_pos.le]
  have hcNorm_meas := fun f g : Lp ℝ 1 μ => measurable_cNorm_L1 f g
  have hcNorm_int := fun f g : Lp ℝ 1 μ => integrable_cNorm_L1 f g
  have htheta (θ : ℝ) :
      ∫⁻ x, ENNReal.ofReal |Real.cos θ * T₁ u x + Real.sin θ * T₁ v x| ∂μ ≤
        ENNReal.ofReal ‖T₁‖ *
          ∫⁻ x, ENNReal.ofReal |Real.cos θ * u x + Real.sin θ * v x| ∂μ := by
    let w : Lp ℝ 1 μ := Real.cos θ • u + Real.sin θ • v
    have hw_ae : (w : α → ℝ) =ᵐ[μ] fun x => Real.cos θ * u x + Real.sin θ * v x := by
      filter_upwards [Lp.coeFn_add (Real.cos θ • u) (Real.sin θ • v),
        Lp.coeFn_smul (Real.cos θ) u, Lp.coeFn_smul (Real.sin θ) v] with x hadd hu hv
      simp only [w, hadd, Pi.add_apply, hu, hv, Pi.smul_apply, smul_eq_mul]
    have hTw_ae : (T₁ w : α → ℝ) =ᵐ[μ] fun x => Real.cos θ * T₁ u x + Real.sin θ * T₁ v x := by
      have hlin : T₁ w = Real.cos θ • T₁ u + Real.sin θ • T₁ v := by
        simp [w, map_add, map_smul]
      rw [hlin]
      filter_upwards [Lp.coeFn_add (Real.cos θ • T₁ u) (Real.sin θ • T₁ v),
        Lp.coeFn_smul (Real.cos θ) (T₁ u), Lp.coeFn_smul (Real.sin θ) (T₁ v)] with x hadd hu hv
      simp only [hadd, Pi.add_apply, hu, hv, Pi.smul_apply, smul_eq_mul]
    have hL1_eq (h : Lp ℝ 1 μ) :
        ∫⁻ x, ENNReal.ofReal |h x| ∂μ = ENNReal.ofReal ‖h‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top h),
        eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable h)]
      exact lintegral_congr fun x => (Real.enorm_eq_ofReal_abs (h x)).symm
    have hlhs : ∫⁻ x, ENNReal.ofReal |Real.cos θ * T₁ u x + Real.sin θ * T₁ v x| ∂μ =
        ENNReal.ofReal ‖T₁ w‖ := by
      rw [← hL1_eq (T₁ w)]
      refine lintegral_congr_ae ?_
      filter_upwards [hTw_ae] with x hx
      rw [hx]
    have hrhs : ∫⁻ x, ENNReal.ofReal |Real.cos θ * u x + Real.sin θ * v x| ∂μ =
        ENNReal.ofReal ‖w‖ := by
      rw [← hL1_eq w]
      refine lintegral_congr_ae ?_
      filter_upwards [hw_ae] with x hx
      rw [hx]
    rw [hlhs, hrhs, ← ENNReal.ofReal_mul (norm_nonneg T₁)]
    exact ENNReal.ofReal_le_ofReal (T₁.le_opNorm w)
  have htonelli_lhs :
      ENNReal.ofReal C₀ * ENNReal.ofReal (∫ x, cNorm (T₁ u x) (T₁ v x) ∂μ) =
        ∫⁻ θ, ∫⁻ x, ENNReal.ofReal |Real.cos θ * T₁ u x + Real.sin θ * T₁ v x| ∂μ ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal (hcNorm_int (T₁ u) (T₁ v))
      (Eventually.of_forall fun _ => cNorm_nonneg _ _),
      ← lintegral_const_mul _ (hcNorm_meas (T₁ u) (T₁ v)).ennreal_ofReal]
    symm
    rw [lintegral_lintegral_swap hlhs_meas.aemeasurable]
    exact lintegral_congr fun x => hinner (T₁ u x) (T₁ v x)
  have htonelli_rhs :
      ENNReal.ofReal C₀ * ENNReal.ofReal (∫ x, cNorm (u x) (v x) ∂μ) =
        ∫⁻ θ, ∫⁻ x, ENNReal.ofReal |Real.cos θ * u x + Real.sin θ * v x| ∂μ ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal (hcNorm_int u v)
      (Eventually.of_forall fun _ => cNorm_nonneg _ _),
      ← lintegral_const_mul _ (hcNorm_meas u v).ennreal_ofReal]
    symm
    rw [lintegral_lintegral_swap hlhs_meas.aemeasurable]
    exact lintegral_congr fun x => hinner (u x) (v x)
  have hineq_enn :
      ENNReal.ofReal C₀ * ENNReal.ofReal (∫ x, cNorm (T₁ u x) (T₁ v x) ∂μ) ≤
        ENNReal.ofReal C₀ *
          (ENNReal.ofReal ‖T₁‖ * ENNReal.ofReal (∫ x, cNorm (u x) (v x) ∂μ)) := by
    calc ENNReal.ofReal C₀ * ENNReal.ofReal (∫ x, cNorm (T₁ u x) (T₁ v x) ∂μ)
        = ∫⁻ θ, ∫⁻ x, ENNReal.ofReal |Real.cos θ * T₁ u x + Real.sin θ * T₁ v x| ∂μ ∂ν :=
          htonelli_lhs
      _ ≤ ∫⁻ θ, ENNReal.ofReal ‖T₁‖ *
            ∫⁻ x, ENNReal.ofReal |Real.cos θ * u x + Real.sin θ * v x| ∂μ ∂ν :=
          lintegral_mono htheta
      _ = ENNReal.ofReal ‖T₁‖ *
            ∫⁻ θ, ∫⁻ x, ENNReal.ofReal |Real.cos θ * u x + Real.sin θ * v x| ∂μ ∂ν := by
          rw [lintegral_const_mul']
          exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ‖T₁‖ *
            (ENNReal.ofReal C₀ * ENNReal.ofReal (∫ x, cNorm (u x) (v x) ∂μ)) := by
          rw [← htonelli_rhs]
      _ = ENNReal.ofReal C₀ *
            (ENNReal.ofReal ‖T₁‖ * ENNReal.ofReal (∫ x, cNorm (u x) (v x) ∂μ)) := by
          ring
  have hc₀_ne_zero : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hC₀_pos).ne'
  have hc₀_ne_top : ENNReal.ofReal C₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hcancel := (ENNReal.mul_le_mul_iff_right hc₀_ne_zero hc₀_ne_top).mp hineq_enn
  rw [← ENNReal.ofReal_mul (norm_nonneg T₁)] at hcancel
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg T₁) (integral_nonneg fun _ => cNorm_nonneg _ _))).mp hcancel

/-- Two-component `L∞` complexification bound: a continuous real linear operator on `L∞(μ)`
preserves almost-everywhere `ℝ²` norm bounds with the exact same operator norm. -/
lemma ae_cNorm_Tinfty_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ) (u v : Lp ℝ ∞ μ)
    {R : ℝ} (hR : 0 ≤ R) (huv : ∀ᵐ x ∂μ, cNorm (u x) (v x) ≤ R) :
    ∀ᵐ x ∂μ, cNorm (T_top u x) (T_top v x) ≤ ‖T_top‖ * R := by
  have hrat (q : ℚ) :
      ∀ᵐ x ∂μ, |Real.cos (q : ℝ) * T_top u x + Real.sin (q : ℝ) * T_top v x| ≤ ‖T_top‖ * R := by
    let θ : ℝ := q
    let w : Lp ℝ ∞ μ := Real.cos θ • u + Real.sin θ • v
    have hw_ae : ∀ᵐ x ∂μ, ‖w x‖ ≤ R := by
      filter_upwards [huv, Lp.coeFn_add (Real.cos θ • u) (Real.sin θ • v),
        Lp.coeFn_smul (Real.cos θ) u, Lp.coeFn_smul (Real.sin θ) v] with x hx hadd hu hv
      rw [Real.norm_eq_abs]
      have hval : w x = Real.cos θ * u x + Real.sin θ * v x := by
        simp only [w, hadd, Pi.add_apply, hu, hv, Pi.smul_apply, smul_eq_mul]
      rw [hval]
      exact (abs_cos_sin_le_cNorm θ (u x) (v x)).trans hx
    have hw_norm : ‖w‖ ≤ R := by
      simpa using Lp.norm_le_of_ae_bound hR hw_ae
    have hTw_norm : ‖T_top w‖ ≤ ‖T_top‖ * R :=
      (T_top.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg T_top))
    have hTw_ae_self : ∀ᵐ x ∂μ, |T_top w x| ≤ ‖T_top w‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := (T_top w : α → ℝ)) (μ := μ)] with x hx
      have heq : eLpNormEssSup (T_top w : α → ℝ) μ = eLpNorm (T_top w : α → ℝ) ∞ μ :=
        (eLpNorm_exponent_top (Lp.aestronglyMeasurable (T_top w))).symm
      rw [heq] at hx
      have htr := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (T_top w)) hx
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Lp.norm_def] at htr
    have hTw_lin : T_top w = Real.cos θ • T_top u + Real.sin θ • T_top v := by
      simp [w, map_add, map_smul]
    filter_upwards [hTw_ae_self,
      Lp.coeFn_add (Real.cos θ • T_top u) (Real.sin θ • T_top v),
      Lp.coeFn_smul (Real.cos θ) (T_top u),
      Lp.coeFn_smul (Real.sin θ) (T_top v)] with x hx hadd hu hv
    have hval : T_top w x = Real.cos θ * T_top u x + Real.sin θ * T_top v x := by
      rw [hTw_lin]
      simp only [hadd, Pi.add_apply, hu, hv, Pi.smul_apply, smul_eq_mul]
    rw [← hval]
    exact hx.trans hTw_norm
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  let a := T_top u x
  let b := T_top v x
  by_cases hz : (⟨a, b⟩ : ℂ) = 0
  · have ha : a = 0 := congrArg Complex.re hz
    have hb : b = 0 := congrArg Complex.im hz
    have hc0 : cNorm a b = 0 := by simp [ha, hb]
    change cNorm a b ≤ ‖T_top‖ * R
    rw [hc0]
    exact mul_nonneg (norm_nonneg T_top) hR
  · have hclosed : IsClosed {θ : ℝ | |Real.cos θ * a + Real.sin θ * b| ≤ ‖T_top‖ * R} :=
      isClosed_le (by fun_prop) continuous_const
    have hall : ∀ θ : ℝ, |Real.cos θ * a + Real.sin θ * b| ≤ ‖T_top‖ * R := fun θ =>
      Rat.denseRange_cast.induction_on θ hclosed hx
    let z : ℂ := ⟨a, b⟩
    have harg := hall z.arg
    have hid := cNorm_eq_cos_arg_add_sin_arg hz
    change cNorm a b ≤ ‖T_top‖ * R
    calc cNorm a b
        ≤ |cNorm a b| := le_abs_self _
      _ = |Real.cos z.arg * a + Real.sin z.arg * b| := by rw [hid]
      _ ≤ ‖T_top‖ * R := harg

/-- Real part + `i` times imaginary part pairing bound for four real functions. -/
lemma norm_complex_pairing_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ g₁ g₂ : α → ℝ}
    (hf₁g₁ : Integrable (fun x => f₁ x * g₁ x) μ)
    (hf₂g₂ : Integrable (fun x => f₂ x * g₂ x) μ)
    (hf₁g₂ : Integrable (fun x => f₁ x * g₂ x) μ)
    (hf₂g₁ : Integrable (fun x => f₂ x * g₁ x) μ)
    (hprod : Integrable (fun x => cNorm (f₁ x) (f₂ x) * cNorm (g₁ x) (g₂ x)) μ) :
    ‖((∫ x, (f₁ x * g₁ x - f₂ x * g₂ x) ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x, (f₁ x * g₂ x + f₂ x * g₁ x) ∂μ : ℝ) : ℂ)‖ ≤
      ∫ x, cNorm (f₁ x) (f₂ x) * cNorm (g₁ x) (g₂ x) ∂μ := by
  let A : ℝ := ∫ x, (f₁ x * g₁ x - f₂ x * g₂ x) ∂μ
  let B : ℝ := ∫ x, (f₁ x * g₂ x + f₂ x * g₁ x) ∂μ
  let Z : ℂ := (A : ℂ) + Complex.I * (B : ℂ)
  have hZre : Z.re = A := by simp [Z]
  have hZim : Z.im = B := by simp [Z]
  by_cases hZ : Z = 0
  · change ‖Z‖ ≤ _
    rw [hZ, norm_zero]
    exact integral_nonneg fun _ => mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _)
  · have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    let c : ℝ := A / ‖Z‖
    let d : ℝ := B / ‖Z‖
    have hcd_norm : ‖(⟨c, -d⟩ : ℂ)‖ = 1 := by
      have hsq : Complex.normSq (⟨c, -d⟩ : ℂ) = 1 := by
        have hZsq : A * A + B * B = ‖Z‖ ^ 2 := by
          rw [← hZre, ← hZim, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        simp only [c, d, Complex.normSq_mk, mul_neg, neg_mul, neg_neg]
        field_simp
        linarith
      rw [Complex.norm_def, hsq, Real.sqrt_one]
    have hZnorm_eq : ‖Z‖ = c * A + d * B := by
      have hZsq : A * A + B * B = ‖Z‖ ^ 2 := by
        rw [← hZre, ← hZim, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      simp only [c, d]
      field_simp
      linarith
    have hint_re : Integrable (fun x => f₁ x * g₁ x - f₂ x * g₂ x) μ := hf₁g₁.sub hf₂g₂
    have hint_im : Integrable (fun x => f₁ x * g₂ x + f₂ x * g₁ x) μ := hf₁g₂.add hf₂g₁
    have hint_comb : Integrable
        (fun x => c * (f₁ x * g₁ x - f₂ x * g₂ x) + d * (f₁ x * g₂ x + f₂ x * g₁ x)) μ :=
      (hint_re.const_mul c).add (hint_im.const_mul d)
    have hZint : ‖Z‖ = ∫ x,
        (c * (f₁ x * g₁ x - f₂ x * g₂ x) + d * (f₁ x * g₂ x + f₂ x * g₁ x)) ∂μ := by
      rw [hZnorm_eq, integral_add (hint_re.const_mul c) (hint_im.const_mul d),
        integral_const_mul, integral_const_mul]
    change ‖Z‖ ≤ _
    rw [hZint]
    refine integral_mono hint_comb hprod fun x => ?_
    let u : ℂ := ⟨c, -d⟩
    let w₁ : ℂ := ⟨f₁ x, f₂ x⟩
    let w₂ : ℂ := ⟨g₁ x, g₂ x⟩
    have hre_eq : (u * w₁ * w₂).re =
        c * (f₁ x * g₁ x - f₂ x * g₂ x) + d * (f₁ x * g₂ x + f₂ x * g₁ x) := by
      simp only [u, w₁, w₂, Complex.mul_re, Complex.mul_im]
      ring
    calc c * (f₁ x * g₁ x - f₂ x * g₂ x) + d * (f₁ x * g₂ x + f₂ x * g₁ x)
        = (u * w₁ * w₂).re := hre_eq.symm
      _ ≤ ‖u * w₁ * w₂‖ := Complex.abs_re_le_norm (u * w₁ * w₂) |>.trans' (le_abs_self _)
      _ = ‖u‖ * ‖w₁‖ * ‖w₂‖ := by rw [norm_mul, norm_mul]
      _ = cNorm (f₁ x) (f₂ x) * cNorm (g₁ x) (g₂ x) := by
          rw [hcd_norm, one_mul]; rfl

end AnalysisBase.Lp.RieszThorin
