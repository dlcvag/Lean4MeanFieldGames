/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationLayerChart
import AnalysisBase.BoundedVariation.DeformationC1Field

/-! # A field times the layer function

The pieces of Gagliardo's extension in one chart (Temam and Strang, *Functions of bounded
deformation* (1980), p. 12): a `C¹` field `f` with compact support in the chart ball, multiplied by
the layer function `Z` of `DeformationLayerChart`, has bounded deformation on `Ω`, with BD norm
at most `(M + d² B) K t + d² (1 + Lip a) (∫_{∂Ω} |f| dS + K Λ t)`, where `M`, `B`, `Λ` bound `|f|`,
the partial derivatives of `f`, and the Lipschitz constant of `|f|`.

* `sqrt_sum_sq_le_sum_abs`: `√(∑ᵢⱼ aᵢⱼ²) ≤ ∑ᵢⱼ |aᵢⱼ|`.
* `sqrt_grad_layer_le`: the pointwise bound for `∇(Z f)`.
* `bdNorm_layer_field_le`: the estimate. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff Gradient

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

theorem sqrt_sum_sq_le_sum_abs (a : Fin d → Fin d → ℝ) :
    √(∑ i, ∑ j, (a i j) ^ 2) ≤ ∑ i, ∑ j, |a i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |a i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
  have h1 : ∀ i, ∑ j, (a i j) ^ 2 ≤ (∑ j, |a i j|) ^ 2 := fun i => by
    simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j => |a i j|) (fun j _ => abs_nonneg _)
  calc ∑ i, ∑ j, (a i j) ^ 2 ≤ ∑ i, (∑ j, |a i j|) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ ≤ (∑ i, ∑ j, |a i j|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

theorem coordDeriv_mul {Z g : E d → ℝ} {x : E d} (hZ : DifferentiableAt ℝ Z x)
    (hg : DifferentiableAt ℝ g x)
    (j : Fin d) :
    coordDeriv (fun y => Z y * g y) j x =
      Z x * coordDeriv g j x + g x * coordDeriv Z j x := by
  have := fderiv_mul hZ hg
  simp only [coordDeriv]
  have h2 : (fun y => Z y * g y) = Z * g := rfl
  rw [h2, this]
  simp [mul_comm]

theorem abs_coordDeriv_le (f : E d → ℝ) (x : E d) (j : Fin d) :
    |coordDeriv f j x| ≤ ‖fderiv ℝ f x‖ := by
  have := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)
  simpa [coordDeriv] using this

/-- **The gradient of a field times the layer function**, pointwise. -/
theorem sqrt_grad_layer_le {Z : E d → ℝ} {f : E d → E d} (hZ : ContDiff ℝ 1 Z)
    (hf : ContDiff ℝ 1 f) (x : E d) {B : ℝ} (hB : ∀ i j, |coordDeriv (fun y => f y i) j x| ≤ B)
    (hZ0 : 0 ≤ Z x) :
    √(∑ i, ∑ j, (coordDeriv (fun y => (Z y • f y) i) j x) ^ 2) ≤
      d * d * (B * Z x) + d * d * (‖f x‖ * ‖fderiv ℝ Z x‖) := by
  have e : ∀ i j, coordDeriv (fun y => (Z y • f y) i) j x =
      Z x * coordDeriv (fun y => f y i) j x + f x i * coordDeriv Z j x := by
    intro i j
    have : (fun y => (Z y • f y) i) = fun y => Z y * f y i := by
      funext y
      simp
    rw [this]
    exact coordDeriv_mul (hZ.differentiable (by simp) x)
      ((contDiff_component hf i).differentiable (by simp) x) j
  simp_rw [e]
  refine (sqrt_sum_sq_le_sum_abs _).trans ?_
  have hterm : ∀ i j, |Z x * coordDeriv (fun y => f y i) j x + f x i * coordDeriv Z j x| ≤
      B * Z x + ‖f x‖ * ‖fderiv ℝ Z x‖ := by
    intro i j
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hZ0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB i j) hZ0
    · rw [abs_mul]
      refine mul_le_mul ?_ (abs_coordDeriv_le Z x j) (abs_nonneg _) (norm_nonneg _)
      simpa using PiLp.norm_apply_le (f x) i
  calc ∑ i, ∑ j, |Z x * coordDeriv (fun y => f y i) j x + f x i * coordDeriv Z j x|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (B * Z x + ‖f x‖ * ‖fderiv ℝ Z x‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem coordDeriv_component_eq_zero {f : E d → E d} {U : Set (E d)} (hfb : tsupport f ⊆ U)
    {x : E d} (hx : x ∉ U) (i j : Fin d) : coordDeriv (fun y => f y i) j x = 0 :=
  coordDeriv_eq_zero_of_notMem_tsupport (fun h => hx (hfb ((tsupport_comp_subset
    (g := fun v : E d => v i) rfl f) h))) j

theorem hasCompactSupport_smul_field {Z : E d → ℝ} {f : E d → E d} (hfc : HasCompactSupport f) :
    HasCompactSupport fun x => Z x • f x :=
  HasCompactSupport.intro hfc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

theorem lintegral_indicator_ball_mul_le {m : ℕ} {Ω : Set (E m)} {x₀ : E m} {r : ℝ} {Z : E m → ℝ}
    (hZc : Continuous Z) {a : ℝ} (ha : 0 ≤ a) {V : ℝ≥0∞}
    (hV : ∫⁻ x in Ω ∩ ball x₀ r, ENNReal.ofReal (Z x) ≤ V) :
    ∫⁻ x in Ω, (ball x₀ r).indicator (fun x => ENNReal.ofReal (a * Z x)) x ≤
      ENNReal.ofReal a * V := by
  have hZm : Measurable fun x => ENNReal.ofReal (Z x) :=
    ENNReal.measurable_ofReal.comp hZc.measurable
  rw [Set.inter_comm] at hV
  rw [setLIntegral_indicator measurableSet_ball]
  calc ∫⁻ x in ball x₀ r ∩ Ω, ENNReal.ofReal (a * Z x)
      = ENNReal.ofReal a * ∫⁻ x in ball x₀ r ∩ Ω, ENNReal.ofReal (Z x) := by
        rw [← lintegral_const_mul _ hZm]
        exact lintegral_congr fun x => ENNReal.ofReal_mul ha
    _ ≤ ENNReal.ofReal a * V := mul_le_mul_right hV _

section Chart

variable {n : ℕ} {Ω : Set (E (n + 1))} {c : LipschitzChart n} {x₀ : E (n + 1)}

/-- **A field times the layer function in one chart.** For `t > 0` there is a layer function `Z`,
`1` on the boundary in the chart ball, such that every `C¹` field `f` with compact support in the
chart ball satisfies `‖Z f‖_{BD} ≤ (M + d² B) K t + d² (1 + Lip a) (∫_{∂Ω} |f| dS + K Λ t)`,
where `M`, `B`, `Λ` bound `|f|`, the partial derivatives of `f` and the Lipschitz constant of
`|f|`. -/
theorem exists_layer_field (hΩ : IsOpen Ω) (hfit : c.Fits Ω x₀) {t : ℝ} (ht : 0 < t) :
    ∃ Z : E (n + 1) → ℝ, ContDiff ℝ 1 Z ∧ (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) ∧
      (∀ x ∈ frontier Ω ∩ ball x₀ c.radius, Z x = 1) ∧
      ∀ (f : E (n + 1) → E (n + 1)), ContDiff ℝ 1 f → HasCompactSupport f →
        tsupport f ⊆ ball x₀ c.radius → ∀ (M B : ℝ) (Λ : ℝ≥0), 0 ≤ M → 0 ≤ B →
        (∀ x, ‖f x‖ ≤ M) → (∀ x i j, |coordDeriv (fun y => f y i) j x| ≤ B) →
        LipschitzWith Λ (fun x => ‖f x‖) →
        bdNorm Ω (fun x => Z x • f x) ≤
          ENNReal.ofReal ((M + ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B) * (layerConst c x₀ * t)) +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
              (ENNReal.ofReal (1 + c.lip) *
                (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂Sobolev.boundaryMeasure Ω +
                  ENNReal.ofReal (layerConst c x₀ * Λ * t))) := by
  obtain ⟨Z, hZ1, hZ01, hZfr, hZvol, hZgrad⟩ := exists_layer c hΩ.measurableSet hfit ht
  refine ⟨Z, hZ1, hZ01, hZfr, ?_⟩
  intro f hf hfc hfb M B Λ hM0 hB0 hM hB hΛ
  have hf0 : ∀ x ∉ ball x₀ c.radius, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hfb h)
  have hZc : Continuous Z := hZ1.continuous
  have hu1 : ContDiff ℝ 1 fun x => Z x • f x := hZ1.smul hf
  have huc : HasCompactSupport fun x => Z x • f x := hasCompactSupport_smul_field hfc
  have hf0' : ∀ x ∉ ball x₀ c.radius, ∀ i j, coordDeriv (fun y => f y i) j x = 0 := fun x hx i j =>
    coordDeriv_component_eq_zero hfb hx i j
  have hZm : Measurable fun x => ENNReal.ofReal (Z x) :=
    ENNReal.measurable_ofReal.comp hZc.measurable
  have hsm : ∀ a : ℝ, Measurable fun x => (ball x₀ c.radius).indicator
      (fun x => ENNReal.ofReal (a * Z x)) x := fun a =>
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hZc.measurable)).indicator
      measurableSet_ball
  have hvol : ∀ a : ℝ, 0 ≤ a → ∫⁻ x in Ω, (ball x₀ c.radius).indicator
      (fun x => ENNReal.ofReal (a * Z x)) x ≤ ENNReal.ofReal (a * (layerConst c x₀ * t)) :=
    fun a ha => by
      rw [ENNReal.ofReal_mul ha]
      exact lintegral_indicator_ball_mul_le hZc ha hZvol
  have part1 : eLpNorm (fun x => Z x • f x) 1 (volume.restrict Ω) ≤
      ∫⁻ x in Ω, (ball x₀ c.radius).indicator (fun x => ENNReal.ofReal (M * Z x)) x := by
    rw [eLpNorm_one_eq_lintegral_enorm hu1.continuous.aestronglyMeasurable]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ball x₀ c.radius
    · rw [indicator_of_mem hx, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hZ01 x).1]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Z x * ‖f x‖ ≤ Z x * M := mul_le_mul_of_nonneg_left (hM x) (hZ01 x).1
        _ = M * Z x := mul_comm _ _
    · simp [hf0 x hx]
  have part2 : deformationVariation Ω (fun x => Z x • f x) ≤
      ∫⁻ x in Ω, ((ball x₀ c.radius).indicator
        (fun x => ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B * Z x)) x +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          (‖f x‖ * ‖fderiv ℝ Z x‖))) := by
    refine (deformationVariation_le_of_contDiff hu1 huc).trans (lintegral_mono fun x => ?_)
    by_cases hx : x ∈ ball x₀ c.radius
    · rw [indicator_of_mem hx]
      refine (ENNReal.ofReal_le_ofReal (sqrt_grad_layer_le hZ1 hf x (hB x) (hZ01 x).1)).trans ?_
      refine (ENNReal.ofReal_add_le).trans (le_of_eq ?_)
      congr 2
      ring_nf
    · rw [indicator_of_notMem hx, zero_add]
      have := sqrt_grad_layer_le hZ1 hf x (B := 0) (fun i j => by simp [hf0' x hx i j])
        (hZ01 x).1
      refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
      ring
  have part3 : ∫⁻ x in Ω, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          (‖f x‖ * ‖fderiv ℝ Z x‖)) ≤
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
        (ENNReal.ofReal (1 + c.lip) *
          (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂Sobolev.boundaryMeasure Ω +
            ENNReal.ofReal (layerConst c x₀ * Λ * t))) := by
    have hg := hZgrad Λ (fun x => ‖f x‖) (fun x => norm_nonneg _) hΛ
      (fun x hx => by simp [hf0 x hx])
    have hdZ : Continuous fun x => ‖f x‖ * ‖fderiv ℝ Z x‖ :=
      hf.continuous.norm.mul (hZ1.continuous_fderiv (by simp)).norm
    calc ∫⁻ x in Ω, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            (‖f x‖ * ‖fderiv ℝ Z x‖))
        = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
            ∫⁻ x in Ω, ENNReal.ofReal (‖f x‖ * ‖fderiv ℝ Z x‖) := by
          rw [← lintegral_const_mul (f := fun x => ENNReal.ofReal (‖f x‖ * ‖fderiv ℝ Z x‖)) _
            (ENNReal.measurable_ofReal.comp hdZ.measurable)]
          exact lintegral_congr fun x => ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right hg _
  unfold bdNorm
  calc eLpNorm (fun x => Z x • f x) 1 (volume.restrict Ω) +
        deformationVariation Ω (fun x => Z x • f x)
      ≤ (∫⁻ x in Ω, (ball x₀ c.radius).indicator (fun x => ENNReal.ofReal (M * Z x)) x) +
        ∫⁻ x in Ω, ((ball x₀ c.radius).indicator
          (fun x => ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B * Z x)) x +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            (‖f x‖ * ‖fderiv ℝ Z x‖))) := add_le_add part1 part2
    _ = ((∫⁻ x in Ω, (ball x₀ c.radius).indicator (fun x => ENNReal.ofReal (M * Z x)) x) +
        ∫⁻ x in Ω, (ball x₀ c.radius).indicator
          (fun x => ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B * Z x)) x) +
        ∫⁻ x in Ω, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          (‖f x‖ * ‖fderiv ℝ Z x‖)) := by
        rw [lintegral_add_left (hsm _), add_assoc]
    _ ≤ (ENNReal.ofReal (M * (layerConst c x₀ * t)) +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * B * (layerConst c x₀ * t))) +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
          (ENNReal.ofReal (1 + c.lip) *
            (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂Sobolev.boundaryMeasure Ω +
              ENNReal.ofReal (layerConst c x₀ * Λ * t))) :=
        add_le_add (add_le_add (hvol M hM0) (hvol _ (by positivity))) part3
    _ = _ := by
        have hKt : 0 ≤ layerConst c x₀ * t := mul_nonneg (layerConst_nonneg c x₀) ht.le
        rw [← ENNReal.ofReal_add (mul_nonneg hM0 hKt) (mul_nonneg (by positivity) hKt)]
        congr 2
        ring

end Chart

end

end AnalysisBase.BoundedVariation
