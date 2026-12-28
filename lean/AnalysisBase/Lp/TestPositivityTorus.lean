/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusSeparating
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.Lp.SignedPositivity
import AnalysisBase.Lp.WithDensityNonneg

/-! # Pointwise sign from nonnegative smooth tests on the torus

If `f ∈ L¹(𝕋ᵈ)` and `∫ f θ ≥ 0` for every smooth periodic `θ ≥ 0`, then `f ≥ 0` almost
everywhere. This is the step "since this holds for all `φ ∈ C^∞(𝕋ᵈ; ℝ⁺₀)` with the same value of
`C`, we must have ... a.e." in the proofs of `prop:uinitial.and.m.bound:mfgsolution` and
`prop:u-derivatives-bound:mfgsolution` of Gomes–Üçer.

The proof is the one of `AnalysisBase.Sobolev.CylinderPositivity` without the time cutoff:
1. smooth periodic functions are uniformly dense in `C(𝕋ᵈ)` (Stone–Weierstrass);
2. for a continuous `ψ ≥ 0`, approximate `√ψ` by `θ₀` and use the test `θ₀² ≥ 0`;
3. `AnalysisBase.Lp.signedMeasure_nonneg_of_integral_nonneg` for the signed measure `f dx`.

The cylinder version is in `AnalysisBase.Lp.TestPositivity`, which imports this module.

* `AnalysisBase.Lp.TestPositivity.exists_smoothPeriodic_uniform_approx`
* `AnalysisBase.Lp.TestPositivity.integral_mul_nonneg_of_continuous`
* `AnalysisBase.Lp.TestPositivity.ae_nonneg_of_integral_mul_nonneg`
* `AnalysisBase.Lp.TestPositivity.ae_le_of_integral_mul_le`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.BoundedVariation
open scoped ENNReal Topology BoundedContinuousFunction

namespace AnalysisBase.Lp.TestPositivity

noncomputable section

private def addSP {d : ℕ} (φ ψ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := φ x + ψ x
  smooth := φ.smooth.add ψ.smooth
  periodic k x := by
    dsimp only
    rw [φ.periodic k x, ψ.periodic k x]

private def mulSP {d : ℕ} (φ ψ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := φ x * ψ x
  smooth := φ.smooth.mul ψ.smooth
  periodic k x := by
    dsimp only
    rw [φ.periodic k x, ψ.periodic k x]

private def constSP (d : ℕ) (c : ℝ) : SmoothPeriodic d where
  toFun _ := c
  smooth := contDiff_const
  periodic _ _ := rfl

/-- The square of a smooth periodic test. -/
def sqSP {d : ℕ} (φ : SmoothPeriodic d) : SmoothPeriodic d := mulSP φ φ

theorem sqSP_toTorus {d : ℕ} (φ : SmoothPeriodic d) (x : UnitAddTorus (Fin d)) :
    (sqSP φ).toTorus x = φ.toTorus x ^ 2 := by
  change φ (torusSection d x) * φ (torusSection d x) = φ (torusSection d x) ^ 2
  ring

/-- **Uniform approximation on the torus.** A continuous function on `𝕋ᵈ` is a uniform limit of
smooth periodic functions. -/
theorem exists_smoothPeriodic_uniform_approx {d : ℕ} {ρ : UnitAddTorus (Fin d) → ℝ}
    (hρ : Continuous ρ) {η : ℝ} (hη : 0 < η) :
    ∃ φ : SmoothPeriodic d, ∀ x, |φ.toTorus x - ρ x| ≤ η := by
  let f : C(UnitAddTorus (Fin d), ℝ) := ⟨ρ, hρ⟩
  let A : Subalgebra ℝ C(UnitAddTorus (Fin d), ℝ) :=
    { carrier := {g | ∃ φ : SmoothPeriodic d, ∀ x, g x = φ.toTorus x}
      mul_mem' := by
        rintro _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        exact ⟨mulSP φ ψ, fun x => by simp [hφ, hψ, mulSP, SmoothPeriodic.toTorus]⟩
      add_mem' := by
        rintro _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        exact ⟨addSP φ ψ, fun x => by simp [hφ, hψ, addSP, SmoothPeriodic.toTorus]⟩
      algebraMap_mem' := fun c =>
        ⟨constSP d c, fun x => by simp [constSP, SmoothPeriodic.toTorus]⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨θ, hθ⟩ :=
      AnalysisBase.Sobolev.CylinderPositivity.exists_smoothPeriodic_separating hxy
    refine ⟨_, ⟨⟨θ.toTorus, AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ⟩,
      ⟨θ, fun x => rfl⟩, rfl⟩, ?_⟩
    exact hθ
  have hclos : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  have hclos' : f ∈ closure (A : Set C(UnitAddTorus (Fin d), ℝ)) := hclos
  rw [Metric.mem_closure_iff] at hclos'
  obtain ⟨g, ⟨φ, hφ⟩, hd⟩ := hclos' η hη
  refine ⟨φ, fun x => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
  rw [hφ x, Real.dist_eq] at h1
  have h2 : |φ.toTorus x - ρ x| = |ρ x - φ.toTorus x| := abs_sub_comm _ _
  rw [h2]
  exact h1.trans hd.le

/-- **Nonnegativity against continuous functions.** -/
theorem integral_mul_nonneg_of_continuous {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d))
    (h : ∀ θ : SmoothPeriodic d, (∀ x, 0 ≤ θ.toTorus x) →
      0 ≤ ∫ x, f x * θ.toTorus x ∂torusMeasure d)
    (ψ : UnitAddTorus (Fin d) →ᵇ ℝ) (hψ : ∀ x, 0 ≤ ψ x) :
    0 ≤ ∫ x, f x * ψ x ∂torusMeasure d := by
  by_contra hneg
  push Not at hneg
  set c : ℝ := -(∫ x, f x * ψ x ∂torusMeasure d) with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set C : ℝ := ∫ x, |f x| ∂torusMeasure d with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  set M : ℝ := Real.sqrt ‖ψ‖ with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  set K : ℝ := (2 * M + 1) * (C + 1) with hK
  have hKpos : 0 < K := by positivity
  set η : ℝ := min 1 (c / (2 * K)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ c / (2 * K) := min_le_right _ _
  obtain ⟨φ₀, hφ₀⟩ := exists_smoothPeriodic_uniform_approx
    (Real.continuous_sqrt.comp ψ.continuous) hηpos
  have hsqnn : ∀ x, 0 ≤ (sqSP φ₀).toTorus x := fun x => by
    rw [sqSP_toTorus]; positivity
  have h0 := h (sqSP φ₀) hsqnn
  have hbd : ∀ x, |(sqSP φ₀).toTorus x - ψ x| ≤ η * (2 * M + η) := by
    intro x
    rw [sqSP_toTorus]
    have h1 : |φ₀.toTorus x - Real.sqrt (ψ x)| ≤ η := hφ₀ x
    have hs0 : 0 ≤ Real.sqrt (ψ x) := Real.sqrt_nonneg _
    have hsM : Real.sqrt (ψ x) ≤ M := by
      rw [hM]
      exact Real.sqrt_le_sqrt (by simpa using ψ.norm_coe_le_norm x |>.trans' (le_abs_self _))
    have hsq : ψ x = Real.sqrt (ψ x) ^ 2 := (Real.sq_sqrt (hψ x)).symm
    set s := Real.sqrt (ψ x)
    set a := φ₀.toTorus x
    have : |a ^ 2 - ψ x| = |a - s| * |a + s| := by
      rw [hsq, ← abs_mul]; ring_nf
    rw [this]
    have h2 : |a + s| ≤ 2 * M + η := by
      have : a + s = (a - s) + 2 * s := by ring
      rw [this]
      calc |(a - s) + 2 * s| ≤ |a - s| + |2 * s| := abs_add_le _ _
        _ ≤ η + 2 * M := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * s)]
          linarith
        _ = 2 * M + η := by ring
    exact mul_le_mul h1 h2 (abs_nonneg _) hηpos.le
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ x, |(sqSP φ₀).toTorus x| ≤ M₀ := by
    obtain ⟨b, hb⟩ := (isCompact_univ.image
      (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus (sqSP φ₀))).isBounded.exists_norm_le
    exact ⟨b, fun x => by simpa using hb _ (mem_image_of_mem _ (mem_univ x))⟩
  have hi1 : Integrable (fun x => f x * (sqSP φ₀).toTorus x) (torusMeasure d) :=
    hf.mul_bdd (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus _).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hM₀ x)
  have hi2 : Integrable (fun x => f x * ψ x) (torusMeasure d) :=
    hf.mul_bdd ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using ψ.norm_coe_le_norm x)
  have hcmp : |(∫ x, f x * (sqSP φ₀).toTorus x ∂torusMeasure d) -
      ∫ x, f x * ψ x ∂torusMeasure d| ≤ η * (2 * M + η) * C := by
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    calc ‖∫ x, (f x * (sqSP φ₀).toTorus x - f x * ψ x) ∂torusMeasure d‖
        ≤ ∫ x, |f x| * (η * (2 * M + η)) ∂torusMeasure d := by
          refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (Eventually.of_forall ?_)
          intro x
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
      _ = η * (2 * M + η) * C := by rw [integral_mul_const]; ring
  have h5 : η * (2 * M + η) * C < c := by
    have : η * (2 * M + η) * C ≤ η * K := by
      rw [hK]
      have : 2 * M + η ≤ 2 * M + 1 := by linarith
      calc η * (2 * M + η) * C ≤ η * (2 * M + 1) * C := by gcongr
        _ ≤ η * ((2 * M + 1) * (C + 1)) := by
          nlinarith [mul_nonneg hηpos.le (by positivity : (0 : ℝ) ≤ 2 * M + 1)]
    have h6 : η * K ≤ c / 2 := by
      calc η * K ≤ c / (2 * K) * K := by gcongr
        _ = c / 2 := by field_simp
    linarith
  have := (abs_le.mp hcmp).2
  linarith

/-- **A function nonnegative against all nonnegative smooth tests is nonnegative a.e.** -/
theorem ae_nonneg_of_integral_mul_nonneg {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d))
    (h : ∀ θ : SmoothPeriodic d, (∀ x, 0 ≤ θ.toTorus x) →
      0 ≤ ∫ x, f x * θ.toTorus x ∂torusMeasure d) :
    ∀ᵐ x ∂torusMeasure d, 0 ≤ f x := by
  set μ := torusMeasure d with hμ
  refine ae_nonneg_of_withDensityᵥ_nonneg hf ?_
  refine signedMeasure_nonneg_of_integral_nonneg _ fun ψ hψ => ?_
  have hC : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ ‖ψ‖ :=
    Eventually.of_forall fun x => by simpa using ψ.norm_coe_le_norm x
  rw [integral_withDensityᵥ_bounded hf ψ.continuous.aestronglyMeasurable hC]
  have := integral_mul_nonneg_of_continuous hf h ψ hψ
  simpa [mul_comm] using this

/-- Version with an upper bound: if `∫ f θ ≤ ∫ w θ` for all nonnegative smooth tests `θ`,
with `f`, `w` integrable, then `f ≤ w` a.e. This is the form used in the proofs of
`prop:uinitial.and.m.bound:mfgsolution` (`u(0,x) - u(T,x) ≤ C ∫ (m^{β-1} + V) dt`). -/
theorem ae_le_of_integral_mul_le {d : ℕ} {f w : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (hw : Integrable w (torusMeasure d))
    (h : ∀ θ : SmoothPeriodic d, (∀ x, 0 ≤ θ.toTorus x) →
      ∫ x, f x * θ.toTorus x ∂torusMeasure d ≤ ∫ x, w x * θ.toTorus x ∂torusMeasure d) :
    ∀ᵐ x ∂torusMeasure d, f x ≤ w x := by
  have key := ae_nonneg_of_integral_mul_nonneg (hw.sub hf) (fun θ hθ => by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace θ.toTorus).exists_bound_of_continuous
      (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ)
    have hm := (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ).aestronglyMeasurable
      (μ := torusMeasure d)
    have i1 : Integrable (fun x => f x * θ.toTorus x) (torusMeasure d) :=
      hf.mul_bdd hm (Eventually.of_forall hC)
    have i2 : Integrable (fun x => w x * θ.toTorus x) (torusMeasure d) :=
      hw.mul_bdd hm (Eventually.of_forall hC)
    have := h θ hθ
    have e : (∫ x, (w - f) x * θ.toTorus x ∂torusMeasure d) =
        (∫ x, w x * θ.toTorus x ∂torusMeasure d) -
          ∫ x, f x * θ.toTorus x ∂torusMeasure d := by
      rw [← integral_sub i2 i1]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [sub_mul])
    rw [e]; linarith)
  filter_upwards [key] with x hx
  simpa using hx

end

end AnalysisBase.Lp.TestPositivity
