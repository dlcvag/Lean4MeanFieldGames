/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.ConvexLocalBounds

/-!
# Local gradient bound and second-derivative positivity for convex functions

Remaining parts of Evans–Gariepy, *Measure Theory and Fine Properties of Functions*
(revised ed. 2015), Theorem 6.7 (pp. 267–270), complementing
`AnalysisBase.Convex.exists_const_abs_le_average_of_convexOn` (the first inequality of part (ii))
and Mathlib's `ConvexOn.locallyLipschitz` (part (i)):

* `AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn` (Theorem 6.7(ii), second
  inequality, Lipschitz form): there is `C ≥ 0`, depending only on `n`, such that every convex
  `f : ℝⁿ → ℝ` is `(C / r) ⨍_{B(x, r)} |f|`-Lipschitz on `B(x, r / 2)` for every `x` and `r > 0`.
* `AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn` (Theorem 6.7(ii), second
  inequality, derivative form): with the same `C ≥ 0`, at every `z ∈ B(x, r / 2)` where `f` has
  Fréchet derivative `f'` (`HasFDerivAt f f' z`), `‖f'‖ ≤ (C / r) ⨍_{B(x, r)} |f|`.
* `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn` (Theorem 6.7(iii)): if in addition
  `f ∈ C²(ℝⁿ)` (`ContDiff ℝ 2 f`), then at every `x ∈ ℝⁿ` the second Fréchet derivative
  `fderiv ℝ (fderiv ℝ f) x` is symmetric and positive semidefinite.

Applying `exists_const_abs_le_average_of_convexOn` directly to `B(x, r)` only bounds `|f|` on
`B(x, r / 2)` and would yield the Lipschitz bound on `B(x, r / 4)`. Instead, applying it to
`B(w, r / 4) ⊆ B(x, r)` for each `w ∈ B(x, 3r / 4)` bounds `|f|` on `B(x, 3r / 4)` by
`4ⁿ C₀ ⨍_{B(x, r)} |f|`, and the secant-comparison step then yields Lipschitz continuity on the
larger ball `B(x, 5r / 8) ⊇ B(x, r / 2)` — recovering the book's exact radii
`(B(x, r / 2), B(x, r))` and placing every `z ∈ B(x, r / 2)` in the interior of the Lipschitz
domain so that `HasFDerivAt.le_of_lipschitzOn` applies up to the boundary of `B(x, r / 2)`.
-/

namespace AnalysisBase.Convex

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

private lemma real_volume_closedBall_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {s : ℝ}
    (hs : 0 ≤ s) :
    volume.real (closedBall y s) = s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_real_closedBall volume y hs, finrank_euclideanSpace_fin]

private lemma real_volume_unitBall_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- Applying the local `L^∞`–`L¹` bound on `B(w, r / 4) ⊆ B(x, r)` bounds `|f|` throughout
`B(x, 3r / 4)` in terms of `⨍_{B(x, r)} |f|`. -/
private lemma abs_le_average_three_quarters {n : ℕ} {C₀ : ℝ} (hC₀_nonneg : 0 ≤ C₀)
    (hC₀ : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ g →
      ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ), 0 < s →
        ∀ z ∈ closedBall y (s / 2), |g z| ≤ C₀ * ⨍ u in closedBall y s, |g u|)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ closedBall x (3 * r / 4)) :
    |f w| ≤ (C₀ * 4 ^ n) * ⨍ y in closedBall x r, |f y| := by
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hr4 : 0 < r / 4 := by positivity
  have hw_self : w ∈ closedBall w ((r / 4) / 2) := mem_closedBall_self (by positivity)
  have hloc := hC₀ f hf w (r / 4) hr4 w hw_self
  have hsub : closedBall w (r / 4) ⊆ closedBall x r := by
    intro u hu
    rw [mem_closedBall] at hu hw ⊢
    calc
      dist u x ≤ dist u w + dist w x := dist_triangle u w x
      _ ≤ r / 4 + 3 * r / 4 := add_le_add hu hw
      _ = r := by ring
  have hint_x : IntegrableOn (fun y => |f y|) (closedBall x r) :=
    hc.abs.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  have hint_mono : ∫ y in closedBall w (r / 4), |f y| ≤ ∫ y in closedBall x r, |f y| :=
    setIntegral_mono_set hint_x (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hsub)
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := real_volume_unitBall_pos n
  have hvol_w_pos : 0 < volume.real (closedBall w (r / 4)) := by
    rw [real_volume_closedBall_eq w hr4.le]
    positivity
  have hvol_ratio : volume.real (closedBall x r) =
      (4 : ℝ) ^ n * volume.real (closedBall w (r / 4)) := by
    rw [real_volume_closedBall_eq x hr.le, real_volume_closedBall_eq w hr4.le, div_pow]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h4]
  have havg_le : ⨍ y in closedBall w (r / 4), |f y| ≤
      (4 : ℝ) ^ n * ⨍ y in closedBall x r, |f y| := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_ratio]
    have h1 : (volume.real (closedBall w (r / 4)))⁻¹ * ∫ y in closedBall w (r / 4), |f y| ≤
        (volume.real (closedBall w (r / 4)))⁻¹ * ∫ y in closedBall x r, |f y| :=
      mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hvol_w_pos.le)
    have h2 : (volume.real (closedBall w (r / 4)))⁻¹ * ∫ y in closedBall x r, |f y| =
        (4 : ℝ) ^ n * (((4 : ℝ) ^ n * volume.real (closedBall w (r / 4)))⁻¹ *
          ∫ y in closedBall x r, |f y|) := by
      have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h4, hvol_w_pos.ne']
    linarith
  calc
    |f w| ≤ C₀ * ⨍ y in closedBall w (r / 4), |f y| := hloc
    _ ≤ C₀ * ((4 : ℝ) ^ n * ⨍ y in closedBall x r, |f y|) :=
      mul_le_mul_of_nonneg_left havg_le hC₀_nonneg
    _ = (C₀ * 4 ^ n) * ⨍ y in closedBall x r, |f y| := by ring

/-- One-sided difference bound on `B(x, 5r / 8)` from a uniform bound `|f| ≤ S` on `B(x, 3r / 4)`
by extending the ray from `y₁` through `y₂` by distance `r / 8` (Evans–Gariepy, Proof of
Theorem 6.7, Step 2, p. 268). -/
private lemma sub_le_of_sup_three_quarters {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) {x : EuclideanSpace ℝ (Fin n)} {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S)
    (hbdd : ∀ w ∈ closedBall x (3 * r / 4), |f w| ≤ S)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ closedBall x (5 * r / 8)) (hy₂ : y₂ ∈ closedBall x (5 * r / 8)) :
    f y₂ - f y₁ ≤ (16 * S / r) * dist y₁ y₂ := by
  by_cases hne : y₁ = y₂
  · subst hne
    simp
  · set d : ℝ := dist y₁ y₂
    have hd : 0 < d := dist_pos.mpr hne
    set δ : ℝ := r / 8
    have hδ : 0 < δ := by positivity
    set z : EuclideanSpace ℝ (Fin n) := y₂ + (δ / d) • (y₂ - y₁)
    have hdist_zy₂ : dist z y₂ = δ := by
      rw [dist_eq_norm]
      have hsub : z - y₂ = (δ / d) • (y₂ - y₁) := by
        simp only [z]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / d), ← dist_eq_norm,
        dist_comm]
      exact div_mul_cancel₀ δ hd.ne'
    have hz_mem : z ∈ closedBall x (3 * r / 4) := by
      rw [mem_closedBall] at hy₂ ⊢
      calc
        dist z x ≤ dist z y₂ + dist y₂ x := dist_triangle z y₂ x
        _ ≤ r / 8 + 5 * r / 8 := add_le_add hdist_zy₂.le hy₂
        _ = 3 * r / 4 := by ring
    have hy₁_mem : y₁ ∈ closedBall x (3 * r / 4) :=
      closedBall_subset_closedBall (by linarith) hy₁
    have hfz : |f z| ≤ S := hbdd z hz_mem
    have hfy₁ : |f y₁| ≤ S := hbdd y₁ hy₁_mem
    have hdiff_bdd : f z - f y₁ ≤ 2 * S := by
      have h1 : f z ≤ |f z| := le_abs_self _
      have h2 : -|f y₁| ≤ f y₁ := neg_abs_le _
      linarith
    set a : ℝ := δ / (d + δ)
    set b : ℝ := d / (d + δ)
    have hdδ : 0 < d + δ := by positivity
    have ha : 0 ≤ a := div_nonneg hδ.le hdδ.le
    have hb : 0 ≤ b := div_nonneg hd.le hdδ.le
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp [hdδ.ne']
      ring
    have hba : b * (δ / d) = a := by
      simp only [a, b]
      field_simp [hd.ne', hdδ.ne']
    have hcomb : a • y₁ + b • z = y₂ := by
      calc
        a • y₁ + b • z
          = a • y₁ + (b • y₂ + (b * (δ / d)) • (y₂ - y₁)) := by
              simp only [z, smul_add, mul_smul]
        _ = a • y₁ + (b • y₂ + a • (y₂ - y₁)) := by rw [hba]
        _ = (a + b) • y₂ := by module
        _ = y₂ := by rw [hab, one_smul]
    have hconv := hf.2 (mem_univ y₁) (mem_univ z) ha hb hab
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have ha_eq : a = 1 - b := by linarith
    have hstep1 : f y₂ - f y₁ ≤ b * (f z - f y₁) := by
      rw [ha_eq] at hconv
      linarith
    have hb_le : b ≤ (8 / r) * d := by
      have hle : d / (d + δ) ≤ d / δ :=
        div_le_div_of_nonneg_left hd.le hδ (by linarith)
      have hdiv : d / δ = (8 / r) * d := by
        simp only [δ]
        field_simp [hr.ne']
      linarith
    calc
      f y₂ - f y₁ ≤ b * (f z - f y₁) := hstep1
      _ ≤ b * (2 * S) := mul_le_mul_of_nonneg_left hdiff_bdd hb
      _ ≤ ((8 / r) * d) * (2 * S) := mul_le_mul_of_nonneg_right hb_le (by positivity)
      _ = (16 * S / r) * dist y₁ y₂ := by
          simp only [d]
          ring

/-- Uniform Lipschitz bound on `B(x, 5r / 8)` with constant `(C / r) ⨍_{B(x, r)} |f|`. -/
private lemma exists_const_lipschitzOnWith_five_eighths (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        LipschitzOnWith (Real.toNNReal ((C / r) * ⨍ y in closedBall x r, |f y|)) f
          (closedBall x (5 * r / 8)) := by
  obtain ⟨C₀, hC₀⟩ := exists_const_abs_le_average_of_convexOn n
  set C₁ : ℝ := max C₀ 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right C₀ 0
  have hC₁ : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ g →
      ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ), 0 < s →
        ∀ z ∈ closedBall y (s / 2), |g z| ≤ C₁ * ⨍ u in closedBall y s, |g u| := by
    intro g hg y s hs z hz
    have havg_nonneg : 0 ≤ ⨍ u in closedBall y s, |g u| :=
      average_nonneg (fun _ => abs_nonneg _)
    exact (hC₀ g hg y s hs z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) havg_nonneg)
  refine ⟨16 * C₁ * 4 ^ n, by positivity, fun f hf x r hr => ?_⟩
  set M : ℝ := ⨍ y in closedBall x r, |f y|
  have hM : 0 ≤ M := average_nonneg (fun _ => abs_nonneg _)
  set S : ℝ := (C₁ * 4 ^ n) * M
  have hS : 0 ≤ S := by positivity
  have hbdd : ∀ w ∈ closedBall x (3 * r / 4), |f w| ≤ S :=
    fun w hw => abs_le_average_three_quarters hC₁_nonneg hC₁ hf hr hw
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
  have hK_nonneg : 0 ≤ ((16 * C₁ * 4 ^ n) / r) * M := by positivity
  rw [Real.dist_eq, Real.coe_toNNReal _ hK_nonneg]
  have hK_eq : ((16 * C₁ * 4 ^ n) / r) * M = 16 * S / r := by
    simp only [S]
    ring
  rw [hK_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := sub_le_of_sup_three_quarters hf hr hS hbdd hy₁ hy₂
    linarith
  · have h2 := sub_le_of_sup_three_quarters hf hr hS hbdd hy₂ hy₁
    rwa [dist_comm] at h2

/-- **Local Lipschitz gradient estimate for convex functions** (Evans and Gariepy 2015,
Theorem 6.7(ii), second inequality, Lipschitz form, p. 267): there is a constant `C ≥ 0`,
depending only on `n`, such that every convex function `f : ℝⁿ → ℝ` is Lipschitz on `B(x, r / 2)`
with Lipschitz constant `(C / r) ⨍_{B(x, r)} |f| dy` for every `x ∈ ℝⁿ` and `r > 0`. -/
theorem exists_const_lipschitzOnWith_average_of_convexOn (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        LipschitzOnWith (Real.toNNReal ((C / r) * ⨍ y in closedBall x r, |f y|)) f
          (closedBall x (r / 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_lipschitzOnWith_five_eighths n
  refine ⟨C, hC0, fun f hf x r hr => ?_⟩
  exact (hC f hf x r hr).mono (closedBall_subset_closedBall (by linarith))

/-- **Pointwise Fréchet derivative bound for convex functions** (Evans and Gariepy 2015,
Theorem 6.7(ii), second inequality, derivative form, p. 267): there is a constant `C ≥ 0`,
depending only on `n`, such that for every convex function `f : ℝⁿ → ℝ`, every `x ∈ ℝⁿ`, every
`r > 0`, and every `z ∈ B(x, r / 2)` at which `f` is Fréchet differentiable with derivative `f'`,
`‖f'‖ ≤ (C / r) ⨍_{B(x, r)} |f| dy`. Combined with Rademacher's theorem, this expresses
`ess sup_{B(x, r / 2)} |Df| ≤ (C / r) ⨍_{B(x, r)} |f| dy` without referring to `fderiv` at
points of non-differentiability. -/
theorem exists_const_norm_fderiv_le_average_of_convexOn (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ z ∈ closedBall x (r / 2),
          ∀ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasFDerivAt f f' z →
            ‖f'‖ ≤ (C / r) * ⨍ y in closedBall x r, |f y| := by
  obtain ⟨C, hC0, hC⟩ := exists_const_lipschitzOnWith_five_eighths n
  refine ⟨C, hC0, fun f hf x r hr z hz f' hf' => ?_⟩
  have hlip := hC f hf x r hr
  have hnhds : closedBall x (5 * r / 8) ∈ 𝓝 z := by
    refine mem_of_superset (ball_mem_nhds z (by positivity : 0 < r / 8)) fun w hw => ?_
    rw [mem_ball] at hw
    rw [mem_closedBall] at hz ⊢
    calc
      dist w x ≤ dist w z + dist z x := dist_triangle w z x
      _ ≤ r / 8 + r / 2 := add_le_add hw.le hz
      _ = 5 * r / 8 := by ring
  have hle := hf'.le_of_lipschitzOn hnhds hlip
  have hM : 0 ≤ ⨍ y in closedBall x r, |f y| := average_nonneg (fun _ => abs_nonneg _)
  have hK : 0 ≤ (C / r) * ⨍ y in closedBall x r, |f y| := by positivity
  rwa [Real.coe_toNNReal _ hK] at hle

/-- **Symmetry and positive semidefiniteness of the Hessian of a `C²` convex function**
(Evans and Gariepy 2015, Theorem 6.7(iii), p. 267): if `f : ℝⁿ → ℝ` is convex and `C²`
(`ContDiff ℝ 2 f`), then at every `x ∈ ℝⁿ` its second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) x` is symmetric and nonnegative definite (`0 ≤ D²f(x)(v, v)` for all
`v ∈ ℝⁿ`). -/
theorem sndFDeriv_symm_and_nonneg_of_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f) (hsmooth : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ v w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) := by
  refine ⟨fun v w => hsmooth.contDiffAt.isSymmSndFDerivAt (by simp) v w, fun v => ?_⟩
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hdf : Differentiable ℝ f := hsmooth.differentiable two_ne_zero
  have hg' : ∀ t : ℝ, HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    fun t => (hdf (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hdf2_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using (hdf2 x).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    hdf2_at.comp_hasDerivAt 0 (hline 0)
  have hg'' : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have heq : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc
        x + (a • s + b • t) • v
          = (a + b) • x + (a * s + b * t) • v := by
              rw [hab, one_smul]
              simp only [smul_eq_mul]
        _ = a • (x + s • v) + b • (x + t • v) := by module
    simpa only [g, heq] using hf.2 (mem_univ _) (mem_univ _) ha hb hab
  have hmono : MonotoneOn (deriv g) univ :=
    hg_conv.monotoneOn_deriv (fun t _ => (hg' t).differentiableAt)
  refine ge_of_tendsto hg''.tendsto_slope_zero_right
    (mem_of_superset self_mem_nhdsWithin fun t ht => ?_)
  have hle := hmono (mem_univ 0) (mem_univ t) (mem_Ioi.mp ht).le
  rw [(hg' 0).deriv, (hg' t).deriv] at hle
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le) (sub_nonneg.mpr hle)

end AnalysisBase.Convex
