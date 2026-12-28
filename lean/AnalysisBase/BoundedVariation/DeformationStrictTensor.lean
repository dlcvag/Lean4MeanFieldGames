/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStrictMollify
import AnalysisBase.BoundedVariation.DeformationStrictPairing

/-!
# Mollified tensor test fields, and the cutoff error against a tensor

* `DeformationStrict.conv_apply`: the components of a mollified field are the mollified
  components.
* `DeformationStrict.tensor_bound`: the Frobenius norm of a finite sum of mollified weighted unit
  tensors is at most one plus the uniform smoothing errors of the weights.
* `DeformationStrict.pairing_error_le`: the pointwise size of the cutoff error against a tensor
  of Frobenius norm at most one.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.DeformationStrict

variable {d : ℕ}

/-- The components of a mollified field are the mollified components. -/
theorem conv_apply {u : E d → E d} (hu : Integrable u volume) (η : ContDiffBump (0 : E d))
    (x : E d) (a : Fin d) :
    ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) a =
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => u y a) x := by
  have hint : Integrable (fun y => η.normed volume y • u (x - y)) volume :=
    η.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.continuous_normed hu.locallyIntegrable x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  have := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint
  simpa using this.symm

/-- Cauchy–Schwarz for a symmetric unit tensor: pairing with a tensor of Frobenius norm at most
one is bounded by the Frobenius norm of the other factor. -/
theorem pair_le_sqrt (c p : Fin d → Fin d → ℝ) (hp : ∑ a, ∑ b, p a b ^ 2 ≤ 1) :
    ∑ a, ∑ b, c a b * p a b ≤ √(∑ a, ∑ b, c a b ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun q => c q.1 q.2) (fun q => p q.1 q.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at h
  refine h.trans ?_
  calc √(∑ a, ∑ b, c a b ^ 2) * √(∑ a, ∑ b, p a b ^ 2)
      ≤ √(∑ a, ∑ b, c a b ^ 2) * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr hp
    _ = _ := mul_one _

/-- A finite sum of mollified weighted unit tensors has Frobenius norm at most one plus the
uniform smoothing errors of the weights. -/
theorem tensor_bound {N : ℕ} {ζ : ℕ → E d → ℝ}
    (hζ : ∀ i, Continuous (ζ i)) (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζnn : ∀ i x, 0 ≤ ζ i x) (hsum : ∀ x, (∑ i ∈ Finset.range N, ζ i x) ≤ 1)
    {Φ : Fin d → Fin d → E d → ℝ} (hΦ : ∀ a b, Continuous (Φ a b))
    (hΦb : ∀ x, ∑ a, ∑ b, Φ a b x ^ 2 ≤ 1)
    (η : ℕ → ContDiffBump (0 : E d)) {δ : ℕ → ℝ}
    (herr : ∀ i x, dist
      (((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ i) x) (ζ i x) ≤ δ i)
    (x : E d) :
    ∑ a, ∑ b, (∑ i ∈ Finset.range N, ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] fun z => ζ i z * Φ a b z) x) ^ 2 ≤ (1 + ∑ i ∈ Finset.range N, δ i) ^ 2 := by
  classical
  let Φt : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun z => WithLp.toLp 2 (fun p : Fin d × Fin d => Φ p.1 p.2 z)
  have hΦt : Continuous Φt :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => hΦ p.1 p.2)
  have hΦn (z : E d) : ‖Φt z‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_one.mpr
    simp only [Φt, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    exact hΦb z
  let G : ℕ → E d → EuclideanSpace ℝ (Fin d × Fin d) := fun i z => ζ i z • Φt z
  have hG (i : ℕ) : Continuous (G i) := (hζ i).smul hΦt
  have hGc (i : ℕ) : HasCompactSupport (G i) := (hζc i).smul_right
  let ψ : ℕ → EuclideanSpace ℝ (Fin d × Fin d) := fun i =>
    ∫ y, (η i).normed volume y • G i (x - y)
  have hint (i : ℕ) : Integrable (fun y => (η i).normed volume y • G i (x - y)) volume :=
    (η i).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (η i).continuous_normed (hG i).locallyIntegrable x
  have hcomp (i : ℕ) (p : Fin d × Fin d) : ψ i p =
      ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z => ζ i z * Φ p.1 p.2 z) x := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm (hint i)
    simp only [ψ, convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [show ((∫ y, (η i).normed volume y • G i (x - y)) p) =
      (EuclideanSpace.proj (𝕜 := ℝ) p) (∫ y, (η i).normed volume y • G i (x - y)) from rfl,
      ← this]
    simp [G, Φt, smul_eq_mul]
  have hψ (i : ℕ) : ‖ψ i‖ ≤ ζ i x + δ i := by
    have hζint : Integrable (fun y => (η i).normed volume y * ζ i (x - y)) volume :=
      (η i).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (η i).continuous_normed (hζ i).locallyIntegrable x
    have h1 : ‖ψ i‖ ≤ ∫ y, (η i).normed volume y * ζ i (x - y) := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint i).norm hζint ?_)
      filter_upwards with y
      simp only [G, norm_smul, Real.norm_eq_abs, abs_of_nonneg ((η i).nonneg_normed y),
        abs_of_nonneg (hζnn i (x - y))]
      calc (η i).normed volume y * (ζ i (x - y) * ‖Φt (x - y)‖)
          ≤ (η i).normed volume y * (ζ i (x - y) * 1) := by
            gcongr
            · exact (η i).nonneg_normed y
            · exact hζnn i _
            · exact hΦn _
        _ = _ := by ring
    have h2 := (abs_le.mp (show |((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ζ i) x - ζ i x| ≤ δ i by simpa only [Real.dist_eq] using herr i x)).2
    have h3 : ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ i) x =
        ∫ y, (η i).normed volume y * ζ i (x - y) := by
      simp [convolution_def]
    linarith
  have hnorm : ‖∑ i ∈ Finset.range N, ψ i‖ ≤ 1 + ∑ i ∈ Finset.range N, δ i := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ i ∈ Finset.range N, ‖ψ i‖) ≤ ∑ i ∈ Finset.range N, (ζ i x + δ i) :=
          Finset.sum_le_sum fun i _ => hψ i
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hsum x) le_rfl
  have hsq : ‖∑ i ∈ Finset.range N, ψ i‖ ^ 2 =
      ∑ a, ∑ b, (∑ i ∈ Finset.range N, ((η i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] fun z => ζ i z * Φ a b z) x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hcomp i (a, b)
  rw [← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The pointwise cutoff error against a tensor of Frobenius norm at most one. -/
theorem pairing_error_le (e : E d) (g : Fin d → ℝ) (p : Fin d → Fin d → ℝ)
    (hp : ∑ a, ∑ b, p a b ^ 2 ≤ 1) :
    |∑ a, ∑ b, e a * (g b * p a b)| ≤ ‖e‖ * √(∑ b, g b ^ 2) := by
  have hnorm : ‖e‖ * √(∑ b, g b ^ 2) = √(∑ a, ∑ b, (e a * g b) ^ 2) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hnorm]
  have h1 := pair_le_sqrt (fun a b => e a * g b) p hp
  have h2 := pair_le_sqrt (fun a b => e a * g b) (fun a b => - p a b)
    (by simpa only [neg_sq] using hp)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : ∑ a, ∑ b, e a * (g b * p a b) = -∑ a, ∑ b, e a * g b * (- p a b) := by
      simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, mul_assoc]
    rw [this]
    linarith
  · simpa only [mul_assoc] using h1

/-- A small `L¹` error absorbs the derivative of its cutoff, against a tensor test field. -/
theorem cutoff_error {Ω : Set (E d)} {ζ : E d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    {w u : E d → E d}
    (hwu : Integrable (fun x => w x - u x) volume) {M q : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hg : ∀ x, √(∑ j, coordDeriv ζ j x ^ 2) ≤ M) (Φ : SymUnitTensorField d Ω)
    (herr : (∫⁻ x, ‖w x - u x‖ₑ) ≤ ENNReal.ofReal (q / (M + 1))) :
    ‖∑ a, ∑ b, ∫ x, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)‖ ≤ q := by
  have hint (a b : Fin d) : Integrable
      (fun x => (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)) volume := by
    have h1 : Integrable (fun x => (w x - u x) a) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp hwu
    exact integrable_mul_cont h1 ((continuous_coordDeriv_of_contDiff hζ b).mul
      (Φ.contDiff_one a b).continuous)
      ((Φ.compact a b).mul_left)
  have hsum : (∑ a, ∑ b, ∫ x, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)) =
      ∫ x, ∑ a, ∑ b, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x) := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hint a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hint a b)]
  have hpoint (x : E d) : |∑ a, ∑ b, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)| ≤
      M * ‖w x - u x‖ := by
    have h := pairing_error_le (w x - u x) (fun b => coordDeriv ζ b x)
      (fun a b => Φ.val a b x) (Φ.bound x)
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
  have hprod : M * (q / (M + 1)) ≤ q := by
    have hden : 0 < M + 1 := by positivity
    have hfrac : 0 ≤ q / (M + 1) := div_nonneg hq hden.le
    have he : (M + 1) * (q / (M + 1)) = q := by field_simp
    nlinarith
  rw [hsum]
  have hb : ‖∫ x, ∑ a, ∑ b, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)‖ₑ ≤
      ENNReal.ofReal q := by
    calc
      ‖∫ x, ∑ a, ∑ b, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)‖ₑ ≤
          ∫⁻ x, ‖∑ a, ∑ b, (w x a - u x a) * (coordDeriv ζ b x * Φ.val a b x)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal M * ‖w x - u x‖ₑ := by
            apply lintegral_mono
            intro x
            dsimp only
            rw [← ofReal_norm, Real.norm_eq_abs, ← ofReal_norm (w x - u x), ← ENNReal.ofReal_mul hM]
            exact ENNReal.ofReal_le_ofReal (hpoint x)
      _ = ENNReal.ofReal M * (∫⁻ x, ‖w x - u x‖ₑ) :=
            lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (q / (M + 1)) := mul_le_mul' le_rfl herr
      _ ≤ ENNReal.ofReal q := by
            rw [← ENNReal.ofReal_mul hM]
            exact ENNReal.ofReal_le_ofReal hprod
  exact (ENNReal.ofReal_le_ofReal_iff hq).mp (by simpa only [ofReal_norm] using hb)

end AnalysisBase.BoundedVariation.DeformationStrict
