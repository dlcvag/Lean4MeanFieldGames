/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.NormIntegralSq
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralMatrixIsometry
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.SDECoefficients

/-!
# The `L²` estimate behind the uniqueness of solutions of SDEs

Øksendal, *Stochastic Differential Equations*, proof of Theorem 5.2.1 (p. 71): if two processes
`W₁` and `W₂` are, coordinate by coordinate and almost surely,
`W_k = Z + ∫_0^t b(s, Y_k(s)) ds + ∫_0^t σ(s, Y_k(s)) dB_s`, then the Lipschitz condition (5.2.2)
gives `E|W₁ - W₂|² ≤ 2 (1 + T) D² ∫_0^t E|Y₁(s) - Y₂(s)|² ds` for `t ≤ T`.

The proof goes through a general estimate for a process `W` that is, coordinate by coordinate,
`W_i = ∫_0^t a_i ds + ∑_j ∫_0^t γ_ij dB_j` almost surely: since `(x + y)² ≤ 2x² + 2y²`, the
Cauchy–Schwarz inequality for the drift and the Itô isometry for the sum of the integrals against
the coordinates of `B` give `E|W|² ≤ 2t E∫_0^t |a|² + 2 ∑_{i,j} E∫_0^t γ_ij²`.

All expectations are lower Lebesgue integrals of `‖·‖ₑ²` or of `ENNReal.ofReal (·²)`, so that no
junk value of a Bochner integral enters the statements.

## Main results

* `AnalysisBase.Stochastic.lintegral_ofReal_sq_sum_itoIntegral`: the Itô isometry for a sum over the
  coordinates of `B`, as lower integrals.
* `AnalysisBase.Stochastic.lintegral_norm_sq_le_of_ae_eq_integral_add_itoIntegral`:
  `E|W|² ≤ 2t E∫_0^t |a|² + 2 ∑_{i,j} E∫_0^t γ_ij²` for `W = ∫_0^t a ds + ∫_0^t γ dB`.
* `AnalysisBase.Stochastic.lintegral_norm_sub_sq_le_of_sde`: the estimate of Øksendal's proof of
  Theorem 5.2.1, `E|W₁ - W₂|² ≤ 2 (1 + T) D² ∫_0^t E|Y₁(s) - Y₂(s)|² ds`.
* `AnalysisBase.Stochastic.lintegral_norm_sub_sq_le_of_sde_growth`: the estimate of a step of the
  Picard iteration, `E|W - Z|² ≤ 2 (1 + T) C² ∫_0^t E(1 + |Y(s)|)² ds`, from (5.2.1).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- For a real number, `‖x‖ₑ² = x²`. -/
private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- For a point of `ℝⁿ`, `‖x‖ₑ² = ∑ᵢ xᵢ²`. -/
private lemma enorm_sq_eq_sum_ofReal {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ₑ ^ 2 = ∑ i, ENNReal.ofReal (x i ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]

/-- The pointwise inequality `(a + b)² ≤ 2 a² + 2 b²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_add_le' (a b : ℝ) :
    ENNReal.ofReal ((a + b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  have h : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc ENNReal.ofReal ((a + b) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- **The Cauchy–Schwarz inequality for a finite measure, with lower integrals**:
`(∫ f)² ≤ μ(univ) ∫ f²`, with no integrability hypothesis (if `f²` is not integrable, the right
side is infinite unless `μ = 0`). -/
private lemma ofReal_sq_integral_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ∞
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · rw [h, ENNReal.mul_top (Measure.measure_univ_ne_zero.2 hμ)]
      exact le_top
  · have hint : Integrable (fun x ↦ f x ^ 2) μ :=
      ⟨hf.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
        (lt_top_iff_ne_top.2 h)⟩
    calc ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2)
        ≤ ENNReal.ofReal (μ.real Set.univ * ∫ x, f x ^ 2 ∂μ) :=
          ENNReal.ofReal_le_ofReal (AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul hf hint)
      _ = μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg _)]

/-- Finite sums commute with iterated lower integrals of jointly measurable functions. -/
private lemma sum_lintegral_lintegral {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (s : Finset ι)
    {μ : Measure ℝ≥0} [SFinite μ] {P : Measure Ω} {F : ι → ℝ≥0 → Ω → ℝ≥0∞}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) :
    ∑ i ∈ s, ∫⁻ ω, ∫⁻ r, F i r ω ∂μ ∂P = ∫⁻ ω, ∫⁻ r, ∑ i ∈ s, F i r ω ∂μ ∂P := by
  rw [← lintegral_finsetSum]
  · refine lintegral_congr fun ω ↦ ?_
    rw [lintegral_finsetSum]
    intro i _
    exact (hF i).comp measurable_prodMk_right
  · intro i _
    exact (hF i).lintegral_prod_left

/-- Lebesgue measure on `[0, t]` has total mass `t`. -/
private lemma timeVolume_zero_univ (t : ℝ≥0) : timeVolume 0 t Set.univ = t := by
  rw [timeVolume_univ, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- Lebesgue measure on `[0, t]` is at most Lebesgue measure on `[0, T]` when `t ≤ T`. -/
lemma timeVolume_zero_mono {t T : ℝ≥0} (ht : t ≤ T) : timeVolume 0 t ≤ timeVolume 0 T := by
  rw [timeVolume_eq_restrict le_rfl ht]
  exact Measure.restrict_le_self

/-- Iterated lower integrals of `c f + d g` split, for a jointly measurable `f` and finite
constants `c` and `d`. -/
lemma lintegral_lintegral_const_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure ℝ≥0} [SFinite μ] {P : Measure Ω} {f g : ℝ≥0 → Ω → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) {c d : ℝ≥0∞} (hc : c ≠ ∞) (hd : d ≠ ∞) :
    ∫⁻ ω, ∫⁻ s, (c * f s ω + d * g s ω) ∂μ ∂P =
      c * ∫⁻ ω, ∫⁻ s, f s ω ∂μ ∂P + d * ∫⁻ ω, ∫⁻ s, g s ω ∂μ ∂P := by
  have h : ∀ ω, ∫⁻ s, (c * f s ω + d * g s ω) ∂μ =
      c * ∫⁻ s, f s ω ∂μ + d * ∫⁻ s, g s ω ∂μ := fun ω ↦ by
    have hfω : Measurable fun s ↦ f s ω := hf.comp measurable_prodMk_right
    rw [lintegral_add_left' (hfω.const_mul c).aemeasurable, lintegral_const_mul' _ _ hc,
      lintegral_const_mul' _ _ hd]
  rw [lintegral_congr h, lintegral_add_left' (hf.lintegral_prod_left.const_mul c).aemeasurable,
    lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hd]

/-- The pointwise form of the conditions (5.2.1) and (5.2.2) used in the estimates: if
`|p| + |q| ≤ D r`, with `|q|² = ∑_{i,j} q_ij²`, then `2t |p|² + 2 |q|² ≤ 2 (1 + T) D² r²` for
`t ≤ T`. -/
private lemma two_mul_enorm_sq_add_le_of_le {n m : ℕ} {t T : ℝ≥0} (ht : t ≤ T) {D r : ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {q : Fin n → Fin m → ℝ}
    (h : ‖p‖ + Real.sqrt (∑ i, ∑ j, q i j ^ 2) ≤ D * r) :
    2 * (t : ℝ≥0∞) * ‖p‖ₑ ^ 2 + 2 * ∑ i, ∑ j, ‖q i j‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (1 + T) * D ^ 2) * ENNReal.ofReal (r ^ 2) := by
  set S := ∑ i, ∑ j, q i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hpq : ‖p‖ ^ 2 + S ≤ D ^ 2 * r ^ 2 := by
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
    have h0 : 0 ≤ ‖p‖ + Real.sqrt S := by positivity
    calc ‖p‖ ^ 2 + S = ‖p‖ ^ 2 + Real.sqrt S ^ 2 := by rw [hsq]
      _ ≤ (‖p‖ + Real.sqrt S) ^ 2 := by nlinarith [norm_nonneg p, Real.sqrt_nonneg S]
      _ ≤ (D * r) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = D ^ 2 * r ^ 2 := by ring
  have htT : (t : ℝ) ≤ T := ht
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hreal : 2 * (t : ℝ) * ‖p‖ ^ 2 + 2 * S ≤ 2 * (1 + T) * D ^ 2 * r ^ 2 := by
    have h1 : 2 * (t : ℝ) * ‖p‖ ^ 2 + 2 * S ≤ 2 * (1 + T) * (‖p‖ ^ 2 + S) := by
      nlinarith [mul_nonneg (sub_nonneg.2 htT) (sq_nonneg ‖p‖), mul_nonneg hT0 hS0,
        sq_nonneg ‖p‖]
    calc 2 * (t : ℝ) * ‖p‖ ^ 2 + 2 * S ≤ 2 * (1 + T) * (‖p‖ ^ 2 + S) := h1
      _ ≤ 2 * (1 + T) * (D ^ 2 * r ^ 2) := by gcongr
      _ = 2 * (1 + T) * D ^ 2 * r ^ 2 := by ring
  have hq : ∑ i, ∑ j, ‖q i j‖ₑ ^ 2 = ENNReal.ofReal S := by
    rw [hS, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ ↦ enorm_sq_eq_ofReal_sq _
  have hp : ‖p‖ₑ ^ 2 = ENNReal.ofReal (‖p‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  calc 2 * (t : ℝ≥0∞) * ‖p‖ₑ ^ 2 + 2 * ∑ i, ∑ j, ‖q i j‖ₑ ^ 2
      = ENNReal.ofReal (2 * t * ‖p‖ ^ 2 + 2 * S) := by
        rw [hq, hp, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (2 * (1 + T) * D ^ 2 * r ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * (1 + T) * D ^ 2) * ENNReal.ofReal (r ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity)]

/-- The pointwise form of the Lipschitz condition (5.2.2) used in the estimate: if
`|p| + |q| ≤ D |d|`, with `|q|² = ∑_{i,j} q_ij²`, then `2t |p|² + 2 |q|² ≤ 2 (1 + T) D² |d|²` for
`t ≤ T`. -/
private lemma two_mul_enorm_sq_add_le {n m : ℕ} {t T : ℝ≥0} (ht : t ≤ T) {D : ℝ}
    {p d : EuclideanSpace ℝ (Fin n)} {q : Fin n → Fin m → ℝ}
    (h : ‖p‖ + Real.sqrt (∑ i, ∑ j, q i j ^ 2) ≤ D * ‖d‖) :
    2 * (t : ℝ≥0∞) * ‖p‖ₑ ^ 2 + 2 * ∑ i, ∑ j, ‖q i j‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (1 + T) * D ^ 2) * ‖d‖ₑ ^ 2 := by
  refine (two_mul_enorm_sq_add_le_of_le ht h).trans_eq ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

end Helpers

/-- **The Itô isometry for a sum over the coordinates, as lower integrals**: for an
`m`-dimensional Brownian motion `B` for `ℱ` and `v_j ∈ V(S, T)`,
`E[(∑_j ∫_S^T v_j dB_j)²] = ∑_j E[∫_S^T v_j² dt]`. -/
theorem lintegral_ofReal_sq_sum_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {S T : ℝ≥0} {v : Fin m → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ j, Measurable (Function.uncurry (v j))) (hva : ∀ j, Adapted ℱ (v j))
    (hv : ∀ j, MemLp (Function.uncurry (v j)) 2 ((timeVolume S T).prod P)) :
    ∫⁻ ω, ENNReal.ofReal ((∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω) ^ 2) ∂P =
      ∑ j, ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (v j t ω ^ 2) ∂(timeVolume S T) ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hM : MemLp (fun ω ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω) 2 P :=
    memLp_finsetSum _ fun j _ ↦ Lp.memLp _
  rw [← ofReal_integral_eq_lintegral_ofReal hM.integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _),
    integral_sq_sum_itoIntegral hB hvm hva hv,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      integral_nonneg fun ω ↦ integral_nonneg fun t ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∫ ω, ∫ t, v j t ω ^ 2 ∂(timeVolume S T) ∂P =
      ∫ p, Function.uncurry (v j) p ^ 2 ∂((timeVolume S T).prod P) :=
    (integral_prod_symm _ (hv j).integrable_sq).symm
  have h2 : ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (v j t ω ^ 2) ∂(timeVolume S T) ∂P =
      ∫⁻ p, ENNReal.ofReal (Function.uncurry (v j) p ^ 2) ∂((timeVolume S T).prod P) :=
    (lintegral_prod_symm _ ((hvm j).pow_const 2).ennreal_ofReal.aemeasurable).symm
  rw [h1, h2, ofReal_integral_eq_lintegral_ofReal (hv j).integrable_sq
    (ae_of_all _ fun p ↦ sq_nonneg _)]

/-- **The `L²` estimate of an Itô process on `[0, t]`** (Øksendal, proof of Theorem 5.2.1): let `B`
be an `m`-dimensional Brownian motion for `ℱ`, `a` a jointly measurable process in `ℝⁿ`, and
`γ_ij ∈ V(0, t)`. If, for each coordinate `i`, almost surely
`W_i = ∫_0^t a_i(s) ds + ∑_j ∫_0^t γ_ij dB_j`, then
`E|W|² ≤ 2t E∫_0^t |a|² + 2 ∑_{i,j} E∫_0^t γ_ij²`. -/
theorem lintegral_norm_sq_le_of_ae_eq_integral_add_itoIntegral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P) {t : ℝ≥0}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (ha : Measurable (Function.uncurry a))
    {γ : ℝ≥0 → Ω → Fin n → Fin m → ℝ}
    (hγm : ∀ i j, Measurable (Function.uncurry fun s ω ↦ γ s ω i j))
    (hγa : ∀ i j, Adapted ℱ fun s ω ↦ γ s ω i j)
    (hγ : ∀ i j, MemLp (Function.uncurry fun s ω ↦ γ s ω i j) 2 ((timeVolume 0 t).prod P))
    {W : Ω → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ i, (fun ω ↦ W ω i) =ᵐ[P] fun ω ↦ ∫ s, a s ω i ∂(timeVolume 0 t) +
      ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ γ s ω i j) ω) :
    ∫⁻ ω, ‖W ω‖ₑ ^ 2 ∂P ≤ 2 * t * ∫⁻ ω, ∫⁻ s, ‖a s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P +
      2 * ∫⁻ ω, ∫⁻ s, ∑ i, ∑ j, ‖γ s ω i j‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hai : ∀ i, Measurable (Function.uncurry fun s ω ↦ a s ω i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ha
  have hai2 : ∀ i, Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (a s ω i ^ 2)) :=
    fun i ↦ ((hai i).pow_const 2).ennreal_ofReal
  have hγ2 : ∀ i j, Measurable (Function.uncurry fun s ω ↦ ENNReal.ofReal (γ s ω i j ^ 2)) :=
    fun i j ↦ ((hγm i j).pow_const 2).ennreal_ofReal
  have hM : ∀ i, AEMeasurable (fun ω ↦ ENNReal.ofReal
      ((∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ γ s ω i j) ω) ^ 2)) P :=
    fun i ↦ ((Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Lp.aestronglyMeasurable _).aemeasurable).pow_const 2).ennreal_ofReal
  -- the pointwise bound, from `(x + y)² ≤ 2x² + 2y²` and Cauchy–Schwarz for the drift
  have hpt : ∀ᵐ ω ∂P, ‖W ω‖ₑ ^ 2 ≤ ∑ i, (2 * (t * ∫⁻ s, ENNReal.ofReal (a s ω i ^ 2)
      ∂(timeVolume 0 t)) + 2 * ENNReal.ofReal
        ((∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ γ s ω i j) ω) ^ 2)) := by
    filter_upwards [ae_all_iff.2 hW] with ω hω
    rw [enorm_sq_eq_sum_ofReal]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hω i]
    refine (ofReal_sq_add_le' _ _).trans ?_
    gcongr
    calc ENNReal.ofReal ((∫ s, a s ω i ∂(timeVolume 0 t)) ^ 2)
        ≤ timeVolume 0 t Set.univ * ∫⁻ s, ENNReal.ofReal (a s ω i ^ 2) ∂(timeVolume 0 t) :=
          ofReal_sq_integral_le ((hai i).comp measurable_prodMk_right).aestronglyMeasurable
      _ = t * ∫⁻ s, ENNReal.ofReal (a s ω i ^ 2) ∂(timeVolume 0 t) := by
          rw [timeVolume_zero_univ]
  calc ∫⁻ ω, ‖W ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∑ i, (2 * (t * ∫⁻ s, ENNReal.ofReal (a s ω i ^ 2) ∂(timeVolume 0 t)) +
          2 * ENNReal.ofReal ((∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
            (fun s ω ↦ γ s ω i j) ω) ^ 2)) ∂P := lintegral_mono_ae hpt
    _ = ∑ i, (2 * (t * ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (a s ω i ^ 2) ∂(timeVolume 0 t) ∂P) +
          2 * ∫⁻ ω, ENNReal.ofReal ((∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
            (fun s ω ↦ γ s ω i j) ω) ^ 2) ∂P) := by
        rw [lintegral_finsetSum']
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_add_left' ((((hai2 i).lintegral_prod_left).const_mul _).const_mul
              2).aemeasurable, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        · intro i _
          exact (((((hai2 i).lintegral_prod_left).const_mul _).const_mul 2).aemeasurable.add
            ((hM i).const_mul 2))
    _ = 2 * t * ∫⁻ ω, ∫⁻ s, ‖a s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P +
          2 * ∫⁻ ω, ∫⁻ s, ∑ i, ∑ j, ‖γ s ω i j‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          mul_assoc, sum_lintegral_lintegral _ hai2]
        congr 2
        · congr 1
          refine lintegral_congr fun ω ↦ lintegral_congr fun s ↦ ?_
          rw [enorm_sq_eq_sum_ofReal]
        · simp_rw [lintegral_ofReal_sq_sum_itoIntegral hB (hγm _) (hγa _) (hγ _)]
          rw [Finset.sum_congr rfl fun i _ ↦ sum_lintegral_lintegral _ (hγ2 i),
            sum_lintegral_lintegral _ fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦ hγ2 i j]
          refine lintegral_congr fun ω ↦ lintegral_congr fun s ↦ ?_
          simp_rw [enorm_sq_eq_ofReal_sq]

/-- **The `L²` estimate of Øksendal's proof of Theorem 5.2.1** (p. 71): let `B` be an
`m`-dimensional Brownian motion for `ℱ`, and let `b` and `σ` be measurable, with linear growth
(5.2.1) and Lipschitz (5.2.2) in `x` for `t ≤ T`. Let `Y₁`, `Y₂` be jointly measurable adapted
processes with `E ∫_0^T |Y_k|² dt < ∞` (5.2.5). If, for some `t ≤ T`, `W_k` is almost surely
`Z + ∫_0^t b(s, Y_k(s)) ds + ∫_0^t σ(s, Y_k(s)) dB_s`, coordinate by coordinate, then
`E|W₁ - W₂|² ≤ 2 (1 + T) D² ∫_0^t E|Y₁(s) - Y₂(s)|² ds`. -/
theorem lintegral_norm_sub_sq_le_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY₁ : Measurable (Function.uncurry Y₁)) (hY₁a : Adapted ℱ Y₁)
    (hY₁2 : ∫⁻ ω, ∫⁻ t, ‖Y₁ t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hY₂ : Measurable (Function.uncurry Y₂)) (hY₂a : Adapted ℱ Y₂)
    (hY₂2 : ∫⁻ ω, ∫⁻ t, ‖Y₂ t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    {t : ℝ≥0} (ht : t ≤ T) {W₁ W₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hW₁ : ∀ i, (fun ω ↦ W₁ ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (Y₁ s ω) i ∂(timeVolume 0 t) +
      ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₁ s ω) i j) ω)
    (hW₂ : ∀ i, (fun ω ↦ W₂ ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (Y₂ s ω) i ∂(timeVolume 0 t) +
      ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₂ s ω) i j) ω) :
    ∫⁻ ω, ‖W₁ ω - W₂ ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
      ∫⁻ s, ∫⁻ ω, ‖Y₁ s ω - Y₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  -- the coordinates of the coefficients, and their growth
  have hbi : ∀ i, Measurable (Function.uncurry fun s x ↦ b s x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  have hσi : ∀ i j, Measurable (Function.uncurry fun s x ↦ σ s x i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hbC : ∀ i, ∀ s ≤ T, ∀ x, |b s x i| ≤ C * (1 + ‖x‖) := fun i s hs x ↦ by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le (b s x) i).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans (hC s hs x)
  have hσC : ∀ i j, ∀ s ≤ T, ∀ x, |σ s x i j| ≤ C * (1 + ‖x‖) := fun i j s hs x ↦ by
    refine (Real.abs_le_sqrt ?_).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC s hs x))
    exact (Finset.single_le_sum (f := fun j ↦ σ s x i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ s x i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  -- (5.2.5) on `[0, t]`
  have hY₁t : ∫⁻ ω, ∫⁻ s, ‖Y₁ s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono' (timeVolume_zero_mono ht) le_rfl)
      hY₁2
  have hY₂t : ∫⁻ ω, ∫⁻ s, ‖Y₂ s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono' (timeVolume_zero_mono ht) le_rfl)
      hY₂2
  -- the coefficients along `Y₁` and `Y₂` lie in `V(0, t)`
  have hb₁ : ∀ i, MemLp (Function.uncurry fun s ω ↦ b s (Y₁ s ω) i) 2
      ((timeVolume 0 t).prod P) := fun i ↦
    memLp_comp_process_of_le (hbi i) hY₁ (fun s hs x ↦ hbC i s (hs.trans ht) x) hY₁t
  have hb₂ : ∀ i, MemLp (Function.uncurry fun s ω ↦ b s (Y₂ s ω) i) 2
      ((timeVolume 0 t).prod P) := fun i ↦
    memLp_comp_process_of_le (hbi i) hY₂ (fun s hs x ↦ hbC i s (hs.trans ht) x) hY₂t
  have hσ₁ : ∀ i j, MemLp (Function.uncurry fun s ω ↦ σ s (Y₁ s ω) i j) 2
      ((timeVolume 0 t).prod P) := fun i j ↦
    memLp_comp_process_of_le (hσi i j) hY₁ (fun s hs x ↦ hσC i j s (hs.trans ht) x) hY₁t
  have hσ₂ : ∀ i j, MemLp (Function.uncurry fun s ω ↦ σ s (Y₂ s ω) i j) 2
      ((timeVolume 0 t).prod P) := fun i j ↦
    memLp_comp_process_of_le (hσi i j) hY₂ (fun s hs x ↦ hσC i j s (hs.trans ht) x) hY₂t
  have hγm : ∀ i j, Measurable (Function.uncurry fun s ω ↦
      σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) := fun i j ↦
    (measurable_uncurry_comp_process (hσi i j) hY₁).sub
      (measurable_uncurry_comp_process (hσi i j) hY₂)
  have hγa : ∀ i j, Adapted ℱ fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j := fun i j s ↦
    (adapted_comp_process (hσi i j) hY₁a s).sub (adapted_comp_process (hσi i j) hY₂a s)
  have hγL : ∀ i j, MemLp (Function.uncurry fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) 2
      ((timeVolume 0 t).prod P) := fun i j ↦ (hσ₁ i j).sub (hσ₂ i j)
  have ha : Measurable (Function.uncurry fun s ω ↦ b s (Y₁ s ω) - b s (Y₂ s ω)) :=
    (hb.comp (measurable_fst.prodMk hY₁)).sub (hb.comp (measurable_fst.prodMk hY₂))
  -- the difference is an Itô process on `[0, t]`, coordinate by coordinate
  have hW : ∀ i, (fun ω ↦ (W₁ ω - W₂ ω) i) =ᵐ[P] fun ω ↦
      ∫ s, (b s (Y₁ s ω) - b s (Y₂ s ω)) i ∂(timeVolume 0 t) +
      ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
        (fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) ω := by
    intro i
    have hdB : ∀ j, (fun ω ↦
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₁ s ω) i j) ω -
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₂ s ω) i j) ω) =ᵐ[P]
        itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
          (fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) := by
      intro j
      have hBj := hB.isFilteredPreBrownianReal_coord j
      have hm₁ := measurable_uncurry_comp_process (hσi i j) hY₁
      have hm₂ := measurable_uncurry_comp_process (hσi i j) hY₂
      have ha₁ := adapted_comp_process (hσi i j) hY₁a
      have ha₂ := adapted_comp_process (hσi i j) hY₂a
      have hlin : itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₁ s ω) i j) =
          itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
            (fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) +
          itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₂ s ω) i j) := by
        have h := itoIntegral_const_mul_add hBj (S := 0) (hγm i j) (hγa i j) (hγL i j) hm₂ ha₂
          (hσ₂ i j) 1
        rw [one_smul] at h
        rw [← h]
        congr 1
        funext s ω
        ring
      filter_upwards [itoIntegralW_ae_eq_itoIntegral hBj (zero_le : (0 : ℝ≥0) ≤ t) hm₁ ha₁
          (hσ₁ i j), itoIntegralW_ae_eq_itoIntegral hBj (zero_le : (0 : ℝ≥0) ≤ t) hm₂ ha₂
          (hσ₂ i j), Lp.coeFn_add (itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
            (fun s ω ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j))
          (itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y₂ s ω) i j))]
        with ω h₁ h₂ h₃
      rw [h₁, h₂, hlin, h₃, Pi.add_apply]
      ring
    have hint₁ : ∀ᵐ ω ∂P, Integrable (fun s ↦ b s (Y₁ s ω) i) (timeVolume 0 t) :=
      ((hb₁ i).integrable one_le_two).prod_left_ae
    have hint₂ : ∀ᵐ ω ∂P, Integrable (fun s ↦ b s (Y₂ s ω) i) (timeVolume 0 t) :=
      ((hb₂ i).integrable one_le_two).prod_left_ae
    filter_upwards [hW₁ i, hW₂ i, hint₁, hint₂, ae_all_iff.2 hdB] with ω e₁ e₂ i₁ i₂ hd
    simp only [PiLp.sub_apply]
    rw [e₁, e₂, integral_sub i₁ i₂, ← Finset.sum_congr rfl fun j _ ↦ hd j,
      Finset.sum_sub_distrib]
    ring
  refine (lintegral_norm_sq_le_of_ae_eq_integral_add_itoIntegral hB ha
    (γ := fun s ω i j ↦ σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j) hγm hγa hγL hW).trans ?_
  have hm1 : Measurable (Function.uncurry fun s ω ↦ ‖b s (Y₁ s ω) - b s (Y₂ s ω)‖ₑ ^ 2) :=
    ha.enorm.pow_const 2
  calc 2 * (t : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s, ‖b s (Y₁ s ω) - b s (Y₂ s ω)‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P +
        2 * ∫⁻ ω, ∫⁻ s, ∑ i, ∑ j, ‖σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j‖ₑ ^ 2
          ∂(timeVolume 0 t) ∂P
      = ∫⁻ ω, ∫⁻ s, (2 * (t : ℝ≥0∞) * ‖b s (Y₁ s ω) - b s (Y₂ s ω)‖ₑ ^ 2 +
          2 * ∑ i, ∑ j, ‖σ s (Y₁ s ω) i j - σ s (Y₂ s ω) i j‖ₑ ^ 2) ∂(timeVolume 0 t) ∂P :=
        (lintegral_lintegral_const_mul_add hm1
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
          ENNReal.ofNat_ne_top).symm
    _ ≤ ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (2 * (1 + T) * D ^ 2) * ‖Y₁ s ω - Y₂ s ω‖ₑ ^ 2
          ∂(timeVolume 0 t) ∂P := by
        refine lintegral_mono fun ω ↦ lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_mem measurableSet_Icc :
          ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t)] with s hs
        exact two_mul_enorm_sq_add_le ht (hD s (hs.2.trans ht) _ _)
    _ = ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
          ∫⁻ s, ∫⁻ ω, ‖Y₁ s ω - Y₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap (((hY₁.comp measurable_swap).sub
          (hY₂.comp measurable_swap)).enorm.pow_const 2).aemeasurable


/-- **The `L²` estimate of a step of the Picard iteration** (Øksendal, proof of Theorem 5.2.1,
(5.2.13)): let `B` be an `m`-dimensional Brownian motion for `ℱ`, and let `b` and `σ` be
measurable, with linear growth (5.2.1) for `t ≤ T`. Let `Y` be a jointly measurable adapted process
with `E ∫_0^T |Y|² dt < ∞` (5.2.5). If, for some `t ≤ T`, `W` is almost surely
`Z + ∫_0^t b(s, Y(s)) ds + ∫_0^t σ(s, Y(s)) dB_s`, coordinate by coordinate, then
`E|W - Z|² ≤ 2 (1 + T) C² ∫_0^t E(1 + |Y(s)|)² ds`. -/
theorem lintegral_norm_sub_sq_le_of_sde_growth {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    {t : ℝ≥0} (ht : t ≤ T) {W : Ω → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ i, (fun ω ↦ W ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
      ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω) :
    ∫⁻ ω, ‖W ω - Z ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
      ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 t) := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hσi : ∀ i j, Measurable (Function.uncurry fun s x ↦ σ s x i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hσC : ∀ i j, ∀ s ≤ T, ∀ x, |σ s x i j| ≤ C * (1 + ‖x‖) := fun i j s hs x ↦ by
    refine (Real.abs_le_sqrt ?_).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC s hs x))
    exact (Finset.single_le_sum (f := fun j ↦ σ s x i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, σ s x i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hYt : ∫⁻ ω, ∫⁻ s, ‖Y s ω‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono' (timeVolume_zero_mono ht) le_rfl)
      hY2
  have hσm : ∀ i j, Measurable (Function.uncurry fun s ω ↦ σ s (Y s ω) i j) := fun i j ↦
    measurable_uncurry_comp_process (hσi i j) hY
  have hσa : ∀ i j, Adapted ℱ fun s ω ↦ σ s (Y s ω) i j := fun i j ↦
    adapted_comp_process (hσi i j) hYa
  have hσL : ∀ i j, MemLp (Function.uncurry fun s ω ↦ σ s (Y s ω) i j) 2
      ((timeVolume 0 t).prod P) := fun i j ↦
    memLp_comp_process_of_le (hσi i j) hY (fun s hs x ↦ hσC i j s (hs.trans ht) x) hYt
  have ha : Measurable (Function.uncurry fun s ω ↦ b s (Y s ω)) :=
    hb.comp (measurable_fst.prodMk hY)
  have hW' : ∀ i, (fun ω ↦ (W ω - Z ω) i) =ᵐ[P] fun ω ↦
      ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
      ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω := by
    intro i
    filter_upwards [hW i, ae_all_iff.2 fun j ↦ itoIntegralW_ae_eq_itoIntegral
      (hB.isFilteredPreBrownianReal_coord j) (zero_le : (0 : ℝ≥0) ≤ t) (hσm i j) (hσa i j)
      (hσL i j)] with ω e hd
    simp only [PiLp.sub_apply]
    rw [e, Finset.sum_congr rfl fun j _ ↦ hd j]
    ring
  refine (lintegral_norm_sq_le_of_ae_eq_integral_add_itoIntegral hB ha
    (γ := fun s ω i j ↦ σ s (Y s ω) i j) hσm hσa hσL hW').trans ?_
  have hm1 : Measurable (Function.uncurry fun s ω ↦ ‖b s (Y s ω)‖ₑ ^ 2) :=
    ha.enorm.pow_const 2
  calc 2 * (t : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s, ‖b s (Y s ω)‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P +
        2 * ∫⁻ ω, ∫⁻ s, ∑ i, ∑ j, ‖σ s (Y s ω) i j‖ₑ ^ 2 ∂(timeVolume 0 t) ∂P
      = ∫⁻ ω, ∫⁻ s, (2 * (t : ℝ≥0∞) * ‖b s (Y s ω)‖ₑ ^ 2 +
          2 * ∑ i, ∑ j, ‖σ s (Y s ω) i j‖ₑ ^ 2) ∂(timeVolume 0 t) ∂P :=
        (lintegral_lintegral_const_mul_add hm1
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
          ENNReal.ofNat_ne_top).symm
    _ ≤ ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
          ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂(timeVolume 0 t) ∂P := by
        refine lintegral_mono fun ω ↦ lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_mem measurableSet_Icc :
          ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t)] with s hs
        exact two_mul_enorm_sq_add_le_of_le ht (hC s (hs.2.trans ht) _)
    _ = ENNReal.ofReal (2 * (1 + T) * C ^ 2) *
          ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖Y s ω‖) ^ 2) ∂P ∂(timeVolume 0 t) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap (((measurable_const.add
          (hY.comp measurable_swap).norm).pow_const 2).ennreal_ofReal).aemeasurable

end AnalysisBase.Stochastic
