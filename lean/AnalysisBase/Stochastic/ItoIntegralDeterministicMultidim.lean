/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BrownianClosedSpan
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralMatrixIsometry
import AnalysisBase.Stochastic.LinearFilteringGaussian
import AnalysisBase.Stochastic.ProductRuleExpectation

/-! # Integrals of deterministic functions against a multidimensional Brownian motion

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1, the multidimensional
Kalman–Bucy filter. Let `W` be a `q`-dimensional Brownian motion for a filtration `ℱ`, and for a
deterministic `φ : [0, ∞) → ℝ^q` let `∑_a ∫_0^t φ_a dW_a` be the integral against `W`, as in
Definition 3.3.1. The noise terms of the linear filtering problem are integrals of this kind,
against the vector `(U, V)` of all the noises.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.of_injective`: some of the coordinates of a
  Brownian motion for `ℱ` form a Brownian motion for `ℱ`.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.integral_coord_mul_coord_eq_zero`:
  `E[W_a(s) W_b(t)] = 0` for `a ≠ b`.
* `AnalysisBase.Stochastic.integral_sum_itoIntegral_mul_sum_itoIntegral`: the Itô isometry,
  `E[(∑_a ∫_0^T φ_a dW_a) (∑_a ∫_0^T ψ_a dW_a)] = ∫_0^T φ · ψ ds`.
* `AnalysisBase.Stochastic.integral_mul_sum_itoIntegral_sub_eq_zero`: the increments of the
  integral after `s` are orthogonal to `ℱ_s`.
* `AnalysisBase.Stochastic.integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral`: the product
  rule in expectation for processes `Yⁱ_t = yⁱ + ∫_0^t uⁱ ds + ∑_a ∫_0^t φⁱ_a dW_a`.
* `AnalysisBase.Stochastic.memLp_of_ae_eq_add_integral_add_sum_itoIntegral`,
  `AnalysisBase.Stochastic.exists_integral_sq_le_of_ae_eq_add_integral_add_sum_itoIntegral`: such
  a process is square integrable, with `E[Y_t²]` bounded on bounded intervals.
* `AnalysisBase.Stochastic.integral_mul_eq_add_integral_add_of_ae_eq`:
  `E[ζ (y + ∫_0^b u ds + M)] = E[ζ y] + ∫_0^b E[ζ u_s] ds + E[ζ M]`.
* `AnalysisBase.Stochastic.integral_mul_eq_integral_mul_of_orthogonal`: `E[ζ Y_t] = E[ζ Y_r]` for
  `r ≤ t`, if `ζ` is measurable for `ℱ_r` and orthogonal to the drift on `[r, t]`.
* `AnalysisBase.Stochastic.itoIntegral_indicator_Iio`: `∫_0^T 1_{[0, b)} g dB = ∫_0^b g dB` for
  `b ≤ T` and a deterministic `g ∈ L²[0, T]`.
* `AnalysisBase.Stochastic.exists_density_integral_mul_itoIntegral`: for `ξ ∈ L²(P)` and a real
  Brownian motion `B`, there is a `g ∈ L²[0, T]` with `E[ξ ∫_0^t φ dB] = ∫_0^t φ g ds` for `t ≤ T`
  and all deterministic `φ ∈ L²[0, T]`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Some of the coordinates of a Brownian motion -/

/-- **Some of the coordinates of a Brownian motion form a Brownian motion**: if `W` is a
`q`-dimensional Brownian motion for `ℱ` and `e` is injective, then `U = (W_{e(1)}, …, W_{e(p)})` is
a `p`-dimensional Brownian motion for `ℱ`. -/
theorem IsFilteredPreBrownianMotion.of_injective {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {p q : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin q)}
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)} {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredPreBrownianMotion W ℱ P) {e : Fin p → Fin q} (he : Function.Injective e)
    (hU : ∀ t ω j, U t ω j = W t ω (e j)) : IsFilteredPreBrownianMotion U ℱ P := by
  -- the coordinates `e` of a vector
  have hem : Measurable fun x : EuclideanSpace ℝ (Fin q) ↦
      (WithLp.toLp 2 fun j ↦ x (e j) : EuclideanSpace ℝ (Fin p)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (e j)).continuous.measurable)
  refine ⟨⟨fun j ↦ ?_, ?_⟩, fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · have h := hW.isPreBrownianReal_coord (e j)
    have h1 : (fun t ω ↦ U t ω j - (0 : EuclideanSpace ℝ (Fin p)) j) =
        fun t ω ↦ W t ω (e j) - (0 : EuclideanSpace ℝ (Fin q)) (e j) := by
      funext t ω
      rw [hU]
      simp
    rw [h1]
    exact h
  · have h1 : (fun (j : Fin p) (ω : Ω) (t : ℝ≥0) ↦ U t ω j) = fun j ω t ↦ W t ω (e j) := by
      funext j ω t
      exact hU t ω j
    rw [h1]
    exact hW.iIndepFun_coord.precomp he
  · have h1 : U t = (fun x : EuclideanSpace ℝ (Fin q) ↦
        (WithLp.toLp 2 fun j ↦ x (e j) : EuclideanSpace ℝ (Fin p))) ∘ W t := by
      funext ω
      ext j
      simp [hU]
    rw [h1]
    exact hem.comp (hW.adapted t)
  · refine indep_of_indep_of_le_left (hW.indep_sub s t hst) (Measurable.comap_le ?_)
    have h1 : (fun ω ↦ U t ω - U s ω) = (fun x : EuclideanSpace ℝ (Fin q) ↦
        (WithLp.toLp 2 fun j ↦ x (e j) : EuclideanSpace ℝ (Fin p))) ∘
          fun ω ↦ W t ω - W s ω := by
      funext ω
      ext j
      simp [hU]
    rw [h1]
    exact hem.comp (comap_measurable _)

section Multidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {q : ℕ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin q)} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Distinct coordinates of a Brownian motion are uncorrelated**: `E[W_a(s) W_b(t)] = 0` for
`a ≠ b`. -/
theorem IsFilteredPreBrownianMotion.integral_coord_mul_coord_eq_zero
    (hW : IsFilteredPreBrownianMotion W ℱ P) {a b : Fin q} (hab : a ≠ b) (s t : ℝ≥0) :
    ∫ ω, W s ω a * W t ω b ∂P = 0 := by
  have ha := hW.isFilteredPreBrownianReal_coord a
  have hb := hW.isFilteredPreBrownianReal_coord b
  have hind : (fun ω ↦ W s ω a) ⟂ᵢ[P] fun ω ↦ W t ω b :=
    (hW.iIndepFun_coord.indepFun hab).comp (measurable_pi_apply s) (measurable_pi_apply t)
  rw [hind.integral_fun_mul_eq_mul_integral (ha.integrable_eval s).aestronglyMeasurable
    (hb.integrable_eval t).aestronglyMeasurable, ha.integral_eval, zero_mul]

/-- A coordinate of a Brownian motion is orthogonal to the integrals of deterministic functions
against the other coordinates: `E[W_a(s) ∫_0^t φ dW_b] = 0` for `a ≠ b`. -/
theorem IsFilteredPreBrownianMotion.integral_coord_mul_itoIntegral_eq_zero
    (hW : IsFilteredPreBrownianMotion W ℱ P) {a b : Fin q} (hab : a ≠ b) (s t : ℝ≥0)
    {φ : ℝ≥0 → ℝ} (hφ : MemLp φ 2 (timeVolume 0 t)) :
    ∫ ω, W s ω a * itoIntegral (fun s ω ↦ W s ω b) ℱ P 0 t (fun s _ ↦ φ s) ω ∂P = 0 :=
  integral_mul_itoIntegral_eq_zero_of_forall (hW.isFilteredPreBrownianReal_coord b) hφ
    ((hW.isFilteredPreBrownianReal_coord a).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    fun r _ ↦ hW.integral_coord_mul_coord_eq_zero hab s r

/-! ### The isometry and the orthogonality to the past -/

/-- A deterministic `g ∈ L²[0, T]` with a measurable representative is in `V(0, T)`. (The same as
the private `memV_of_deterministic_cls` of `AnalysisBase.Stochastic.BrownianClosedSpan`.) -/
private lemma memV_of_deterministic_mdim (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- The integral `∑_a ∫_0^t φ_a dW_a` is in `L²(P)`. -/
theorem memLp_sum_itoIntegral (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin q)) (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (t : ℝ≥0) (φ : ℝ≥0 → Fin q → ℝ) :
    MemLp (fun ω ↦ ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω) 2 P :=
  memLp_finsetSum _ fun _ _ ↦ Lp.memLp _

/-- **The Itô isometry for deterministic vector functions**: for a `q`-dimensional Brownian motion
`W` for `ℱ` and measurable `φ, ψ ∈ L²([0, T]; ℝ^q)`,
`E[(∑_a ∫_0^T φ_a dW_a) (∑_a ∫_0^T ψ_a dW_a)] = ∫_0^T ∑_a φ_a ψ_a ds`. -/
theorem integral_sum_itoIntegral_mul_sum_itoIntegral (hW : IsFilteredPreBrownianMotion W ℱ P)
    {T : ℝ≥0} {φ ψ : ℝ≥0 → Fin q → ℝ} (hφm : ∀ a, Measurable fun s ↦ φ s a)
    (hφ : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 T)) (hψm : ∀ a, Measurable fun s ↦ ψ s a)
    (hψ : ∀ a, MemLp (fun s ↦ ψ s a) 2 (timeVolume 0 T)) :
    ∫ ω, (∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 T (fun s _ ↦ φ s a) ω) *
        ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 T (fun s _ ↦ ψ s a) ω ∂P =
      ∫ s, ∑ a, φ s a * ψ s a ∂(timeVolume 0 T) := by
  have hint : ∀ a b, Integrable (fun ω ↦
      itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 T (fun s _ ↦ φ s a) ω *
        itoIntegral (fun s ω ↦ W s ω b) ℱ P 0 T (fun s _ ↦ ψ s b) ω) P := fun a b ↦
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint' : ∀ a, Integrable (fun s ↦ φ s a * ψ s a) (timeVolume 0 T) := fun a ↦
    (hφ a).integrable_mul (hψ a)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b,
    integral_finsetSum _ fun a _ ↦ hint' a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hBa := hW.isFilteredPreBrownianReal_coord a
  have := hBa.isGaussianProcess.isProbabilityMeasure
  rw [integral_finsetSum _ fun b _ ↦ hint a b, Finset.sum_eq_single a]
  · exact integral_itoIntegral_mul_itoIntegral_deterministic hBa (hφm a) (hφ a) (hψm a) (hψ a)
  · intro b _ hba
    obtain ⟨h1, h2, h3⟩ := memV_of_deterministic_mdim ℱ P (hφm a) (hφ a)
    obtain ⟨h4, h5, h6⟩ := memV_of_deterministic_mdim ℱ P (hψm b) (hψ b)
    exact integral_itoIntegral_mul_itoIntegral_of_ne hW h1 h2 h3 h4 h5 h6 (Ne.symm hba)
  · exact fun h ↦ absurd (Finset.mem_univ a) h

/-- **The increments of the integral are orthogonal to the past**: for a `q`-dimensional Brownian
motion `W` for `ℱ`, a measurable `φ ∈ L²([0, t]; ℝ^q)`, `s ≤ t`, and a square integrable `Y` that
is measurable for `ℱ_s` up to a null set,
`E[Y (∑_a ∫_0^t φ_a dW_a - ∑_a ∫_0^s φ_a dW_a)] = 0`. -/
theorem integral_mul_sum_itoIntegral_sub_eq_zero (hW : IsFilteredPreBrownianMotion W ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {φ : ℝ≥0 → Fin q → ℝ} (hφm : ∀ a, Measurable fun s ↦ φ s a)
    (hφ : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 t)) {Y : Ω → ℝ}
    (hYm : AEStronglyMeasurable[ℱ s] Y P) (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * (∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω -
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) ∂P = 0 := by
  have hint : ∀ a, Integrable (fun ω ↦
      Y ω * (itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω -
        itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω)) P := fun a ↦
    hY.integrable_mul ((Lp.memLp _).sub (Lp.memLp _))
  have hsum : ∀ ω, Y ω * (∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω -
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) =
      ∑ a, Y ω * (itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω -
        itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) := fun ω ↦ by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [hsum]
  rw [integral_finsetSum _ fun a _ ↦ hint a]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hBa := hW.isFilteredPreBrownianReal_coord a
  have := hBa.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := memV_of_deterministic_mdim ℱ P (hφm a) (hφ a)
  exact integral_mul_itoIntegral_sub_eq_zero hBa h1 h2 hst h3 hYm hY

/-- The integral `∑_a ∫_0^t φ_a dW_a` is orthogonal to the square integrable variables that are
measurable for `ℱ_0` up to a null set. -/
theorem integral_mul_sum_itoIntegral_eq_zero (hW : IsFilteredPreBrownianMotion W ℱ P) {t : ℝ≥0}
    {φ : ℝ≥0 → Fin q → ℝ} (hφm : ∀ a, Measurable fun s ↦ φ s a)
    (hφ : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 t)) {Y : Ω → ℝ}
    (hYm : AEStronglyMeasurable[ℱ 0] Y P) (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 t (fun s _ ↦ φ s a) ω ∂P = 0 := by
  have := hW.iIndepFun_coord.isProbabilityMeasure
  have h := integral_mul_sum_itoIntegral_sub_eq_zero hW (zero_le : 0 ≤ t) hφm hφ hYm hY
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  simp only [itoIntegral_self, hω, Pi.zero_apply, Finset.sum_const_zero, sub_zero]

/-! ### The product rule in expectation -/

/-- Almost every time section of a process that is square integrable on `[0, T] × Ω` is in
`L²(P)`. -/
private lemma ae_memLp_section_mdim [IsProbabilityMeasure P] {T : ℝ≥0} {u : ℝ≥0 → Ω → ℝ}
    (hum : Measurable (Function.uncurry u))
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P)) :
    ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), MemLp (u s) 2 P := by
  have h := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  filter_upwards [h.prod_right_ae] with s hs
  exact (memLp_two_iff_integrable_sq
    (hum.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hs

/-- **The product rule in expectation for processes with a deterministic noise coefficient**: let
`W` be a `q`-dimensional Brownian motion for `ℱ` and, for `i = 1, 2`,
`Yⁱ_s = yⁱ + ∫_0^s uⁱ_r dr + ∑_a ∫_0^s φⁱ_a dW_a` almost surely for each `s ≤ T`, where `yⁱ ∈ L²(P)`
is measurable for `ℱ_0`, `uⁱ` is square integrable on `[0, T] × Ω` and adapted, both up to null
sets, and `φⁱ ∈ L²([0, T]; ℝ^q)` is deterministic. Then
`E[Y¹_T Y²_T] = E[y¹ y²] + ∫_0^T E[u¹_s Y²_s] ds + ∫_0^T E[u²_s Y¹_s] ds + ∫_0^T φ¹ · φ² ds`. -/
theorem integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral
    (hW : IsFilteredPreBrownianMotion W ℱ P) {T : ℝ≥0} {u₁ u₂ Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    {y₁ y₂ : Ω → ℝ} {φ₁ φ₂ : ℝ≥0 → Fin q → ℝ} (hu₁m : Measurable (Function.uncurry u₁))
    (hu₁a : ∀ s ≤ T, AEStronglyMeasurable[ℱ s] (u₁ s) P)
    (hu₁ : MemLp (Function.uncurry u₁) 2 ((timeVolume 0 T).prod P))
    (hu₂m : Measurable (Function.uncurry u₂))
    (hu₂a : ∀ s ≤ T, AEStronglyMeasurable[ℱ s] (u₂ s) P)
    (hu₂ : MemLp (Function.uncurry u₂) 2 ((timeVolume 0 T).prod P))
    (hy₁a : AEStronglyMeasurable[ℱ 0] y₁ P) (hy₁ : MemLp y₁ 2 P)
    (hy₂a : AEStronglyMeasurable[ℱ 0] y₂ P) (hy₂ : MemLp y₂ 2 P)
    (hφ₁m : ∀ a, Measurable fun s ↦ φ₁ s a)
    (hφ₁ : ∀ a, MemLp (fun s ↦ φ₁ s a) 2 (timeVolume 0 T))
    (hφ₂m : ∀ a, Measurable fun s ↦ φ₂ s a)
    (hφ₂ : ∀ a, MemLp (fun s ↦ φ₂ s a) 2 (timeVolume 0 T))
    (hY₁ : ∀ s ≤ T, Y₁ s =ᵐ[P] fun ω ↦ y₁ ω + ∫ r, u₁ r ω ∂(timeVolume 0 s) +
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ₁ s a) ω)
    (hY₂ : ∀ s ≤ T, Y₂ s =ᵐ[P] fun ω ↦ y₂ ω + ∫ r, u₂ r ω ∂(timeVolume 0 s) +
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ₂ s a) ω) :
    ∫ ω, Y₁ T ω * Y₂ T ω ∂P = ∫ ω, y₁ ω * y₂ ω ∂P +
      ∫ s, ∫ ω, u₁ s ω * Y₂ s ω ∂P ∂(timeVolume 0 T) +
      ∫ s, ∫ ω, u₂ s ω * Y₁ s ω ∂P ∂(timeVolume 0 T) +
      ∫ s, ∑ a, φ₁ s a * φ₂ s a ∂(timeVolume 0 T) := by
  have := hW.iIndepFun_coord.isProbabilityMeasure
  have hsT : ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  rw [integral_mul_eq_of_ae_eq_add_integral_add hu₁m hu₁ hu₂m hu₂ hy₁ hy₂
    (fun s _ ↦ memLp_sum_itoIntegral W ℱ P s φ₁) (fun s _ ↦ memLp_sum_itoIntegral W ℱ P s φ₂)
    hY₁ hY₂ ?_ ?_ (integral_mul_sum_itoIntegral_eq_zero hW hφ₂m hφ₂ hy₁a hy₁)
    (integral_mul_sum_itoIntegral_eq_zero hW hφ₁m hφ₁ hy₂a hy₂),
    integral_sum_itoIntegral_mul_sum_itoIntegral hW hφ₁m hφ₁ hφ₂m hφ₂]
  · filter_upwards [hsT, ae_memLp_section_mdim hu₁m hu₁] with s hs hus
    exact integral_mul_sum_itoIntegral_sub_eq_zero hW hs.2 hφ₂m hφ₂ (hu₁a s hs.2) hus
  · filter_upwards [hsT, ae_memLp_section_mdim hu₂m hu₂] with s hs hus
    exact integral_mul_sum_itoIntegral_sub_eq_zero hW hs.2 hφ₁m hφ₁ (hu₂a s hs.2) hus

/-- A process `Y_t = y + ∫_0^t u ds + ∑_a ∫_0^t φ_a dW_a` with `y ∈ L²(P)` and `u` square integrable
on `[0, T] × Ω` has `Y_t ∈ L²(P)` for `t ≤ T`. -/
theorem memLp_of_ae_eq_add_integral_add_sum_itoIntegral [IsProbabilityMeasure P] {T : ℝ≥0}
    {u Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ} {φ : ℝ≥0 → Fin q → ℝ} (hum : Measurable (Function.uncurry u))
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P)) (hy : MemLp y 2 P)
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, u r ω ∂(timeVolume 0 s) +
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (Y t) 2 P := by
  have hI := memLp_integral_mul_timeVolume hum (hu.mono_measure (timeVolume_prod_le le_rfl ht))
    (H := fun _ ↦ 1) measurable_const (M := 1) (by simp)
  simp only [one_mul] at hI
  exact ((hy.add hI).add (memLp_sum_itoIntegral W ℱ P t φ)).ae_eq (hY t ht).symm

/-- **The second moment of a process with a deterministic noise coefficient is bounded on bounded
intervals**: if `Y_t = y + ∫_0^t u ds + ∑_a ∫_0^t φ_a dW_a`, with the hypotheses of
`integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral`, then `E[Y_t²]` is bounded for
`t ≤ T`. -/
theorem exists_integral_sq_le_of_ae_eq_add_integral_add_sum_itoIntegral
    (hW : IsFilteredPreBrownianMotion W ℱ P) {T : ℝ≥0} {u Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ}
    {φ : ℝ≥0 → Fin q → ℝ} (hum : Measurable (Function.uncurry u))
    (hua : ∀ s ≤ T, AEStronglyMeasurable[ℱ s] (u s) P)
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P))
    (hya : AEStronglyMeasurable[ℱ 0] y P) (hy : MemLp y 2 P)
    (hφm : ∀ a, Measurable fun s ↦ φ s a)
    (hφ : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 T))
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, u r ω ∂(timeVolume 0 s) +
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) :
    ∃ R : ℝ, ∀ t ≤ T, ∫ ω, Y t ω ^ 2 ∂P ≤ R := by
  have := hW.iIndepFun_coord.isProbabilityMeasure
  have hsT : ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have horth : ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), ∫ ω, u s ω *
      (∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 T (fun s _ ↦ φ s a) ω -
        ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) ∂P = 0 := by
    filter_upwards [hsT, ae_memLp_section_mdim hum hu] with s hs hus
    exact integral_mul_sum_itoIntegral_sub_eq_zero hW hs.2 hφm hφ (hua s hs.2) hus
  have hg : Integrable (fun s ↦ ∫ ω, u s ω * Y s ω ∂P) (timeVolume 0 T) :=
    integrable_integral_mul_of_ae_eq_add_integral_add hum hu hu hy
      (fun s _ ↦ memLp_sum_itoIntegral W ℱ P s φ) hY horth
  have hφ2 : Integrable (fun s ↦ ∑ a, φ s a * φ s a) (timeVolume 0 T) :=
    integrable_finsetSum _ fun a _ ↦ (hφ a).integrable_mul (hφ a)
  -- an integral over `[0, t]` is at most the integral of the absolute value over `[0, T]`
  have hle : ∀ {f : ℝ≥0 → ℝ}, Integrable f (timeVolume 0 T) → ∀ t ≤ T,
      ∫ s, f s ∂(timeVolume 0 t) ≤ ∫ s, ‖f s‖ ∂(timeVolume 0 T) := fun {f} hf t ht ↦
    (le_abs_self _).trans ((norm_integral_le_integral_norm f).trans
      (integral_mono_measure (timeVolume_zero_mono ht) (ae_of_all _ fun s ↦ norm_nonneg _)
        hf.norm))
  refine ⟨∫ ω, y ω * y ω ∂P + ∫ s, ‖∫ ω, u s ω * Y s ω ∂P‖ ∂(timeVolume 0 T) +
    ∫ s, ‖∫ ω, u s ω * Y s ω ∂P‖ ∂(timeVolume 0 T) +
    ∫ s, ‖∑ a, φ s a * φ s a‖ ∂(timeVolume 0 T), fun t ht ↦ ?_⟩
  have hφt : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 t) := fun a ↦
    (hφ a).mono_measure (timeVolume_zero_mono ht)
  have hut := hu.mono_measure (timeVolume_prod_le (P := P) (le_refl (0 : ℝ≥0)) ht)
  have h := integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral hW hum
    (fun s hs ↦ hua s (hs.trans ht)) hut hum (fun s hs ↦ hua s (hs.trans ht)) hut hya hy hya hy
    hφm hφt hφm hφt (fun s hs ↦ hY s (hs.trans ht)) (fun s hs ↦ hY s (hs.trans ht))
  simp only [sq]
  rw [h]
  gcongr
  · exact hle hg t ht
  · exact hle hg t ht
  · exact hle hφ2 t ht

/-- **The expectation of a process against a fixed variable**: if
`Y = y + ∫_0^b u_s ds + M` almost surely, with `y, M, ζ ∈ L²(P)` and `u` square integrable on
`[0, b] × Ω`, then `E[ζ Y] = E[ζ y] + ∫_0^b E[ζ u_s] ds + E[ζ M]`. -/
theorem integral_mul_eq_add_integral_add_of_ae_eq [IsProbabilityMeasure P] {b : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ} {y M Y ζ : Ω → ℝ}
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 b).prod P)) (hy : MemLp y 2 P)
    (hM : MemLp M 2 P) (hY : Y =ᵐ[P] fun ω ↦ y ω + ∫ r, u r ω ∂(timeVolume 0 b) + M ω)
    (hζ : MemLp ζ 2 P) :
    ∫ ω, ζ ω * Y ω ∂P = ∫ ω, ζ ω * y ω ∂P + ∫ s, ∫ ω, ζ ω * u s ω ∂P ∂(timeVolume 0 b) +
      ∫ ω, ζ ω * M ω ∂P := by
  obtain ⟨hi, hF⟩ := integral_mul_integral_timeVolume hζ hu (H := fun _ ↦ 1)
    measurable_const (M := 1) (by simp)
  simp only [one_mul] at hi hF
  have hi0 : Integrable (fun ω ↦ ζ ω * y ω) P := hζ.integrable_mul hy
  have hiM : Integrable (fun ω ↦ ζ ω * M ω) P := hζ.integrable_mul hM
  have hi01 : Integrable (fun ω ↦ ζ ω * y ω + ζ ω * ∫ s, u s ω ∂(timeVolume 0 b)) P := hi0.add hi
  rw [← hF, ← integral_add hi0 hi, ← integral_add hi01 hiM]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hω
  rw [hω]
  ring

/-- **A process is uncorrelated after `r` with a variable of the past that is orthogonal to its
drift**: let `Y_t = y + ∫_0^t u ds + ∑_a ∫_0^t φ_a dW_a` for `t ≤ T`, `r ≤ t ≤ T`, and let
`ζ ∈ L²(P)` be measurable for `ℱ_r` up to a null set, with `E[ζ u_s] = 0` for `r ≤ s ≤ t`. Then
`E[ζ Y_t] = E[ζ Y_r]`. -/
theorem integral_mul_eq_integral_mul_of_orthogonal (hW : IsFilteredPreBrownianMotion W ℱ P)
    {T : ℝ≥0} {u Y : ℝ≥0 → Ω → ℝ} {y : Ω → ℝ} {φ : ℝ≥0 → Fin q → ℝ}
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 T).prod P)) (hy : MemLp y 2 P)
    (hφm : ∀ a, Measurable fun s ↦ φ s a)
    (hφ : ∀ a, MemLp (fun s ↦ φ s a) 2 (timeVolume 0 T))
    (hY : ∀ s ≤ T, Y s =ᵐ[P] fun ω ↦ y ω + ∫ r, u r ω ∂(timeVolume 0 s) +
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 s (fun s _ ↦ φ s a) ω) {r t : ℝ≥0} (hrt : r ≤ t)
    (ht : t ≤ T) {ζ : Ω → ℝ} (hζa : AEStronglyMeasurable[ℱ r] ζ P) (hζ : MemLp ζ 2 P)
    (horth : ∀ s, r ≤ s → s ≤ t → ∫ ω, ζ ω * u s ω ∂P = 0) :
    ∫ ω, ζ ω * Y t ω ∂P = ∫ ω, ζ ω * Y r ω ∂P := by
  have := hW.iIndepFun_coord.isProbabilityMeasure
  -- `E[ζ Y_b] = E[ζ y] + ∫_0^b E[ζ u_s] ds + E[ζ M_b]`, where `M` is the noise
  have hexp : ∀ b ≤ T, ∫ ω, ζ ω * Y b ω ∂P = ∫ ω, ζ ω * y ω ∂P +
      ∫ s, ∫ ω, ζ ω * u s ω ∂P ∂(timeVolume 0 b) +
      ∫ ω, ζ ω * ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 b (fun s _ ↦ φ s a) ω ∂P := by
    intro b hb
    exact integral_mul_eq_add_integral_add_of_ae_eq
      (hu.mono_measure (timeVolume_prod_le (P := P) (le_refl (0 : ℝ≥0)) hb)) hy
      (memLp_sum_itoIntegral W ℱ P b φ) (hY b hb) hζ
  -- the drift contributes nothing on `[r, t]`
  have hdrift : ∫ s, ∫ ω, ζ ω * u s ω ∂P ∂(timeVolume 0 t) =
      ∫ s, ∫ ω, ζ ω * u s ω ∂P ∂(timeVolume 0 r) := by
    have hr : timeVolume 0 r = (timeVolume 0 t).restrict (Icc 0 r) :=
      timeVolume_eq_restrict le_rfl hrt
    rw [hr]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t), s ∈ Icc 0 t)] with s hs hsr
    exact horth s (not_le.1 fun h ↦ hsr ⟨hs.1, h⟩).le hs.2
  -- nor does the noise
  have hnoise := integral_mul_sum_itoIntegral_sub_eq_zero hW hrt hφm
    (fun a ↦ (hφ a).mono_measure (timeVolume_zero_mono ht)) hζa hζ
  have hiM : ∀ b, Integrable (fun ω ↦ ζ ω *
      ∑ a, itoIntegral (fun s ω ↦ W s ω a) ℱ P 0 b (fun s _ ↦ φ s a) ω) P := fun b ↦
    hζ.integrable_mul (memLp_sum_itoIntegral W ℱ P b φ)
  simp only [mul_sub] at hnoise
  rw [integral_sub (hiM t) (hiM r), sub_eq_zero] at hnoise
  rw [hexp t ht, hexp r (hrt.trans ht), hdrift, hnoise]

end Multidim

/-! ### The density of a square integrable variable against a Brownian motion -/

/-- The Itô integral of the zero process is `0`. -/
theorem itoIntegral_fun_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P) (S T : ℝ≥0) :
    itoIntegral B ℱ P S T (fun _ _ ↦ 0) = 0 := by
  have h := itoIntegral_const_mul_add hB (S := S) (T := T) (f := fun _ _ ↦ (0 : ℝ))
    (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
  simp only [mul_zero, add_zero, one_smul] at h
  simpa using h

/-- `∫_0^T (-g) dB = -∫_0^T g dB` for a deterministic `g ∈ L²[0, T]`. -/
theorem itoIntegral_neg_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0}
    {g : ℝ≥0 → ℝ} (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ -g s) = -itoIntegral B ℱ P 0 T (fun s _ ↦ g s) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := memV_of_deterministic_mdim ℱ P hgm hg
  have h := itoIntegral_const_mul_add hB (S := 0) h1 h2 h3 (g := fun _ _ ↦ (0 : ℝ))
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' (-1)
  simp only [neg_mul, one_mul, add_zero, neg_smul, one_smul, itoIntegral_fun_zero hB] at h
  exact h

/-- Restricting `timeVolume 0 T` to `[0, b)`, for `b ≤ T`, gives `timeVolume 0 b`. (The same as the
private `timeVolume_restrict_Iio_rep` of
`AnalysisBase.Stochastic.LinearFilteringRepresentation`.) -/
private lemma timeVolume_restrict_Iio_mdim {b T : ℝ≥0} (hb : b ≤ T) :
    (timeVolume 0 T).restrict (Iio b) = timeVolume 0 b := by
  rw [timeVolume_eq_restrict le_rfl hb, ← Ico_bot, bot_eq_zero]
  exact Measure.restrict_congr_set (Ico_ae_eq_Icc' (timeVolume_singleton 0 T b))

/-- **The Itô integral of a deterministic integrand stopped at `b`**: for a real Brownian motion `B`
for `ℱ`, `b ≤ T` and a measurable `g ∈ L²[0, T]`, `∫_0^T 1_{[0, b)} g dB = ∫_0^b g dB` in
`L²(P)`. (Copied from the private `itoIntegral_indicator_Iio_innoInt` of
`AnalysisBase.Stochastic.LinearFilteringInnovationIntegral`.) -/
theorem itoIntegral_indicator_Iio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P) {b T : ℝ≥0}
    (hb : b ≤ T) {g : ℝ≥0 → ℝ} (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ (Iio b).indicator g s) =
      itoIntegral B ℱ P 0 b (fun s _ ↦ g s) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- on `[0, b]` the integrand is `g` up to a null set
  have h0b : itoIntegral B ℱ P 0 b (fun s _ ↦ (Iio b).indicator g s) =
      itoIntegral B ℱ P 0 b (fun s _ ↦ g s) := by
    have hae : (Iio b).indicator g =ᵐ[timeVolume 0 b] g := by
      rw [← timeVolume_restrict_Iio_mdim hb]
      exact indicator_ae_eq_restrict measurableSet_Iio.nullMeasurableSet
    exact itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 b)
      (ν := P)).ae_eq_comp hae)
  -- on `[b, T]` it is `0`
  have hbT : itoIntegral B ℱ P b T (fun s _ ↦ (Iio b).indicator g s) = 0 := by
    have hae : (Iio b).indicator g =ᵐ[timeVolume b T] fun _ ↦ 0 := by
      filter_upwards [(ae_restrict_mem measurableSet_Icc :
        ∀ᵐ s : ℝ≥0 ∂(timeVolume b T), s ∈ Icc b T)] with s hs
      exact indicator_of_notMem (not_lt.2 hs.1) _
    rw [itoIntegral_congr_ae (f := fun s _ ↦ (Iio b).indicator g s) (g := fun _ _ ↦ 0)
      ((Measure.quasiMeasurePreserving_fst (μ := timeVolume b T) (ν := P)).ae_eq_comp hae),
      itoIntegral_fun_zero hB]
  rcases (zero_le : (0 : ℝ≥0) ≤ b).lt_or_eq with h0 | rfl
  · rcases hb.lt_or_eq with hlt | rfl
    · obtain ⟨hm, ha, hL⟩ := memV_of_deterministic_mdim ℱ P
        (hgm.indicator (measurableSet_Iio (a := b)))
        (hg.indicator (measurableSet_Iio (a := b)).nullMeasurableSet)
      rw [itoIntegral_add_itoIntegral hB h0 hlt hm ha hL, h0b, hbT, add_zero]
    · exact h0b
  · rw [hbT, itoIntegral_self]

/-- **The density of a square integrable variable against a Brownian motion**: for a real Brownian
motion `B` for `ℱ`, `ξ ∈ L²(P)` and `T`, there is a deterministic `g ∈ L²[0, T]` with
`E[ξ ∫_0^t φ dB] = ∫_0^t φ g ds` for every `t ≤ T` and every measurable `φ ∈ L²[0, T]`: the
projection of `ξ` onto the closed linear span of `1` and the `B_s`, `s ≤ T`, is
`E[ξ] + ∫_0^T g dB`. -/
theorem exists_density_integral_mul_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal B ℱ P) (T : ℝ≥0) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) :
    ∃ g : ℝ≥0 → ℝ, Measurable g ∧ MemLp g 2 (timeVolume 0 T) ∧ ∀ t ≤ T, ∀ φ : ℝ≥0 → ℝ,
      Measurable φ → MemLp φ 2 (timeVolume 0 T) →
        ∫ ω, ξ ω * itoIntegral B ℱ P 0 t (fun s _ ↦ φ s) ω ∂P =
          ∫ s, φ s * g s ∂(timeVolume 0 t) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set L := linearClosedSpan B P T
  obtain ⟨g, hgm, hg, hgW⟩ := exists_itoIntegral_of_mem_linearClosedSpan hB
    (L.starProjection_apply_mem (hξ.toLp ξ))
  -- the formula at the end time `T`
  have key : ∀ φ : ℝ≥0 → ℝ, Measurable φ → MemLp φ 2 (timeVolume 0 T) →
      ∫ ω, ξ ω * itoIntegral B ℱ P 0 T (fun s _ ↦ φ s) ω ∂P = ∫ s, φ s * g s ∂(timeVolume 0 T) := by
    intro φ hφm hφ
    set I : Lp ℝ 2 P := itoIntegral B ℱ P 0 T (fun s _ ↦ φ s) with hI
    set c : ℝ := ∫ ω, (L.starProjection (hξ.toLp ξ) : Ω → ℝ) ω ∂P with hc
    have hImem : I ∈ L := itoIntegral_mem_linearClosedSpan hB hφ
    have horth := Submodule.inner_left_of_mem_orthogonal hImem
      (Submodule.sub_starProjection_mem_orthogonal (K := L) (hξ.toLp ξ))
    rw [inner_sub_left, sub_eq_zero, L2.inner_def, L2.inner_def] at horth
    simp only [Real.inner_apply] at horth
    have hI0 : ∫ ω, I ω ∂P = 0 := by
      obtain ⟨h1, h2, h3⟩ := memV_of_deterministic_mdim ℱ P hφm hφ
      exact integral_itoIntegral hB h1 h2 h3
    have hi1 : Integrable (fun ω ↦ c * I ω) P :=
      ((Lp.memLp I).integrable one_le_two).const_mul c
    have hi2 : Integrable (fun ω ↦ itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω * I ω) P :=
      (Lp.memLp _).integrable_mul (Lp.memLp I)
    calc ∫ ω, ξ ω * I ω ∂P
        = ∫ ω, (hξ.toLp ξ) ω * I ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hξ.coeFn_toLp] with ω hω
          rw [hω]
      _ = ∫ ω, (L.starProjection (hξ.toLp ξ) : Ω → ℝ) ω * I ω ∂P := horth
      _ = ∫ ω, (c * I ω + itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω * I ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hgW] with ω hω
          rw [hω]
          ring
      _ = ∫ s, g s * φ s ∂(timeVolume 0 T) := by
          rw [integral_add hi1 hi2, integral_const_mul c, hI0, mul_zero, zero_add,
            integral_itoIntegral_mul_itoIntegral_deterministic hB hgm hg hφm hφ]
      _ = ∫ s, φ s * g s ∂(timeVolume 0 T) := by simp only [mul_comm]
  refine ⟨g, hgm, hg, fun t ht φ hφm hφ ↦ ?_⟩
  -- at an earlier time `t`, use `1_{[0, t)} φ`
  have h := key _ (hφm.indicator (measurableSet_Iio (a := t)))
    (hφ.indicator (measurableSet_Iio (a := t)).nullMeasurableSet)
  rw [itoIntegral_indicator_Iio hB ht hφm hφ] at h
  rw [h, ← timeVolume_restrict_Iio_mdim ht, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Iio t
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, zero_mul]

end AnalysisBase.Stochastic
