/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringMultidimEstimate

/-! # Uniqueness in the span of the observations

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1. In the
multidimensional linear filtering problem let `Δ_t ∈ L(Z, t)` have mean `0`, with
`E[Δ_t Z_s^k] = ∫_0^s c_k(q) dq` for `s ≤ t`, where `c_k(q) = ∑_j G_kj(q) E[X_q^j Δ_q]`. Then
`Δ = 0`. The Kalman–Bucy filter uses this for the difference of the estimate `X̂` and the right side
of the filter equation (6.3.3), in place of the book's innovation process.

The proof: let `N_t = ∑_l ∫_0^t (Dᵀ (D Dᵀ)⁻¹ c)_l dV^l`. The noise `V` is orthogonal to the state,
so `E[N_t Z_s^k] = ∫_0^s (D Dᵀ (D Dᵀ)⁻¹ c)_k dq = ∫_0^s c_k dq` for `s ≤ t`. Therefore `Δ_t - N_t`
is orthogonal to `L(Z, t)`, which contains `Δ_t`, and `E[Δ_t²] = E[N_t Δ_t]`, so that
`E[Δ_t²] ≤ E[N_t²] = ∫_0^t |Dᵀ (D Dᵀ)⁻¹ c|² dq`. By the Cauchy–Schwarz inequality `|c(q)|²` is at
most a constant times `E[Δ_q²]`, for `q ≤ T`, and Grönwall's inequality gives `E[Δ_t²] = 0`.

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`:

* `integral_sum_itoIntegral_mul_observation`:
  `E[(∑_l ∫_0^t b_l dV^l) Z_s^k] = ∫_0^s ∑_l b_l D_kl dq` for `s ≤ t`.
* `ae_eq_zero_of_integral_mul_observation_eq`: the uniqueness statement above. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Matrix

namespace AnalysisBase.Stochastic

/-- **The Cauchy–Schwarz inequality**: `(E[f g])² ≤ E[f²] E[g²]`. -/
private lemma sq_integral_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  have h1 : ∀ x : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂P) * (x * x) + (2 * ∫ ω, f ω * g ω ∂P) * x +
      ∫ ω, g ω ^ 2 ∂P := by
    intro x
    have h0 : 0 ≤ ∫ ω, (x * f ω + g ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have e : ∀ ω, (x * f ω + g ω) ^ 2 =
        x * x * f ω ^ 2 + 2 * x * (f ω * g ω) + g ω ^ 2 := fun ω ↦ by ring
    have i0 : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
    have i1 : Integrable (fun ω ↦ x * x * f ω ^ 2) P := hf.integrable_sq.const_mul _
    have i2 : Integrable (fun ω ↦ 2 * x * (f ω * g ω)) P := i0.const_mul _
    have i3 : Integrable (fun ω ↦ x * x * f ω ^ 2 + 2 * x * (f ω * g ω)) P := i1.add i2
    simp only [e] at h0
    rw [integral_add i3 hg.integrable_sq, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  nlinarith

/-- `(∑_j a_j x_j)² ≤ N² A² w` if `|a_j| ≤ A` and `x_j² ≤ w` for the `N` indices `j`. -/
private lemma sq_sum_mul_le {ι : Type*} [Fintype ι] {a x : ι → ℝ} {A w : ℝ}
    (ha : ∀ j, |a j| ≤ A) (hx : ∀ j, x j ^ 2 ≤ w) :
    (∑ j, a j * x j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * (A ^ 2 * w) := by
  calc (∑ j, a j * x j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, (a j * x j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card ι : ℝ) * ∑ _j : ι, A ^ 2 * w := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
        rw [mul_pow, ← sq_abs (a j)]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha j) 2) (hx j) (sq_nonneg _)
          (sq_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ 2 * (A ^ 2 * w) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- `∑_l (∑_k E_kl x_k) D_il = x_i` if `E Dᵀ = 1`. -/
private lemma sum_sum_mul_mul_of_mul_transpose_eq_one {m r : ℕ} {E D : Matrix (Fin m) (Fin r) ℝ}
    (hE : E * Dᵀ = 1) (x : Fin m → ℝ) (i : Fin m) :
    ∑ l, (∑ k, E k l * x k) * D i l = x i := by
  calc ∑ l, (∑ k, E k l * x k) * D i l = ∑ k, (E * Dᵀ) k i * x k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = x i := by simp [hE, Matrix.one_apply]

namespace IsLinearFilteringProblemMultidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m p r : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
  {C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ} {G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ}
  {D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ} {ℱ : Filtration ℝ≥0 mΩ}

/-- **The covariance of a noise integral with the observations**: for a deterministic
`b ∈ L²([0, t]; ℝ^r)` and `s ≤ t`, `E[(∑_l ∫_0^t b_l dV^l) Z_s^k] = ∫_0^s ∑_l b_l D_kl dq`. -/
theorem integral_sum_itoIntegral_mul_observation
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {b : ℝ≥0 → Fin r → ℝ} (hbm : ∀ l, Measurable fun q ↦ b q l)
    (hb : ∀ l, MemLp (fun q ↦ b q l) 2 (timeVolume 0 t)) (k : Fin m) :
    ∫ ω, (∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun q _ ↦ b q l) ω) * Z s ω k ∂P =
      ∫ q, ∑ l, b q l * D q k l ∂(timeVolume 0 s) := by
  have hV := h.isFilteredPreBrownianMotion_V
  have hbs : ∀ l, MemLp (fun q ↦ b q l) 2 (timeVolume 0 s) := fun l ↦
    (hb l).mono_measure (timeVolume_zero_mono hst)
  obtain ⟨N, hN⟩ := h.isBoundedMeasurableMatrix_D.bounded s
  have hDs : ∀ l, MemLp (fun q ↦ D q k l) 2 (timeVolume 0 s) := fun l ↦
    memLp_two_timeVolume_of_abs_le (h.measurable_D k l) fun q hq ↦ hN q hq k l
  have hNt := memLp_sum_itoIntegral V ℱ P t b
  have hNs := memLp_sum_itoIntegral V ℱ P s b
  have hZ := h.memLp_observation s k
  -- the increment of the integral after `s` is orthogonal to `Z_s^k`
  have h1 := integral_mul_sum_itoIntegral_sub_eq_zero hV hst hbm hb
    (h.aestronglyMeasurable_observation s k) hZ
  have i1 : Integrable (fun ω ↦ Z s ω k *
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun q _ ↦ b q l) ω) P := hZ.integrable_mul hNt
  have i2 : Integrable (fun ω ↦ Z s ω k *
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun q _ ↦ b q l) ω) P := hZ.integrable_mul hNs
  simp only [mul_sub] at h1
  rw [integral_sub i1 i2, sub_eq_zero] at h1
  -- `Z_s^k = ∫_0^s ∑_j G_kj X^j dq + ∑_l ∫_0^s D_kl dV^l`
  have h2 := integral_mul_eq_add_integral_add_of_ae_eq (y := fun _ ↦ 0)
    (h.memLp_uncurry_drift_observation s k) MemLp.zero'
    (memLp_sum_itoIntegral V ℱ P s fun q l ↦ D q k l)
    (by simpa only [zero_add] using h.observation_ae_eq s k) hNs
  have h3 : ∀ q, ∫ ω, (∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun q _ ↦ b q l) ω) *
      ∑ j, G q k j * X q ω j ∂P = 0 := fun q ↦ by
    rw [integral_mul_sum_mul fun j ↦ hNs.integrable_mul (h.memLp_state q j)]
    simp only [h.integral_sum_itoIntegral_mul_state_eq_zero hbm hbs, mul_zero,
      Finset.sum_const_zero]
  have h4 := integral_sum_itoIntegral_mul_sum_itoIntegral hV hbm hbs (h.measurable_D k) hDs
  simp only [mul_zero, integral_zero, zero_add, h3, h4] at h2
  calc ∫ ω, (∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun q _ ↦ b q l) ω) * Z s ω k ∂P
      = ∫ ω, Z s ω k * ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun q _ ↦ b q l) ω ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
    _ = ∫ ω, (∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun q _ ↦ b q l) ω) * Z s ω k ∂P := by
        rw [h1]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
    _ = ∫ q, ∑ l, b q l * D q k l ∂(timeVolume 0 s) := h2

/-- **Uniqueness in the span of the observations**: in the multidimensional linear filtering
problem, let `Δ_t ∈ L(Z, t)`, `t ≤ T`, have mean `0` and second moments bounded on `[0, T]`, with
`E[Δ_t Z_s^k] = ∫_0^s ∑_j G_kj(q) E[X_q^j Δ_q] dq` for `s ≤ t ≤ T` and all `k`. Then `Δ_t = 0`
almost surely, for every `t ≤ T`. -/
theorem ae_eq_zero_of_integral_mul_observation_eq
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) {T : ℝ≥0} {Δ : ℝ≥0 → Ω → ℝ}
    (hΔ : ∀ t ≤ T, MemLp (Δ t) 2 P)
    (hmem : ∀ t (ht : t ≤ T), (hΔ t ht).toLp (Δ t) ∈ observationSpan Z P t)
    (h0 : ∀ t ≤ T, ∫ ω, Δ t ω ∂P = 0) {R : ℝ} (hR : ∀ t ≤ T, ∫ ω, Δ t ω ^ 2 ∂P ≤ R)
    (hm : ∀ j, AEStronglyMeasurable (fun q ↦ ∫ ω, X q ω j * Δ q ω ∂P) (timeVolume 0 T))
    (hZ : ∀ t ≤ T, ∀ s ≤ t, ∀ k, ∫ ω, Δ t ω * Z s ω k ∂P =
      ∫ q, ∑ j, G q k j * ∫ ω, X q ω j * Δ q ω ∂P ∂(timeVolume 0 s)) :
    ∀ t ≤ T, Δ t =ᵐ[P] 0 := by
  have hV := h.isFilteredPreBrownianMotion_V
  have hIcc : ∀ᵐ q : ℝ≥0 ∂(timeVolume 0 T), q ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  obtain ⟨M, hM⟩ := h.isBoundedMeasurableMatrix_G.bounded T
  have hEb := h.isBoundedMeasurableMatrix_inv.mul h.isBoundedMeasurableMatrix_D
  obtain ⟨N, hN⟩ := hEb.bounded T
  obtain ⟨Q, hQ⟩ := h.exists_integral_sq_state_le T
  set w : ℝ≥0 → ℝ := fun q ↦ ∫ ω, Δ q ω ^ 2 ∂P with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ integral_nonneg fun ω ↦ sq_nonneg _
  set c : Fin m → ℝ≥0 → ℝ := fun k q ↦ ∑ j, G q k j * ∫ ω, X q ω j * Δ q ω ∂P with hc
  have hcm : ∀ k, AEStronglyMeasurable (c k) (timeVolume 0 T) := fun k ↦ by
    have h1 : ∀ j, AEStronglyMeasurable (fun q ↦ G q k j * ∫ ω, X q ω j * Δ q ω ∂P)
        (timeVolume 0 T) := fun j ↦ (h.measurable_G k j).aestronglyMeasurable.mul (hm j)
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ h1 j
  -- a measurable version `c'` of `c`, and the integrand `b = Dᵀ (D Dᵀ)⁻¹ c'`
  set c' : Fin m → ℝ≥0 → ℝ := fun k ↦ (hcm k).mk (c k) with hc'
  have hc'm : ∀ k, Measurable (c' k) := fun k ↦ (hcm k).stronglyMeasurable_mk.measurable
  have hcc' : ∀ᵐ q : ℝ≥0 ∂(timeVolume 0 T), ∀ k, c k q = c' k q :=
    ae_all_iff.2 fun k ↦ (hcm k).ae_eq_mk
  set b : ℝ≥0 → Fin r → ℝ := fun q l ↦ ∑ k, ((D q * (D q)ᵀ)⁻¹ * D q) k l * c' k q with hb
  have hbm : ∀ l, Measurable fun q ↦ b q l := fun l ↦
    Finset.measurable_sum _ fun k _ ↦ (hEb.measurable k l).mul (hc'm k)
  -- `b_l(q)² ≤ K E[Δ_q²]`
  set K : ℝ := |(m : ℝ) ^ 2 * (N ^ 2 * ((n : ℝ) ^ 2 * (M ^ 2 * Q)))| with hK
  have hbw : ∀ᵐ q : ℝ≥0 ∂(timeVolume 0 T), ∀ l, b q l ^ 2 ≤ K * w q := by
    filter_upwards [hcc', hIcc] with q hq hqT l
    have h1 : ∀ j, (∫ ω, X q ω j * Δ q ω ∂P) ^ 2 ≤ Q * w q := fun j ↦
      (sq_integral_mul_le (h.memLp_state q j) (hΔ q hqT.2)).trans
        (mul_le_mul_of_nonneg_right (hQ q hqT.2 j) (hw0 q))
    have h2 : ∀ k, c' k q ^ 2 ≤ (n : ℝ) ^ 2 * (M ^ 2 * (Q * w q)) := fun k ↦ by
      rw [← hq k]
      simpa only [Fintype.card_fin] using sq_sum_mul_le (hM q hqT.2 k) h1
    have h3 := sq_sum_mul_le (a := fun k ↦ ((D q * (D q)ᵀ)⁻¹ * D q) k l) (fun k ↦ hN q hqT.2 k l)
      h2
    rw [Fintype.card_fin] at h3
    calc b q l ^ 2 ≤ (m : ℝ) ^ 2 * (N ^ 2 * ((n : ℝ) ^ 2 * (M ^ 2 * (Q * w q)))) := h3
      _ = (m : ℝ) ^ 2 * (N ^ 2 * ((n : ℝ) ^ 2 * (M ^ 2 * Q))) * w q := by ring
      _ ≤ K * w q := mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 q)
  have hbL : ∀ l, MemLp (fun q ↦ b q l) 2 (timeVolume 0 T) := fun l ↦ by
    refine MemLp.of_bound (hbm l).aestronglyMeasurable (√(K * R)) ?_
    filter_upwards [hbw, hIcc] with q hq hqT
    exact Real.abs_le_sqrt ((hq l).trans (mul_le_mul_of_nonneg_left (hR q hqT.2) (abs_nonneg _)))
  -- `E[Δ_t²] ≤ ∫_0^t |b|² dq`
  have hstep : ∀ t ≤ T, w t ≤ ∫ q, ∑ l, b q l * b q l ∂(timeVolume 0 t) := by
    intro t ht
    have hbt : ∀ l, MemLp (fun q ↦ b q l) 2 (timeVolume 0 t) := fun l ↦
      (hbL l).mono_measure (timeVolume_zero_mono ht)
    set Y : Ω → ℝ := fun ω ↦
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun q _ ↦ b q l) ω with hY
    have hYL : MemLp Y 2 P := memLp_sum_itoIntegral V ℱ P t b
    have hY0 : ∫ ω, Y ω ∂P = 0 := by
      have h1 := integral_mul_sum_itoIntegral_eq_zero hV hbm hbt (Y := fun _ ↦ 1)
        aestronglyMeasurable_const (memLp_const 1)
      simpa only [one_mul] using h1
    have hYZ : ∀ s ≤ t, ∀ k, ∫ ω, Y ω * Z s ω k ∂P = ∫ ω, Δ t ω * Z s ω k ∂P := by
      intro s hs k
      rw [hZ t ht s hs k, hY, h.integral_sum_itoIntegral_mul_observation hs hbm hbt k]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (timeVolume_zero_mono (hs.trans ht)) hcc'] with q hq
      have hE : (D q * (D q)ᵀ)⁻¹ * D q * (D q)ᵀ = 1 := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit_mul_transpose q))]
      exact (sum_sum_mul_mul_of_mul_transpose_eq_one hE (fun k ↦ c' k q) k).trans (hq k).symm
    -- `Δ_t - N_t` is orthogonal to `L(Z, t)`, which contains `Δ_t`
    have hd : MemLp (fun ω ↦ Δ t ω - Y ω) 2 P := (hΔ t ht).sub hYL
    have hdm : ∀ {f : Ω → ℝ}, ∫ ω, (hd.toLp _ : Ω → ℝ) ω * f ω ∂P =
        ∫ ω, (Δ t ω - Y ω) * f ω ∂P := fun {f} ↦
      integral_congr_ae (hd.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
    have hort := (mem_affineClosedSpan_iff fun a : Iic t × Fin m ↦
      h.memLp_observation a.1 a.2).1 (hmem t ht) (hd.toLp _) (by
        rw [integral_congr_ae hd.coeFn_toLp, integral_sub ((hΔ t ht).integrable one_le_two)
          (hYL.integrable one_le_two), h0 t ht, hY0, sub_zero]) fun a ↦ by
        have i1 : Integrable (fun ω ↦ Δ t ω * Z a.1 ω a.2) P :=
          (hΔ t ht).integrable_mul (h.memLp_observation a.1 a.2)
        have i2 : Integrable (fun ω ↦ Y ω * Z a.1 ω a.2) P :=
          hYL.integrable_mul (h.memLp_observation a.1 a.2)
        rw [hdm]
        simp only [sub_mul]
        rw [integral_sub i1 i2, hYZ a.1 a.1.2 a.2, sub_self]
    have i3 : Integrable (fun ω ↦ Δ t ω * Δ t ω) P := (hΔ t ht).integrable_mul (hΔ t ht)
    have i4 : Integrable (fun ω ↦ Y ω * Δ t ω) P := hYL.integrable_mul (hΔ t ht)
    have e1 : w t = ∫ ω, Y ω * Δ t ω ∂P := by
      have h1 : ∫ ω, (Δ t ω - Y ω) * Δ t ω ∂P = 0 := by
        rw [← hdm, ← hort]
        exact integral_congr_ae ((hΔ t ht).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
      simp only [sub_mul] at h1
      rw [integral_sub i3 i4, sub_eq_zero] at h1
      rw [← h1]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ sq _)
    have e2 := (le_abs_self _).trans (abs_integral_mul_le_of_memLp hYL (hΔ t ht))
    have e3 : ∫ ω, Y ω ^ 2 ∂P = ∫ q, ∑ l, b q l * b q l ∂(timeVolume 0 t) := by
      rw [← integral_sum_itoIntegral_mul_sum_itoIntegral hV hbm hbt hbm hbt]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ sq _)
    have e4 : w t = ∫ ω, Δ t ω ^ 2 ∂P := rfl
    linarith
  -- Grönwall's inequality
  have hgr := eq_zero_of_le_mul_lintegral_timeVolume (v := fun q ↦ ENNReal.ofReal (w q)) (T := T)
    (c := ENNReal.ofReal (r * K)) ENNReal.ofReal_ne_top ?_ ?_
  · intro t ht
    have h1 : w t = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (hgr t ht)) (hw0 t)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) (hΔ t ht).integrable_sq).1 h1
    filter_upwards [h2] with ω hω
    simpa using hω
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal R) ?_) ?_)
    · filter_upwards [hIcc] with q hq
      exact ENNReal.ofReal_le_ofReal (hR q hq.2)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · intro t ht
    have hmono := timeVolume_zero_mono ht
    have hi : Integrable (fun q ↦ ∑ l, b q l * b q l) (timeVolume 0 t) := by
      have h1 : ∀ l, Integrable (fun q ↦ b q l * b q l) (timeVolume 0 t) := fun l ↦
        ((hbL l).mono_measure hmono).integrable_mul ((hbL l).mono_measure hmono)
      exact integrable_finsetSum _ fun l _ ↦ h1 l
    calc ENNReal.ofReal (w t)
        ≤ ENNReal.ofReal (∫ q, ∑ l, b q l * b q l ∂(timeVolume 0 t)) :=
          ENNReal.ofReal_le_ofReal (hstep t ht)
      _ = ∫⁻ q, ENNReal.ofReal (∑ l, b q l * b q l) ∂(timeVolume 0 t) :=
          ofReal_integral_eq_lintegral_ofReal hi
            (ae_of_all _ fun q ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
      _ ≤ ∫⁻ q, ENNReal.ofReal (r * K) * ENNReal.ofReal (w q) ∂(timeVolume 0 t) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mono hmono hbw] with q hq
          rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ l, b q l * b q l ≤ ∑ _l : Fin r, K * w q :=
                Finset.sum_le_sum fun l _ ↦ by
                  rw [← sq]
                  exact hq l
            _ = r * K * w q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal (r * K) * ∫⁻ q, ENNReal.ofReal (w q) ∂(timeVolume 0 t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end IsLinearFilteringProblemMultidim

end AnalysisBase.Stochastic
