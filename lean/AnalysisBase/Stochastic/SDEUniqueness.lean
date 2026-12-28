/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ContinuousModification
import AnalysisBase.Stochastic.SDEEstimate

/-!
# Uniqueness of solutions of stochastic differential equations

Øksendal, *Stochastic Differential Equations*, Theorem 5.2.1, uniqueness (5.2.8): two solutions
`X₁`, `X₂` of `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`, adapted to the same
filtration, with continuous paths and `E ∫_0^T |X_t|² dt < ∞`, agree for all `t ≤ T`, almost
surely.

Following Øksendal's proof, `v(t) = E|X₁(t) - X₂(t)|²` satisfies `v(t) ≤ A ∫_0^t v(s) ds` for
`t ≤ T`, with `A = 2 (1 + T) D²` (the estimate `lintegral_norm_sub_sq_le_of_sde`), and
`∫_0^T v < ∞` by (5.2.5). Grönwall's inequality, with zero constant, gives `v = 0` on `[0, T]`.
It is proved here for lower integrals against `timeVolume`, without any continuity of `v`: with a
step `δ` such that `A δ < 1/2`, if `v = 0` on `[0, kδ)`, then the supremum `M` of `v` on
`[0, (k + 1)δ) ∩ [0, T]` satisfies `M ≤ A δ M ≤ M / 2`, and `M < ∞`, so `M = 0`. Hence
`X₁(t) = X₂(t)` almost surely for each `t ≤ T`, and since almost every path of both processes is
continuous on `[0, T]`, almost surely for all `t ≤ T` at once.

## Main results

* `AnalysisBase.Stochastic.eq_zero_of_le_mul_lintegral_timeVolume`: Grönwall's inequality with zero
  constant, for a function with finite lower integral on `[0, T]`.
* `AnalysisBase.Stochastic.ae_eq_of_isSDESolution`: uniqueness of solutions of SDEs (Øksendal,
  Theorem 5.2.1, (5.2.8)).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Lebesgue measure on `[0, t]` gives at most `δ` to `[a, ∞)` when `t < a + δ`. -/
private lemma timeVolume_zero_Ici_le {t a δ : ℝ≥0} (h : t < a + δ) :
    timeVolume 0 t (Set.Ici a) ≤ δ := by
  rw [timeVolume, Measure.restrict_apply measurableSet_Ici,
    measurableEmbedding_coe_nnreal'.comap_apply]
  calc volume (((↑) : ℝ≥0 → ℝ) '' (Set.Ici a ∩ Set.Icc 0 t))
      ≤ volume (Set.Icc (a : ℝ) t) := by
        refine measure_mono ?_
        rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
        exact ⟨NNReal.coe_le_coe.2 hs1, NNReal.coe_le_coe.2 hs2.2⟩
    _ = ENNReal.ofReal ((t : ℝ) - a) := Real.volume_Icc
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h' : (t : ℝ) < a + δ := by exact_mod_cast h
        linarith
    _ = δ := ENNReal.ofReal_coe_nnreal

/-- **Grönwall's inequality with zero constant, for lower integrals**: if `v : ℝ≥0 → ℝ≥0∞` has
finite lower integral on `[0, T]` and `v(t) ≤ c ∫_0^t v(s) ds` for every `t ≤ T`, with `c < ∞`,
then `v = 0` on `[0, T]`. No continuity or measurability of `v` is needed. -/
theorem eq_zero_of_le_mul_lintegral_timeVolume {v : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hvT : ∫⁻ s, v s ∂(timeVolume 0 T) ≠ ∞)
    (hv : ∀ t ≤ T, v t ≤ c * ∫⁻ s, v s ∂(timeVolume 0 t)) : ∀ t ≤ T, v t = 0 := by
  -- a uniform bound on `[0, T]`
  have hK : ∀ t ≤ T, v t ≤ c * ∫⁻ s, v s ∂(timeVolume 0 T) := fun t ht ↦
    (hv t ht).trans (mul_le_mul_right (lintegral_mono' (timeVolume_zero_mono ht) le_rfl) c)
  have hKtop : c * ∫⁻ s, v s ∂(timeVolume 0 T) ≠ ∞ := ENNReal.mul_ne_top hc hvT
  -- a step `δ` with `c δ < 1/2`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) * c < 2⁻¹ :=
    ENNReal.exists_nnreal_pos_mul_lt hc (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  -- by induction on `k`, `v = 0` on `[0, kδ) ∩ [0, T]`
  have key : ∀ k : ℕ, ∀ t ≤ T, t < k * δ → v t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t _ ht
      simp at ht
    | succ k ih =>
      have hle : ∀ t ≤ T, t < ((k + 1 : ℕ) : ℝ≥0) * δ →
          v t ≤ ⨆ (s : ℝ≥0) (_ : s ≤ T ∧ s < ((k + 1 : ℕ) : ℝ≥0) * δ), v s :=
        fun t ht htk ↦ le_iSup₂ (f := fun s (_ : s ≤ T ∧ s < ((k + 1 : ℕ) : ℝ≥0) * δ) ↦ v s)
          t ⟨ht, htk⟩
      set M := ⨆ (s : ℝ≥0) (_ : s ≤ T ∧ s < ((k + 1 : ℕ) : ℝ≥0) * δ), v s with hM
      have hMtop : M ≠ ∞ := ne_top_of_le_ne_top hKtop (iSup₂_le fun s hs ↦ hK s hs.1)
      have hMle : M ≤ M / 2 := by
        refine iSup₂_le fun t ht ↦ ?_
        have hind : ∀ᵐ s ∂(timeVolume 0 t),
            v s ≤ (Set.Ici ((k : ℝ≥0) * δ)).indicator (fun _ ↦ M) s := by
          filter_upwards [(ae_restrict_mem measurableSet_Icc :
            ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t)] with s hs
          by_cases hsk : s < (k : ℝ≥0) * δ
          · rw [ih s (hs.2.trans ht.1) hsk]
            exact zero_le
          · rw [Set.indicator_of_mem (not_lt.1 hsk)]
            exact hle s (hs.2.trans ht.1) (lt_of_le_of_lt hs.2 ht.2)
        have hmeas : timeVolume 0 t (Set.Ici ((k : ℝ≥0) * δ)) ≤ δ := by
          refine timeVolume_zero_Ici_le ?_
          have h := ht.2
          rw [Nat.cast_succ, add_mul, one_mul] at h
          exact h
        calc v t ≤ c * ∫⁻ s, v s ∂(timeVolume 0 t) := hv t ht.1
          _ ≤ c * ∫⁻ s, (Set.Ici ((k : ℝ≥0) * δ)).indicator (fun _ ↦ M) s
                ∂(timeVolume 0 t) := mul_le_mul_right (lintegral_mono_ae hind) c
          _ = c * (M * timeVolume 0 t (Set.Ici ((k : ℝ≥0) * δ))) := by
              rw [lintegral_indicator_const measurableSet_Ici]
          _ ≤ c * (M * δ) := mul_le_mul_right (mul_le_mul_right hmeas M) c
          _ = M * (δ * c) := by ring
          _ ≤ M * 2⁻¹ := mul_le_mul_right hδ.le M
          _ = M / 2 := (div_eq_mul_inv M 2).symm
      have hM0 : M = 0 := by
        by_contra hne
        exact (not_le.2 (ENNReal.half_lt_self hne hMtop)) hMle
      intro t ht htk
      exact le_antisymm ((hle t ht htk).trans hM0.le) zero_le
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  exact key k t ht ((div_lt_iff₀ hδ0).1 hk)

/-- **Uniqueness of solutions of stochastic differential equations** (Øksendal, Theorem 5.2.1,
(5.2.8)): let `B` be an `m`-dimensional Brownian motion for `ℱ`, and let `b` and `σ` be measurable,
with linear growth (5.2.1) and Lipschitz (5.2.2) in `x` for `t ≤ T`. Two solutions of
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`, adapted to `ℱ`, agree for all
`t ≤ T`, almost surely. -/
theorem ae_eq_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsSDESolution X₁ b σ Z B ℱ P T) (h₂ : IsSDESolution X₂ b σ Z B ℱ P T) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hmeas : Measurable (Function.uncurry fun t ω ↦ ‖X₁ t ω - X₂ t ω‖ₑ ^ 2) :=
    (h₁.measurable.sub h₂.measurable).enorm.pow_const 2
  -- the estimate `v(t) ≤ A ∫_0^t v`
  have hest : ∀ t ≤ T, ∫⁻ ω, ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
        ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) := fun t ht ↦
    lintegral_norm_sub_sq_le_of_sde hB hb hσ hC hD h₁.measurable h₁.adapted
      h₁.lintegral_sq_lt_top h₂.measurable h₂.adapted h₂.lintegral_sq_lt_top ht
      (h₁.ae_eq t ht) (h₂.ae_eq t ht)
  -- `∫_0^T v < ∞`, from (5.2.5) for both solutions
  have hle : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := fun x y ↦ by
    have h : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      nlinarith [norm_sub_le x y, norm_nonneg (x - y), norm_nonneg x, norm_nonneg y,
        sq_nonneg (‖x‖ - ‖y‖)]
    rw [← ofReal_norm, ← ofReal_norm x, ← ofReal_norm y, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc ENNReal.ofReal (‖x - y‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h
      _ = 2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  have hvT : ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) ≠ ∞ := by
    have hbound : ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T) ≤
        2 * ∫⁻ ω, ∫⁻ s, ‖X₁ s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P +
          2 * ∫⁻ ω, ∫⁻ s, ‖X₂ s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P :=
      calc ∫⁻ s, ∫⁻ ω, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T)
          = ∫⁻ ω, ∫⁻ s, ‖X₁ s ω - X₂ s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P :=
            lintegral_lintegral_swap hmeas.aemeasurable
        _ ≤ ∫⁻ ω, ∫⁻ s, (2 * ‖X₁ s ω‖ₑ ^ 2 + 2 * ‖X₂ s ω‖ₑ ^ 2) ∂(timeVolume 0 T) ∂P :=
            lintegral_mono fun ω ↦ lintegral_mono fun s ↦ hle _ _
        _ = 2 * ∫⁻ ω, ∫⁻ s, ‖X₁ s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P +
              2 * ∫⁻ ω, ∫⁻ s, ‖X₂ s ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P :=
            lintegral_lintegral_const_mul_add (h₁.measurable.enorm.pow_const 2)
              ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h₁.lintegral_sq_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top h₂.lintegral_sq_lt_top.ne⟩) hbound
  -- Grönwall: `v = 0` on `[0, T]`
  have hzero := eq_zero_of_le_mul_lintegral_timeVolume
    (v := fun t ↦ ∫⁻ ω, ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 ∂P) ENNReal.ofReal_ne_top hvT hest
  -- hence `X₁ t = X₂ t` almost surely, for each `t ≤ T`
  have hae : ∀ t ≤ T, X₁ t =ᵐ[P] X₂ t := fun t ht ↦ by
    have hm : Measurable fun ω ↦ ‖X₁ t ω - X₂ t ω‖ₑ ^ 2 :=
      (h₁.measurable.of_uncurry_left.sub h₂.measurable.of_uncurry_left).enorm.pow_const 2
    filter_upwards [(lintegral_eq_zero_iff hm).1 (hzero t ht)] with ω hω
    simpa [sub_eq_zero] using hω
  -- continuous modifications are indistinguishable
  filter_upwards [ae_forall_mem_eq_of_continuousOn h₁.ae_continuousOn h₂.ae_continuousOn
    fun t ht ↦ hae t ht.2] with ω hω t ht
  exact hω t ⟨zero_le, ht⟩

end AnalysisBase.Stochastic
