/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.Stochastic.SDEIntegrands
import AnalysisBase.Stochastic.SDEPicardLimit
import AnalysisBase.Stochastic.SDEPicardStepLimit

/-!
# The limit of the Picard iterates solves the equation

Øksendal, *Stochastic Differential Equations*, proof of Theorem 5.2.1 (existence, p. 72): let
`Y⁰ = Z` and let `Y^{k+1}` satisfy (5.2.12),
`Y^{k+1}_t = Z + ∫_0^t b(s, Y^k_s) ds + ∫_0^t σ(s, Y^k_s) dB_s`, with
`E|Y^{k+1}_t - Y^k_t|² ≤ K 4^{-k}` for `t ≤ T`. Then the iterates converge to a process `X`,
and a continuous version of the right side of (5.2.12) for `X` solves the equation, in the sense
of `IsSDESolution`.

The book takes the limit `X` itself, and gets its continuity from Doob's inequality. Here the
solution is a continuous version `X̃` of the right side for `X`, given by
`exists_sde_picard_step_of_tendsto`. The `L²` estimate of the proof gives `X̃_t = X_t` almost
surely for each `t ≤ T`, so the coefficients along `X` and along `X̃` agree almost everywhere on
`[0, t] × Ω`, and `X̃` satisfies the equation with itself inside the integrals.

## Main results

* `AnalysisBase.Stochastic.itoIntegral_congr_ae`: integrands that agree almost everywhere for
  `dt ⊗ P` have the same Itô integral.
* `AnalysisBase.Stochastic.exists_isSDESolution_of_picard_iterates`: Picard iterates as above
  give a solution.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The Itô integral depends only on the class of the integrand**: if `f = g` almost
everywhere for `dt ⊗ P` on `[S, T] × Ω`, then `∫_S^T f dB = ∫_S^T g dB` in `L²(P)`. -/
theorem itoIntegral_congr_ae {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfg : Function.uncurry f =ᵐ[(timeVolume S T).prod P] Function.uncurry g) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S T g := by
  unfold itoIntegral
  by_cases hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)
  · have hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P) := hf.ae_eq hfg
    have heq : hf.toLp _ = hg.toLp _ := MemLp.toLp_congr hf hg hfg
    rw [dite_eq_left hf, dite_eq_left hg]
    by_cases hmem : hf.toLp _ ∈ elementaryClosure ℱ P S T
    · rw [dite_eq_left hmem, dite_eq_left (heq ▸ hmem)]
      congr 1
      exact Subtype.ext heq
    · rw [dite_eq_right hmem, dite_eq_right (heq ▸ hmem)]
  · have hg : ¬ MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P) :=
      fun hg ↦ hf (hg.ae_eq hfg.symm)
    rw [dite_eq_right hf, dite_eq_right hg]

/-- `‖x - z‖ₑ² ≤ 2 ‖x - y‖ₑ² + 2 ‖y - z‖ₑ²`. -/
private lemma enorm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ₑ ^ 2 ≤ 2 * ‖x - y‖ₑ ^ 2 + 2 * ‖y - z‖ₑ ^ 2 := by
  simp only [enorm_eq_nnnorm]
  have h : ‖x - z‖₊ ≤ ‖x - y‖₊ + ‖y - z‖₊ := by
    simpa only [sub_add_sub_cancel] using nnnorm_add_le (x - y) (y - z)
  have h2 : ‖x - z‖₊ ^ 2 ≤ 2 * ‖x - y‖₊ ^ 2 + 2 * ‖y - z‖₊ ^ 2 :=
    calc ‖x - z‖₊ ^ 2 ≤ (‖x - y‖₊ + ‖y - z‖₊) ^ 2 := by gcongr
      _ ≤ 2 * (‖x - y‖₊ ^ 2 + ‖y - z‖₊ ^ 2) := add_sq_le
      _ = 2 * ‖x - y‖₊ ^ 2 + 2 * ‖y - z‖₊ ^ 2 := mul_add _ _ _
  exact_mod_cast h2

/-- A bound for each `t ≤ T` integrates over `[0, T]` to the bound times `T`. -/
private lemma lintegral_timeVolume_le_of_le {T : ℝ≥0} {f : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ t ≤ T, f t ≤ c) : ∫⁻ t, f t ∂(timeVolume 0 T) ≤ c * T := by
  have hmem : ∀ᵐ t ∂(timeVolume 0 T), t ∈ Set.Icc 0 T := ae_restrict_mem measurableSet_Icc
  calc ∫⁻ t, f t ∂(timeVolume 0 T) ≤ ∫⁻ _, c ∂(timeVolume 0 T) :=
        lintegral_mono_ae (hmem.mono fun t ht ↦ h t ht.2)
    _ = c * T := by rw [lintegral_const, timeVolume_univ]; simp

/-- **The Picard iterates give a solution** (Øksendal, proof of Theorem 5.2.1, existence): let
`B` be an `m`-dimensional Brownian motion for `ℱ`, jointly measurable with almost every path
continuous, let `b` and `σ` satisfy (5.2.1) and (5.2.2) for `t ≤ T`, and let `Z` be
`ℱ_0`-measurable with `E|Z|² < ∞`. If `Y⁰ = Z`, each `Y^k` is jointly measurable, adapted,
almost surely continuous on `[0, T]` and satisfies (5.2.5), `Y^{k+1}` satisfies (5.2.12) and
`E|Y^{k+1}_t - Y^k_t|² ≤ K 4^{-k}` for `t ≤ T`, then the equation has a solution. -/
theorem exists_isSDESolution_of_picard_iterates {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY0 : Y 0 = fun _ ↦ Z) (hYm : ∀ k, Measurable (Function.uncurry (Y k)))
    (hYa : ∀ k, Adapted ℱ (Y k))
    (hYc : ∀ k, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y k t ω) (Set.Icc 0 T))
    (hY2 : ∀ k, ∫⁻ ω, ∫⁻ t, ‖Y k t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hYeq : ∀ k, ∀ t ≤ T, ∀ i, (fun ω ↦ Y (k + 1) t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y k s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y k s ω) i j) ω)
    {K : ℝ} (hK : 0 ≤ K) (hYK : ∀ k, ∀ t ≤ T,
      ∫⁻ ω, ‖Y (k + 1) t ω - Y k t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (K * (1 / 4) ^ k)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), IsSDESolution X b σ Z B ℱ P T := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  have hsec : ∀ {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}, Measurable (Function.uncurry V) →
      ∀ t, Measurable (V t) := fun hV t ↦ hV.comp measurable_prodMk_left
  have hswap : ∀ {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}, Measurable (Function.uncurry V) →
      AEMeasurable (Function.uncurry fun ω t ↦ ‖V t ω‖ₑ ^ 2) (P.prod (timeVolume 0 T)) :=
    fun hV ↦ ((hV.comp measurable_swap).enorm.pow_const 2).aemeasurable
  -- The limit `X` of the iterates, and (5.2.5) for it.
  obtain ⟨X, hXm, hXa, -, hXK, hXpath⟩ := exists_limit_of_lintegral_sq_sub_le hYm hYa hK hYK
  have hXt : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P ≤
      2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P + 2 * ENNReal.ofReal (4 * K) := by
    intro t ht
    have h0 := hXK 0 t ht
    simp only [hY0, pow_zero, mul_one] at h0
    calc ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖Z ω‖ₑ ^ 2 + 2 * ‖Z ω - X t ω‖ₑ ^ 2) ∂P := lintegral_mono fun ω ↦ by
          simpa using enorm_sub_sq_le 0 (Z ω) (X t ω)
      _ = 2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖Z ω - X t ω‖ₑ ^ 2 ∂P := by
          have hm1 : Measurable fun ω ↦ ‖Z ω‖ₑ ^ 2 := hZm.enorm.pow_const 2
          have hm2 : Measurable fun ω ↦ ‖Z ω - X t ω‖ₑ ^ 2 :=
            (hZm.sub (hsec hXm t)).enorm.pow_const 2
          rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
            lintegral_const_mul _ hm2]
      _ ≤ 2 * ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P + 2 * ENNReal.ofReal (4 * K) := by gcongr
  have hX2 : ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
    rw [lintegral_lintegral_swap (hswap hXm)]
    refine (lintegral_timeVolume_le_of_le hXt).trans_lt
      (ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top)
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hZ2,
      ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  -- A continuous version `X'` of the right side of (5.2.12) for `X`.
  obtain ⟨X', hX'm, hX'a, hX'c, hX'eq⟩ := exists_sde_picard_step_of_tendsto hB hBm hBc hb hσ
    hC hD hZ hXm hXa hX2 hYm hYa hYc hXpath
  -- `X'_t = X_t` almost surely for each `t ≤ T`, by the `L²` estimate.
  have hg : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (4 * K * (1 / 4) ^ k)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (4 * K)
    rw [mul_zero] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h'
  have hlim : ∀ t : ℝ≥0, Tendsto (fun k : ℕ ↦ 2 * (ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
      (ENNReal.ofReal (4 * K * (1 / 4) ^ k) * t)) +
      2 * ENNReal.ofReal (4 * K * (1 / 4) ^ (k + 1))) atTop (𝓝 0) := by
    intro t
    have h1 : Tendsto (fun k : ℕ ↦ 2 * (ENNReal.ofReal (2 * (1 + T) * D ^ 2) *
        (ENNReal.ofReal (4 * K * (1 / 4) ^ k) * t))) atTop
        (𝓝 (2 * (ENNReal.ofReal (2 * (1 + T) * D ^ 2) * (0 * t)))) :=
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.mul_const hg (Or.inr ENNReal.coe_ne_top)) (Or.inr ENNReal.ofReal_ne_top))
        (Or.inr ENNReal.ofNat_ne_top)
    have h2 : Tendsto (fun k : ℕ ↦ 2 * ENNReal.ofReal (4 * K * (1 / 4) ^ (k + 1))) atTop
        (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul (hg.comp (tendsto_add_atTop_nat 1)) (Or.inr ENNReal.ofNat_ne_top)
    have h := h1.add h2
    simp only [zero_mul, mul_zero, add_zero] at h
    exact h
  have hdiff : ∀ t ≤ T, ∫⁻ ω, ‖X' t ω - X t ω‖ₑ ^ 2 ∂P = 0 := by
    intro t ht
    have hk : ∀ k : ℕ, ∫⁻ ω, ‖X' t ω - X t ω‖ₑ ^ 2 ∂P ≤
        2 * (ENNReal.ofReal (2 * (1 + T) * D ^ 2) * (ENNReal.ofReal (4 * K * (1 / 4) ^ k) * t)) +
          2 * ENNReal.ofReal (4 * K * (1 / 4) ^ (k + 1)) := by
      intro k
      have h1 := lintegral_norm_sub_sq_le_of_sde hB hb hσ hC hD (hYm k) (hYa k) (hY2 k) hXm hXa
        hX2 ht (hYeq k t ht) (hX'eq t ht)
      have h2 : ∫⁻ s, ∫⁻ ω, ‖Y k s ω - X s ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 t) ≤
          ENNReal.ofReal (4 * K * (1 / 4) ^ k) * t :=
        lintegral_timeVolume_le_of_le fun s hs ↦ hXK k s (hs.trans ht)
      have h1' : ∫⁻ ω, ‖X' t ω - Y (k + 1) t ω‖ₑ ^ 2 ∂P ≤
          ENNReal.ofReal (2 * (1 + T) * D ^ 2) * (ENNReal.ofReal (4 * K * (1 / 4) ^ k) * t) := by
        have he : (fun ω ↦ ‖X' t ω - Y (k + 1) t ω‖ₑ ^ 2) =
            fun ω ↦ ‖Y (k + 1) t ω - X' t ω‖ₑ ^ 2 := funext fun ω ↦ by rw [enorm_sub_rev]
        rw [he]
        exact h1.trans (by gcongr)
      have hm1 : Measurable fun ω ↦ ‖X' t ω - Y (k + 1) t ω‖ₑ ^ 2 :=
        ((hsec hX'm t).sub (hsec (hYm (k + 1)) t)).enorm.pow_const 2
      have hm2 : Measurable fun ω ↦ ‖Y (k + 1) t ω - X t ω‖ₑ ^ 2 :=
        ((hsec (hYm (k + 1)) t).sub (hsec hXm t)).enorm.pow_const 2
      calc ∫⁻ ω, ‖X' t ω - X t ω‖ₑ ^ 2 ∂P
          ≤ ∫⁻ ω, (2 * ‖X' t ω - Y (k + 1) t ω‖ₑ ^ 2 + 2 * ‖Y (k + 1) t ω - X t ω‖ₑ ^ 2) ∂P :=
            lintegral_mono fun ω ↦ enorm_sub_sq_le _ _ _
        _ = 2 * ∫⁻ ω, ‖X' t ω - Y (k + 1) t ω‖ₑ ^ 2 ∂P +
            2 * ∫⁻ ω, ‖Y (k + 1) t ω - X t ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
              lintegral_const_mul _ hm2]
        _ ≤ _ := by
            gcongr
            exact hXK (k + 1) t ht
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' (hlim t) hk)
  have hae : ∀ t ≤ T, X' t =ᵐ[P] X t := by
    intro t ht
    have h := (lintegral_eq_zero_iff (((hsec hX'm t).sub (hsec hXm t)).enorm.pow_const 2)).1
      (hdiff t ht)
    filter_upwards [h] with ω hω
    simpa [sub_eq_zero] using hω
  -- (5.2.5) for `X'`.
  have hX'2 : ∫⁻ ω, ∫⁻ t, ‖X' t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
    rw [lintegral_lintegral_swap (hswap hX'm)]
    rw [lintegral_lintegral_swap (hswap hXm)] at hX2
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hX2
    filter_upwards [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ t ∂(timeVolume 0 T), t ∈ Set.Icc 0 T)] with t ht
    exact lintegral_congr_ae (by filter_upwards [hae t ht.2] with ω hω; rw [hω])
  -- The coefficients along `X` and along `X'` agree almost everywhere on `[0, t] × Ω`.
  have hset : MeasurableSet {p : ℝ≥0 × Ω | X p.1 p.2 = X' p.1 p.2} :=
    measurableSet_eq_fun hXm hX'm
  have hae2 : ∀ t ≤ T, ∀ᵐ s ∂(timeVolume 0 t), ∀ᵐ ω ∂P, X s ω = X' s ω := by
    intro t ht
    filter_upwards [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t)] with s hs
    exact (hae s (hs.2.trans ht)).symm
  have hdrift : ∀ t ≤ T, ∀ᵐ ω ∂P, ∀ i, ∫ s, b s (X s ω) i ∂(timeVolume 0 t) =
      ∫ s, b s (X' s ω) i ∂(timeVolume 0 t) := by
    intro t ht
    filter_upwards [(Measure.ae_ae_comm hset).1 (hae2 t ht)] with ω hω i
    exact integral_congr_ae (by filter_upwards [hω] with s hs; rw [hs])
  have hσm : ∀ i j, Measurable (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦
      σ s x i j) := fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hσij : ∀ t ≤ T, ∀ x i j, |σ t x i j| ≤ C * (1 + ‖x‖) := fun t ht x i j ↦ by
    have h1 : σ t x i j ^ 2 ≤ ∑ k, ∑ l, σ t x k l ^ 2 :=
      (Finset.single_le_sum (f := fun l ↦ σ t x i l ^ 2) (fun l _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ l, σ t x k l ^ 2)
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (Real.abs_le_sqrt h1).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC t ht x))
  have hBj : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P :=
    hB.isFilteredPreBrownianReal_coord
  have hV : ∀ {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}, Measurable (Function.uncurry V) →
      Adapted ℱ V → ∫⁻ ω, ∫⁻ t, ‖V t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ → ∀ t ≤ T, ∀ i j,
      itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (V s ω) i j) =ᵐ[P]
        itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (V s ω) i j) :=
    fun hVm hVa hV2 t ht i j ↦ itoIntegralW_ae_eq_itoIntegral (hBj j) zero_le
      (measurable_uncurry_comp_process (h := fun s x ↦ σ s x i j) (hσm i j) hVm)
      (adapted_comp_process (h := fun s x ↦ σ s x i j) (hσm i j) hVa)
      ((memLp_comp_process_of_le (h := fun s x ↦ σ s x i j) (hσm i j) hVm
        (fun t ht x ↦ hσij t ht x i j) hV2).mono_measure (timeVolume_prod_le le_rfl ht))
  have hito : ∀ t ≤ T, ∀ i j,
      itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) =ᵐ[P]
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X' s ω) i j) := by
    intro t ht i j
    have hcongr : itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) =
        itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X' s ω) i j) := by
      refine itoIntegral_congr_ae ?_
      filter_upwards [(Measure.ae_prod_iff_ae_ae hset).2 (hae2 t ht)] with p hp
      change σ p.1 (X p.1 p.2) i j = σ p.1 (X' p.1 p.2) i j
      rw [hp]
    have h1 := hV hXm hXa hX2 t ht i j
    have h2 := hV hX'm hX'a hX'2 t ht i j
    rw [hcongr] at h1
    exact h1.trans h2.symm
  -- `X'` solves the equation.
  have hsol : ∀ t ≤ T, ∀ i, (fun ω ↦ X' t ω i) =ᵐ[P] fun ω ↦ Z ω i +
      ∫ s, b s (X' s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X' s ω) i j) ω := by
    intro t ht i
    have h3 : ∀ᵐ ω ∂P, ∀ j,
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) ω =
          itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X' s ω) i j) ω :=
      ae_all_iff.2 (hito t ht i)
    filter_upwards [hX'eq t ht i, hdrift t ht, h3] with ω h1 h2 h3
    rw [h1, h2 i, Finset.sum_congr rfl fun j _ ↦ h3 j]
  -- The integrands along `X'` are those of an Itô process on `[0, T]`.
  have hbm : ∀ i, Measurable (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦
      b s x i) := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  have hbi : ∀ t ≤ T, ∀ x i, |b t x i| ≤ C * (1 + ‖x‖) := fun t ht x i ↦ by
    have h1 : |b t x i| ≤ ‖b t x‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (b t x) i
    exact h1.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hC t ht x))
  have hbW : ∀ i, (fun s ω ↦ b s (X' s ω) i) ∈ itoClassW ℱ P 0 T := fun i ↦
    mem_itoClassW_comp_process_of_le (h := fun s x ↦ b s x i) (hbm i) hX'm hX'a
      (fun t ht x ↦ hbi t ht x i) hX'2
  have hσW : ∀ i j, (fun s ω ↦ σ s (X' s ω) i j) ∈ itoClassW ℱ P 0 T := fun i j ↦
    mem_itoClassW_comp_process_of_le (h := fun s x ↦ σ s x i j) (hσm i j) hX'm hX'a
      (fun t ht x ↦ hσij t ht x i j) hX'2
  exact ⟨X', ⟨hX'm, hX'a, hX'c, hX'2,
    fun i ↦ measurable_uncurry_comp_process (h := fun s x ↦ b s x i) (hbm i) hX'm,
    fun i ↦ adapted_comp_process (h := fun s x ↦ b s x i) (hbm i) hX'a,
    fun i ↦ ae_lintegral_enorm_lt_top_of_mem_itoClassW (hbW i), hσW, hsol⟩⟩

end AnalysisBase.Stochastic
