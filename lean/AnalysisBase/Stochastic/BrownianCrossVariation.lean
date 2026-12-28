/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# The rule `dB_l dB_l' = 0` for distinct coordinates of a Brownian motion

Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1 (the general Itô formula), computes
with the rules `dB_i dB_j = δ_ij dt` for the coordinates of an `m`-dimensional Brownian motion
`B = (B_1, …, B_m)`. Its proof follows that of Theorem 4.1.2: along partitions
`0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_K = t` of `[0, t]`, the second-order terms of the Taylor expansion give
sums `∑_j a_j ΔB_l(j) ΔB_l'(j)`, where `ΔB_l(j) = B_l(t_{j+1}) - B_l(t_j)` and the `a_j` are
bounded random variables, each `ℱ_{t_j}`-measurable. This file shows that for `l ≠ l'` these sums
tend to `0` in `L²(P)`, hence in probability, as the mesh of the partitions tends to `0`: this is
the rule `dB_l dB_l' = 0`.

The product `X_j = ΔB_l(j) ΔB_l'(j)` is a function of the increment `B(t_{j+1}) - B(t_j)` of the
vector, so it is independent of `ℱ_{t_j}`. The coordinates `B_l` and `B_l'` are independent, so
`E[X_j] = E[ΔB_l(j)] E[ΔB_l'(j)] = 0` and `E[X_j²] = E[ΔB_l(j)²] E[ΔB_l'(j)²] = (Δt_j)²`. The
terms `a_j X_j` are then orthogonal in `L²(P)`
(`AnalysisBase.Stochastic.integral_sq_sum_mul_of_indepFun`), so that
`E[(∑_j a_j X_j)²] = ∑_j E[a_j²] (Δt_j)² ≤ C² δ t`, where `C` bounds the `a_j` and `δ` is the
mesh, since the `Δt_j` add up to `t`.

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.indepFun_coord_inc_of_ne`: increments of distinct
  coordinates of an `m`-dimensional pre-Brownian motion are independent.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.indepFun_inc`: an `ℱ_u`-measurable random
  variable is independent of the increment `B_w - B_u`, `u ≤ w`.
* `AnalysisBase.Stochastic.integral_sq_sum_mul_inc_mul_inc`:
  `E[(∑_j a_j ΔB_l(j) ΔB_l'(j))²] = ∑_j E[a_j²] (Δτ_j)²` for `l ≠ l'`.
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_inc_mul_inc_of_mesh`: `dB_l dB_l' = 0`,
  `∑_j a_j ΔB_l(j) ΔB_l'(j) → 0` in `L²(P)` as the mesh tends to `0`, for `l ≠ l'`.
* `AnalysisBase.Stochastic.tendstoInMeasure_sum_mul_inc_mul_inc_of_mesh`: the same in
  probability.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {t : ℝ≥0} {K : ℕ → ℕ} {τ : ℕ → ℕ → ℝ≥0}

/-! ### Increments of distinct coordinates -/

/-- **Increments of distinct coordinates are independent**: for `l ≠ l'`, the increments
`B_l(w) - B_l(u)` and `B_l'(w') - B_l'(u')` of an `m`-dimensional pre-Brownian motion, over any two
intervals, are independent, since the coordinate paths are. -/
theorem IsPreBrownianMotion.indepFun_coord_inc_of_ne {x : EuclideanSpace ℝ (Fin m)}
    (hB : IsPreBrownianMotion B x P) {l l' : Fin m} (hll' : l ≠ l') (u w u' w' : ℝ≥0) :
    (fun ω ↦ B w ω l - B u ω l) ⟂ᵢ[P] fun ω ↦ B w' ω l' - B u' ω l' :=
  (hB.iIndepFun_coord.indepFun hll').comp ((measurable_pi_apply w).sub (measurable_pi_apply u))
    ((measurable_pi_apply w').sub (measurable_pi_apply u'))

/-- **The increments of a Brownian motion for a filtration are independent of the past**: if `B`
is an `m`-dimensional pre-Brownian motion for `ℱ` and `u ≤ w`, every `ℱ_u`-measurable random
variable `Z` is independent of the increment `B_w - B_u`. -/
theorem IsFilteredPreBrownianMotion.indepFun_inc (hB : IsFilteredPreBrownianMotion B ℱ P)
    {u w : ℝ≥0} (huw : u ≤ w) {β : Type*} [MeasurableSpace β] {Z : Ω → β}
    (hZ : Measurable[ℱ u] Z) :
    Z ⟂ᵢ[P] fun ω ↦ B w ω - B u ω :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hB.indep_sub u w huw).symm hZ.comap_le)

section Products

variable (hB : IsFilteredPreBrownianMotion B ℱ P) {l l' : Fin m}
include hB

/-- The product of the increments of two coordinates over `[u, w]` is `ℱ_w`-measurable. -/
private lemma measurable_mul_coord_inc {u w : ℝ≥0} (huw : u ≤ w) :
    Measurable[ℱ w] fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l') := by
  have hl := hB.isFilteredPreBrownianReal_coord l
  have hl' := hB.isFilteredPreBrownianReal_coord l'
  exact ((hl.adapted w).sub ((hl.adapted u).mono (ℱ.mono huw) le_rfl)).mul
    ((hl'.adapted w).sub ((hl'.adapted u).mono (ℱ.mono huw) le_rfl))

/-- An `ℱ_u`-measurable random variable is independent of the product of the increments of two
coordinates over `[u, w]`. -/
private lemma indepFun_mul_coord_inc {u w : ℝ≥0} (huw : u ≤ w) {Z : Ω → ℝ}
    (hZ : Measurable[ℱ u] Z) :
    Z ⟂ᵢ[P] fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l') := by
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x l * x l' :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) l').continuous.measurable
  have heq : (fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l')) =
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x l * x l') ∘ fun ω ↦ B w ω - B u ω := by
    funext ω
    simp
  rw [heq]
  exact (hB.indepFun_inc huw hZ).comp measurable_id hg

variable (hll' : l ≠ l')
include hll'

/-- The product of the increments of two distinct coordinates is square integrable. -/
private lemma memLp_mul_coord_inc (u w : ℝ≥0) :
    MemLp (fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l')) 2 P := by
  have hl := hB.isFilteredPreBrownianReal_coord l
  have hl' := hB.isFilteredPreBrownianReal_coord l'
  have := hl.isGaussianProcess.isProbabilityMeasure
  have hind : (fun ω ↦ (B w ω l - B u ω l) ^ 2) ⟂ᵢ[P] fun ω ↦ (B w ω l' - B u ω l') ^ 2 :=
    (hB.indepFun_coord_inc_of_ne hll' u w u w).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)
  have hm : Measurable fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l') :=
    (hl.measurable_inc u w).mul (hl'.measurable_inc u w)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (hind.integrable_mul (hl.memLp_inc u w).integrable_sq
    (hl'.memLp_inc u w).integrable_sq).congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply]
  ring

/-- The product of the increments of two distinct coordinates is centred. -/
private lemma integral_mul_coord_inc (u w : ℝ≥0) :
    ∫ ω, (B w ω l - B u ω l) * (B w ω l' - B u ω l') ∂P = 0 := by
  have hl := hB.isFilteredPreBrownianReal_coord l
  have hl' := hB.isFilteredPreBrownianReal_coord l'
  rw [(hB.indepFun_coord_inc_of_ne hll' u w u w).integral_fun_mul_eq_mul_integral
    (hl.measurable_inc u w).aestronglyMeasurable (hl'.measurable_inc u w).aestronglyMeasurable,
    integral_sub (hl.integrable_eval w) (hl.integrable_eval u), hl.integral_eval,
    hl.integral_eval, sub_zero, zero_mul]

/-- The mean square of the product of the increments of two distinct coordinates over `[u, w]` is
`(w - u)²`. -/
private lemma integral_sq_mul_coord_inc {u w : ℝ≥0} (huw : u ≤ w) :
    ∫ ω, ((B w ω l - B u ω l) * (B w ω l' - B u ω l')) ^ 2 ∂P = ((w : ℝ) - u) ^ 2 := by
  have hl := hB.isFilteredPreBrownianReal_coord l
  have hl' := hB.isFilteredPreBrownianReal_coord l'
  have hind : (fun ω ↦ (B w ω l - B u ω l) ^ 2) ⟂ᵢ[P] fun ω ↦ (B w ω l' - B u ω l') ^ 2 :=
    (hB.indepFun_coord_inc_of_ne hll' u w u w).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)
  simp_rw [mul_pow]
  rw [hind.integral_fun_mul_eq_mul_integral
    ((hl.measurable_inc u w).pow_const 2).aestronglyMeasurable
    ((hl'.measurable_inc u w).pow_const 2).aestronglyMeasurable, hl.integral_inc_sq huw,
    hl'.integral_inc_sq huw]
  ring

end Products

/-- **The computation behind `dB_l dB_l' = 0`** (Øksendal, proof of Theorem 4.2.1): for an
`m`-dimensional Brownian motion `B` for `ℱ`, distinct coordinates `l ≠ l'`, times
`τ_0 ≤ τ_1 ≤ ⋯`, and random variables `a_j` bounded by `M`, each `ℱ_{τ_j}`-measurable,
`E[(∑_{j<N} a_j ΔB_l(j) ΔB_l'(j))²] = ∑_{j<N} E[a_j²] (Δτ_j)²`, where
`ΔB_l(j) = B_l(τ_{j+1}) - B_l(τ_j)` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem integral_sq_sum_mul_inc_mul_inc (hB : IsFilteredPreBrownianMotion B ℱ P) {l l' : Fin m}
    (hll' : l ≠ l') {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, a j ω *
        ((B (τ (j + 1)) ω l - B (τ j) ω l) * (B (τ (j + 1)) ω l' - B (τ j) ω l'))) ^ 2 ∂P =
      ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ((τ (j + 1) : ℝ) - τ j) ^ 2 := by
  have := (hB.isFilteredPreBrownianReal_coord l).isGaussianProcess.isProbabilityMeasure
  have hle : ∀ j, τ j ≤ τ (j + 1) := fun j ↦ hτ (Nat.le_succ j)
  refine (integral_sq_sum_mul_of_indepFun (X := fun j ω ↦
      (B (τ (j + 1)) ω l - B (τ j) ω l) * (B (τ (j + 1)) ω l' - B (τ j) ω l')) hτ ham hab
    (fun j ↦ measurable_mul_coord_inc hB (hle j))
    (fun j ↦ memLp_mul_coord_inc hB hll' _ _) (fun j ↦ integral_mul_coord_inc hB hll' _ _)
    (fun j _ hZ ↦ indepFun_mul_coord_inc hB (hle j) hZ) N).trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_sq_mul_coord_inc hB hll' (hle j)]

/-! ### The limit as the mesh tends to `0` -/

/-- The cells of a partition are nonnegative and at most its mesh. -/
private lemma coe_sub_le_mesh {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {K j : ℕ}
    (hj : j ∈ Finset.range K) :
    0 ≤ (τ (j + 1) : ℝ) - τ j ∧
      (τ (j + 1) : ℝ) - τ j ≤ (((Finset.range K).sup fun j ↦ τ (j + 1) - τ j : ℝ≥0) : ℝ) := by
  have hle : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  refine ⟨sub_nonneg.2 (by exact_mod_cast hle), ?_⟩
  rw [← NNReal.coe_sub hle]
  exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦ τ (j + 1) - τ j) hj)

/-- The cells of a partition of `[0, t]` add up to `t`. -/
private lemma sum_coe_sub_eq_of_partition {τ : ℕ → ℝ≥0} {K : ℕ} {t : ℝ≥0} (hτ0 : τ 0 = 0)
    (hτK : τ K = t) : ∑ j ∈ Finset.range K, ((τ (j + 1) : ℝ) - τ j) = t :=
  (Finset.sum_range_sub (fun j ↦ (τ j : ℝ)) K).trans (by simp [hτK, hτ0])

/-- A random variable bounded by `M` has mean square at most `M²`. -/
private lemma integral_sq_le_of_abs_le [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : ∀ ω, |f ω| ≤ M) : ∫ ω, f ω ^ 2 ∂P ≤ M ^ 2 := by
  calc ∫ ω, f ω ^ 2 ∂P ≤ ∫ _ω, M ^ 2 ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun ω ↦ by
            nlinarith [abs_nonneg (f ω), sq_abs (f ω), hf ω])
    _ = M ^ 2 := by simp

/-- **`dB_l dB_l' = 0` for distinct coordinates, in `L²`** (Øksendal, Theorem 4.2.1): for an
`m`-dimensional Brownian motion `B` for `ℱ`, coordinates `l ≠ l'`, partitions
`0 = τ_{N,0} ≤ τ_{N,1} ≤ ⋯ ≤ τ_{N,K_N} = t` of `[0, t]` whose mesh tends to `0`, and random
variables `a_{N,j}` bounded by a common `C`, each `ℱ_{τ_{N,j}}`-measurable,
`∑_j a_{N,j} ΔB_l(j) ΔB_l'(j) → 0` in `L²(P)`, where `ΔB_l(j) = B_l(τ_{N,j+1}) - B_l(τ_{N,j})`. -/
theorem tendsto_eLpNorm_sum_mul_inc_mul_inc_of_mesh (hB : IsFilteredPreBrownianMotion B ℱ P)
    {l l' : Fin m} (hll' : l ≠ l')
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (a : ℕ → ℕ → Ω → ℝ) (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) (C : ℝ)
    (hab : ∀ N j ω, |a N j ω| ≤ C) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (K N), a N j ω *
        ((B (τ N (j + 1)) ω l - B (τ N j) ω l) * (B (τ N (j + 1)) ω l' - B (τ N j) ω l')))
      2 P) atTop (𝓝 0) := by
  have := (hB.isFilteredPreBrownianReal_coord l).isGaussianProcess.isProbabilityMeasure
  have haL : ∀ N j, MemLp (a N j) ⊤ P := fun N j ↦
    MemLp.of_bound ((ham N j).mono (ℱ.le _) le_rfl).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hab N j ω)
  have hmesh' := NNReal.tendsto_coe.2 hmesh
  rw [NNReal.coe_zero] at hmesh'
  have hlim := hmesh'.const_mul (C ^ 2 * (t : ℝ))
  rw [mul_zero] at hlim
  have hbound : ∀ N, ∫ ω, (∑ j ∈ Finset.range (K N), a N j ω *
      ((B (τ N (j + 1)) ω l - B (τ N j) ω l) * (B (τ N (j + 1)) ω l' - B (τ N j) ω l'))) ^ 2 ∂P ≤
        C ^ 2 * (t : ℝ) *
          (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) := by
    intro N
    rw [integral_sq_sum_mul_inc_mul_inc hB hll' (hτ N) (ham N) (hab N) (K N)]
    calc ∑ j ∈ Finset.range (K N), (∫ ω, a N j ω ^ 2 ∂P) * ((τ N (j + 1) : ℝ) - τ N j) ^ 2
        ≤ ∑ j ∈ Finset.range (K N), C ^ 2 *
            ((((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) *
              ((τ N (j + 1) : ℝ) - τ N j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨h0, h1⟩ := coe_sub_le_mesh (hτ N) hj
          exact mul_le_mul (integral_sq_le_of_abs_le (hab N j))
            (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]) (sq_nonneg _) (sq_nonneg _)
      _ = C ^ 2 * (t : ℝ) *
            (((Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j : ℝ≥0) : ℝ) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, sum_coe_sub_eq_of_partition (hτ0 N) (hτK N)]
          ring
  refine tendsto_eLpNorm_of_tendsto_integral_sq (fun N ↦ ?_) ?_
  · exact memLp_finsetSum (Finset.range (K N)) fun j _ ↦
      (haL N j).fun_mul (memLp_mul_coord_inc hB hll' _ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      (Eventually.of_forall hbound)

/-- **`dB_l dB_l' = 0` for distinct coordinates, in probability** (Øksendal, Theorem 4.2.1): with
the hypotheses of `tendsto_eLpNorm_sum_mul_inc_mul_inc_of_mesh`,
`∑_j a_{N,j} ΔB_l(j) ΔB_l'(j) → 0` in probability as the mesh tends to `0`. -/
theorem tendstoInMeasure_sum_mul_inc_mul_inc_of_mesh (hB : IsFilteredPreBrownianMotion B ℱ P)
    {l l' : Fin m} (hll' : l ≠ l')
    (hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)
    (hmesh : Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop
      (𝓝 0))
    (a : ℕ → ℕ → Ω → ℝ) (ham : ∀ N j, Measurable[ℱ (τ N j)] (a N j)) (C : ℝ)
    (hab : ∀ N j ω, |a N j ω| ≤ C) :
    TendstoInMeasure P (fun N ω ↦ ∑ j ∈ Finset.range (K N), a N j ω *
        ((B (τ N (j + 1)) ω l - B (τ N j) ω l) * (B (τ N (j + 1)) ω l' - B (τ N j) ω l')))
      atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  simpa only [sub_zero] using
    tendsto_eLpNorm_sum_mul_inc_mul_inc_of_mesh hB hll' hτ hτ0 hτK hmesh a ham C hab

end AnalysisBase.Stochastic
