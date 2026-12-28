/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation
import AnalysisBase.Stochastic.FilteredBrownianMotionLaw
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.GridSampleApprox
import AnalysisBase.Stochastic.GridSum
import AnalysisBase.Stochastic.GridSumLimit
import AnalysisBase.Stochastic.LawLimit
import AnalysisBase.Stochastic.ProcessLaw
import AnalysisBase.Stochastic.SDECoefficients
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.Stochastic.SDEPicardIterates
import AnalysisBase.Stochastic.SDEPicardSolution

/-! # Weak uniqueness of solutions of stochastic differential equations

Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1: if `b` and `σ` satisfy the conditions
of Theorem 5.2.1, then two solutions of `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`,
possibly on different probability spaces with different Brownian motions and filtrations, whose
initial values have the same law, have the same finite-dimensional distributions at times `≤ T`.

The proof is the book's: on each space the solution is the limit of the Picard iterates, and the
iterates have the same laws on both spaces.

* On each space, `exists_sde_picard_iterates` gives Picard iterates `Y_k`, with `Y_0 = Z` and
  `Y_{k+1}(t) = Z + ∫_0^t b(s, Y_k(s)) ds + ∫_0^t σ(s, Y_k(s)) dB_s` almost surely for each
  `t ≤ T`, and `tendstoInMeasure_of_isSDESolution` gives `Y_k(t) → X_t` in probability. Equality
  of laws passes to limits in probability (`map_eq_map_of_tendstoInMeasure`).
* By induction on `k`, the path `t ↦ (Z, Y_k(t ∧ T), B_{t ∧ T})`, a random element of
  `ℝ≥0 → ℝⁿ × ℝⁿ × ℝᵐ` with the product σ-algebra, has the same law on both spaces. It is enough
  to compare its finite-dimensional laws (`map_eq_map_of_forall_finset`). For `k = 0` this is the
  joint law of `Z` and `B` (`map_initial_brownian_eq`).
* The step: at finitely many times `s_i ≤ T`, `Y_{k+1}(s_i)` is almost surely a fixed function of
  `Z`, `B(s_i)`, the drifts `∫_0^{s_i} b(r, Y_k(r)) dr` and the Itô integrals
  `∫_0^{s_i} σ(r, Y_k(r)) dB_r`. Both integrals are limits in probability of grid sums along
  Doob's shifted grids (`tendstoInMeasure_gridSum_integral`,
  `tendstoInMeasure_gridSum_itoIntegralW`), with one sequence of truncation levels, meshes and
  shifts for both spaces (`exists_gridErr_tendsto_zero`). A grid sum is a measurable function of
  the path of `(Z, Y_k, B)`, so it has the same law on both spaces, and equality of laws passes
  to the limit.

No continuity in time and no canonical space are used: the coefficients are only measurable in
time, and the shifted grids sample the integrands at single times.

## Main results

* `AnalysisBase.Stochastic.map_eq_map_of_isSDESolution`: weak uniqueness (Øksendal,
  Lemma 5.3.1).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Helpers -/

section Helpers

/-- A coordinate of `EuclideanSpace ℝ (Fin n)` is measurable. -/
private lemma measurable_euclidean_apply {n : ℕ} (i : Fin n) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- A process in `L²(dt ⊗ P)` on `[S, T] × Ω` has `E ∫_S^T f² dt < ∞`, as an iterated lower
integral. -/
private lemma lintegral_lintegral_sq_lt_top_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f))
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    ∫⁻ ω, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P < ∞ := by
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hfm.aestronglyMeasurable).1 hf.eLpNorm_lt_top
  have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖f p.1 p.2‖ₑ ^ 2) ((timeVolume S T).prod P) :=
    (hfm.enorm.pow_const 2).aemeasurable
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
  have heq : ∫⁻ z, ‖f z.1 z.2‖ₑ ^ 2 ∂((timeVolume S T).prod P) =
      ∫⁻ ω, ∫⁻ t, ‖f t ω‖ₑ ^ 2 ∂(timeVolume S T) ∂P := by
    rw [lintegral_prod _ hm]
    exact lintegral_lintegral_swap hm
  rw [← heq]
  exact h

/-- The coordinates of coefficients of linear growth (5.2.1) grow at most linearly. -/
private lemma abs_coord_le_of_growth {n m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖)) :
    (∀ t ≤ T, ∀ x i, |b t x i| ≤ C * (1 + ‖x‖)) ∧
      ∀ t ≤ T, ∀ x i j, |σ t x i j| ≤ C * (1 + ‖x‖) := by
  refine ⟨fun t ht x i ↦ ?_, fun t ht x i j ↦ ?_⟩
  · have h1 : |b t x i| ≤ ‖b t x‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (b t x) i
    exact h1.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hC t ht x))
  · have h1 : σ t x i j ^ 2 ≤ ∑ k, ∑ l, σ t x k l ^ 2 :=
      (Finset.single_le_sum (f := fun l ↦ σ t x i l ^ 2) (fun l _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ l, σ t x k l ^ 2)
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (Real.abs_le_sqrt h1).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC t ht x))

/-- A coefficient of linear growth along a process with `E ∫_0^T |Y|² < ∞` has
`E ∫_0^s h(t, Y_t)² dt < ∞` for `s ≤ T`. -/
private lemma lintegral_sq_comp_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {T s : ℝ≥0} (hs : s ≤ T) {C : ℝ}
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable (Function.uncurry h))
    (hC : ∀ t ≤ T, ∀ x, |h t x| ≤ C * (1 + ‖x‖)) {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable (Function.uncurry Y))
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) :
    ∫⁻ ω, ∫⁻ t, ‖h t (Y t ω)‖ₑ ^ 2 ∂(timeVolume 0 s) ∂P < ∞ := by
  have hY2s : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 s) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono' (timeVolume_zero_mono hs) le_rfl) hY2
  exact lintegral_lintegral_sq_lt_top_of_memLp (measurable_uncurry_comp_process hh hY)
    (memLp_comp_process_of_le hh hY (fun t ht x ↦ hC t (ht.trans hs) x) hY2s)

end Helpers

/-! ### The path of `(Z, Y, B)` and the grid approximation -/

section Path

/-- The path of `(Z, Y, B)` frozen after `T`: at time `t`, `(Z, Y_{t ∧ T}, B_{t ∧ T})`. -/
private def sdePath {Ω : Type*} {n m : ℕ} (Z : Ω → EuclideanSpace ℝ (Fin n))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (T : ℝ≥0) (ω : Ω) :
    ℝ≥0 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  fun t ↦ (Z ω, Y (min t T) ω, B (min t T) ω)

/-- The frozen path is a measurable map into the product space. -/
private lemma measurable_sdePath {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hZ : Measurable Z)
    (hY : Measurable (Function.uncurry Y)) (hB : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    Measurable (sdePath Z Y B T) :=
  Measurable.of_eval fun _ ↦ hZ.prodMk (hY.of_uncurry_left.prodMk (hB _))

/-- The coefficients of the Picard recursion along `Y` at the times `s_i = i ∧ T`, `i ∈ I`:
the coordinates `b_{i'}(r, Y_r)` and the entries `σ_{i'j}(r, Y_r)`. -/
private def picardFamily {Ω : Type*} {n m : ℕ}
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (I : Finset ℝ≥0) :
    (I × Fin n) ⊕ (I × Fin n × Fin m) → ℝ≥0 → Ω → ℝ :=
  Sum.elim (fun p r ω ↦ b r (Y r ω) p.2) fun p r ω ↦ σ r (Y r ω) p.2.1 p.2.2

/-- The end of the interval of each member of `picardFamily`: `s_i = i ∧ T`. -/
private def picardTimes {n m : ℕ} (T : ℝ≥0) (I : Finset ℝ≥0) :
    (I × Fin n) ⊕ (I × Fin n × Fin m) → ℝ≥0 :=
  Sum.elim (fun p ↦ min (p.1 : ℝ≥0) T) fun p ↦ min (p.1 : ℝ≥0) T

/-- The grid approximation, read off a path `x` of `(Z, Y, B)`: `Z`, the values `B(s_i)` at
`s_i = i ∧ T`, `i ∈ I`, and the grid sums of the coefficients along `Y` on `[0, s_i]`, against
`dr` for the drift and against `dB_j` for the diffusion. -/
private noncomputable def picardGrid {n m : ℕ}
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) (T : ℝ≥0) (I : Finset ℝ≥0)
    (M δ θ : ℝ)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × (I → EuclideanSpace ℝ (Fin m))) ×
      ((I × Fin n → ℝ) × (I × Fin n × Fin m → ℝ)) :=
  (((x 0).1, fun i ↦ (x (min (i : ℝ≥0) T)).2.2),
    (fun p ↦ gridSum 0 (min (p.1 : ℝ≥0) T) M δ θ (fun r ↦ b r (x r).2.1 p.2) fun r ↦ (r : ℝ),
      fun p ↦ gridSum 0 (min (p.1 : ℝ≥0) T) M δ θ (fun r ↦ σ r (x r).2.1 p.2.1 p.2.2)
        fun r ↦ (x r).2.2 p.2.2))

/-- The right side of the Picard recursion at the times `s_i`, `i ∈ I`, as a function of `Z`, the
`B(s_i)`, the drifts and the Itô integrals: `(Z, Z + drift + ∑_j integral_j, B(s_i))`. -/
private def picardRhs {n m : ℕ} (I : Finset ℝ≥0)
    (x : (EuclideanSpace ℝ (Fin n) × (I → EuclideanSpace ℝ (Fin m))) ×
      ((I × Fin n → ℝ) × (I × Fin n × Fin m → ℝ))) :
    I → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  fun i ↦ (x.1.1, WithLp.toLp 2 fun i' ↦ x.1.1 i' + x.2.1 (i, i') + ∑ j, x.2.2 (i, i', j),
    x.1.2 i)

/-- The grid approximation is a measurable function of the path. -/
private lemma measurable_picardGrid {n m : ℕ}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) (T : ℝ≥0)
    (I : Finset ℝ≥0) (M δ θ : ℝ) : Measurable (picardGrid b σ T I M δ θ) := by
  refine ((measurable_pi_apply 0).fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply _).snd.snd)).prodMk
    ((Measurable.of_eval fun p ↦ ?_).prodMk (Measurable.of_eval fun p ↦ ?_))
  · exact measurable_gridSum _ _ _ _ _ (fun r ↦ (measurable_euclidean_apply p.2).comp
      (hb.of_uncurry_left.comp (measurable_pi_apply r).snd.fst)) fun r ↦ measurable_const
  · exact measurable_gridSum _ _ _ _ _ (fun r ↦ (measurable_pi_apply p.2.2).comp
      ((measurable_pi_apply p.2.1).comp (hσ.of_uncurry_left.comp (measurable_pi_apply r).snd.fst)))
      fun r ↦ (measurable_euclidean_apply p.2.2).comp (measurable_pi_apply r).snd.snd

/-- The right side of the recursion is a measurable function of its arguments. -/
private lemma measurable_picardRhs {n m : ℕ} (I : Finset ℝ≥0) :
    Measurable (picardRhs (n := n) (m := m) I) := by
  refine Measurable.of_eval fun i ↦ measurable_fst.fst.prodMk (Measurable.prodMk ?_
    ((measurable_pi_apply i).comp measurable_fst.snd))
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i' ↦ ?_)
  exact (((measurable_euclidean_apply i').comp measurable_fst.fst).add
    ((measurable_pi_apply (i, i')).comp measurable_snd.fst)).add
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply (i, i', j)).comp measurable_snd.snd)

end Path

/-! ### The laws of the Picard iterates -/

section Laws

/-- The members of `picardFamily` are jointly measurable and square integrable on their
intervals. -/
private lemma picardFamily_measurable_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {T : ℝ≥0} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : Measurable (Function.uncurry Y))
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) (I : Finset ℝ≥0) :
    (∀ a, Measurable (Function.uncurry (picardFamily b σ Y I a))) ∧
      ∀ a, ∫⁻ ω, ∫⁻ t, ‖picardFamily b σ Y I a t ω‖ₑ ^ 2
        ∂(timeVolume 0 (picardTimes T I a)) ∂P < ∞ := by
  obtain ⟨hbi, hσij⟩ := abs_coord_le_of_growth hC
  have hbm : ∀ i' : Fin n, Measurable (Function.uncurry fun t x ↦ b t x i') := fun i' ↦
    (measurable_euclidean_apply i').comp hb
  have hσm : ∀ (i' : Fin n) (j : Fin m), Measurable (Function.uncurry fun t x ↦ σ t x i' j) :=
    fun i' j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i').comp hσ)
  refine ⟨?_, ?_⟩
  · rintro (p | p)
    · exact measurable_uncurry_comp_process (hbm p.2) hYm
    · exact measurable_uncurry_comp_process (hσm p.2.1 p.2.2) hYm
  · rintro (p | p)
    · exact lintegral_sq_comp_lt_top (min_le_right _ _) (hbm p.2)
        (fun t ht x ↦ hbi t ht x p.2) hYm hY2
    · exact lintegral_sq_comp_lt_top (min_le_right _ _) (hσm p.2.1 p.2.2)
        (fun t ht x ↦ hσij t ht x p.2.1 p.2.2) hYm hY2

/-- **The first iterate**: the frozen path of `(Z, Z, B)` has the same law on both spaces, since
the joint finite-dimensional laws of `Z` and `B` depend only on the law of `Z`
(`map_initial_brownian_eq`). -/
private lemma map_sdePath_initial {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ} (T : ℝ≥0)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable[ℱ 0] Z) {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)}
    {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'} (hB' : IsFilteredPreBrownianMotion B' ℱ' P')
    {Z' : Ω' → EuclideanSpace ℝ (Fin n)} (hZ' : Measurable[ℱ' 0] Z')
    (hZZ' : P.map Z = P'.map Z') :
    P.map (sdePath Z (fun _ ↦ Z) B T) = P'.map (sdePath Z' (fun _ ↦ Z') B' T) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl
  have hB'm : ∀ t, Measurable (B' t) := fun t ↦ (hB'.adapted t).mono (ℱ'.le t) le_rfl
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  have hZ'm : Measurable Z' := hZ'.mono (ℱ'.le 0) le_rfl
  refine map_eq_map_of_forall_finset
    (measurable_sdePath (Y := fun _ ↦ Z) hZm (hZm.comp measurable_snd) hBm T)
    (measurable_sdePath (Y := fun _ ↦ Z') hZ'm (hZ'm.comp measurable_snd) hB'm T) fun I ↦ ?_
  let e := I.equivFin
  let t : Fin I.card → ℝ≥0 := fun j ↦ min (e.symm j : ℝ≥0) T
  let Ψ : EuclideanSpace ℝ (Fin n) × (Fin I.card → EuclideanSpace ℝ (Fin m)) →
      (I → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun x i ↦ (x.1, x.1, x.2 (e i))
  have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦
    measurable_fst.prodMk (measurable_fst.prodMk ((measurable_pi_apply (e i)).comp measurable_snd))
  have hU : Measurable fun ω ↦ (Z ω, fun j ↦ B (t j) ω) :=
    hZm.prodMk (Measurable.of_eval fun j ↦ hBm _)
  have hU' : Measurable fun ω ↦ (Z' ω, fun j ↦ B' (t j) ω) :=
    hZ'm.prodMk (Measurable.of_eval fun j ↦ hB'm _)
  have h := congrArg (Measure.map Ψ) (map_initial_brownian_eq hB hB' hZ hZ' hZZ' t)
  rw [Measure.map_map hΨ hU, Measure.map_map hΨ hU'] at h
  convert h using 2 <;> funext ω i <;> simp [sdePath, Ψ, t, e]

/-- **One space's half of the induction step.** Let `Y` be jointly measurable and adapted, with
`E ∫_0^T |Y|² < ∞`, and let `Y₁` satisfy the Picard recursion
`Y₁(t) = Z + ∫_0^t b(s, Y_s) ds + ∫_0^t σ(s, Y_s) dB_s` almost surely for each `t ≤ T`. Along
truncation levels, meshes and shifts for which the grid errors of the coefficients tend to `0`,
the grid approximations read off the path of `(Z, Y, B)` converge in probability to some `U`, and
the joint law of `(Z, Y₁, B)` at the times `i ∧ T`, `i ∈ I`, is the image of the law of `U` under
`picardRhs`. -/
private lemma exists_tendstoInMeasure_picardGrid {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {T : ℝ≥0} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable Z) {Y Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hY₁ : ∀ t ≤ T, ∀ i, (fun ω ↦ Y₁ t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω)
    (I : Finset ℝ≥0) {M δ θ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (herr : ∀ a, Tendsto (fun N ↦ gridErr 0 (picardTimes T I a) (M N) (δ N) (θ N)
      (picardFamily b σ Y I a) P) atTop (𝓝 0)) :
    ∃ U : Ω → (EuclideanSpace ℝ (Fin n) × (I → EuclideanSpace ℝ (Fin m))) ×
        ((I × Fin n → ℝ) × (I × Fin n × Fin m → ℝ)),
      TendstoInMeasure P (fun N ↦ picardGrid b σ T I (M N) (δ N) (θ N) ∘ sdePath Z Y B T)
        atTop U ∧
      P.map (fun ω (i : I) ↦ sdePath Z Y₁ B T ω i) = (P.map U).map (picardRhs I) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl
  obtain ⟨hbi, -⟩ := abs_coord_le_of_growth hC
  have hbm : ∀ i' : Fin n, Measurable (Function.uncurry fun t x ↦ b t x i') := fun i' ↦
    (measurable_euclidean_apply i').comp hb
  have hσm : ∀ (i' : Fin n) (j : Fin m), Measurable (Function.uncurry fun t x ↦ σ t x i' j) :=
    fun i' j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i').comp hσ)
  -- the grid sums converge: drifts, then Itô integrals
  have hDr : TendstoInMeasure P (fun N ω (p : I × Fin n) ↦ gridSum 0 (min (p.1 : ℝ≥0) T)
      (M N) (δ N) (θ N) (fun r ↦ b r (Y r ω) p.2) fun r ↦ (r : ℝ)) atTop
      (fun ω p ↦ ∫ r, b r (Y r ω) p.2 ∂(timeVolume 0 (min (p.1 : ℝ≥0) T))) :=
    tendstoInMeasure_pi fun p ↦ tendstoInMeasure_gridSum_integral zero_le
      (measurable_uncurry_comp_process (hbm p.2) hYm)
      (lintegral_sq_comp_lt_top (min_le_right _ _) (hbm p.2) (fun t ht x ↦ hbi t ht x p.2)
        hYm hY2) hδ (herr (Sum.inl p))
  have hIt : TendstoInMeasure P (fun N ω (p : I × Fin n × Fin m) ↦ gridSum 0
      (min (p.1 : ℝ≥0) T) (M N) (δ N) (θ N) (fun r ↦ σ r (Y r ω) p.2.1 p.2.2)
        fun r ↦ B r ω p.2.2) atTop
      (fun ω p ↦ itoIntegralW (fun r ω ↦ B r ω p.2.2) ℱ P 0 (min (p.1 : ℝ≥0) T)
        (fun r ω ↦ σ r (Y r ω) p.2.1 p.2.2) ω) :=
    tendstoInMeasure_pi fun p ↦ tendstoInMeasure_gridSum_itoIntegralW
      (hB.isFilteredPreBrownianReal_coord p.2.2) zero_le
      (measurable_uncurry_comp_process (hσm p.2.1 p.2.2) hYm)
      (adapted_comp_process (hσm p.2.1 p.2.2) hYa) hδ (herr (Sum.inr p))
  -- the grid approximations, along the path
  have hgrid : ∀ N, picardGrid b σ T I (M N) (δ N) (θ N) ∘ sdePath Z Y B T = fun ω ↦
      ((Z ω, fun (i : I) ↦ B (min (i : ℝ≥0) T) ω),
        (fun (p : I × Fin n) ↦ gridSum 0 (min (p.1 : ℝ≥0) T) (M N) (δ N) (θ N)
            (fun r ↦ b r (Y r ω) p.2) fun r ↦ (r : ℝ),
          fun (p : I × Fin n × Fin m) ↦ gridSum 0 (min (p.1 : ℝ≥0) T) (M N) (δ N) (θ N)
            (fun r ↦ σ r (Y r ω) p.2.1 p.2.2) fun r ↦ B r ω p.2.2)) := by
    intro N
    funext ω
    have hr : ∀ (i : I) (r : ℝ≥0), r ∈ Set.Icc 0 (min (i : ℝ≥0) T) → min r T = r :=
      fun i r hr ↦ min_eq_left (hr.2.trans (min_le_right _ _))
    simp only [Function.comp_apply, picardGrid, sdePath]
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) (Prod.ext (funext fun p ↦ ?_)
      (funext fun p ↦ ?_))
    · simp only [min_eq_left (min_le_right (i : ℝ≥0) T)]
    · dsimp only
      exact gridSum_congr zero_le (fun r hr' ↦ by simp only [hr p.1 r hr']) fun _ _ ↦ rfl
    · dsimp only
      exact gridSum_congr zero_le (fun r hr' ↦ by simp only [hr p.1 r hr'])
        fun r hr' ↦ by simp only [hr p.1 r hr']
  have hconv : TendstoInMeasure P
      (fun N ↦ picardGrid b σ T I (M N) (δ N) (θ N) ∘ sdePath Z Y B T) atTop
      (fun ω ↦ ((Z ω, fun (i : I) ↦ B (min (i : ℝ≥0) T) ω),
        (fun (p : I × Fin n) ↦ ∫ r, b r (Y r ω) p.2 ∂(timeVolume 0 (min (p.1 : ℝ≥0) T)),
          fun (p : I × Fin n × Fin m) ↦ itoIntegralW (fun r ω ↦ B r ω p.2.2) ℱ P 0
            (min (p.1 : ℝ≥0) T) (fun r ω ↦ σ r (Y r ω) p.2.1 p.2.2) ω))) := by
    simp only [hgrid]
    exact tendstoInMeasure_prodMk (tendstoInMeasure_const_self _)
      (tendstoInMeasure_prodMk hDr hIt)
  have hUm := hconv.aemeasurable fun N ↦
    ((measurable_picardGrid hb hσ T I _ _ _).comp (measurable_sdePath hZ hYm hBm T)).aemeasurable
  refine ⟨_, hconv, ?_⟩
  -- `Y₁` at the times `i ∧ T` is almost surely the right side of the recursion
  have hall : ∀ᵐ ω ∂P, ∀ (i : I) (i' : Fin n), Y₁ (min (i : ℝ≥0) T) ω i' =
      Z ω i' + ∫ r, b r (Y r ω) i' ∂(timeVolume 0 (min (i : ℝ≥0) T)) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 (min (i : ℝ≥0) T)
          (fun r ω ↦ σ r (Y r ω) i' j) ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun i' ↦ hY₁ _ (min_le_right _ _) i'
  have hae : (fun ω (i : I) ↦ sdePath Z Y₁ B T ω i) =ᵐ[P] picardRhs I ∘ fun ω ↦
      ((Z ω, fun (i : I) ↦ B (min (i : ℝ≥0) T) ω),
        (fun (p : I × Fin n) ↦ ∫ r, b r (Y r ω) p.2 ∂(timeVolume 0 (min (p.1 : ℝ≥0) T)),
          fun (p : I × Fin n × Fin m) ↦ itoIntegralW (fun r ω ↦ B r ω p.2.2) ℱ P 0
            (min (p.1 : ℝ≥0) T) (fun r ω ↦ σ r (Y r ω) p.2.1 p.2.2) ω)) := by
    filter_upwards [hall] with ω hω
    funext i
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [Function.comp_apply, picardRhs, sdePath]
    ext i'
    simp only
    exact hω i i'
  rw [Measure.map_congr hae, AEMeasurable.map_map_of_aemeasurable
    (measurable_picardRhs I).aemeasurable hUm]

/-- **The induction step**: if the frozen paths of `(Z, Y, B)` and `(Z', Y', B')` have the same
law, then so have those of `(Z, Y₁, B)` and `(Z', Y₁', B')`, where `Y₁` and `Y₁'` are the next
Picard iterates. One sequence of grids serves both spaces (`exists_gridErr_tendsto_zero`). -/
private lemma map_sdePath_succ {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable Z) {Y Y₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hYm : Measurable (Function.uncurry Y)) (hYa : Adapted ℱ Y)
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    (hY₁m : Measurable (Function.uncurry Y₁))
    (hY₁ : ∀ t ≤ T, ∀ i, (fun ω ↦ Y₁ t ω i) =ᵐ[P] fun ω ↦
      Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    (hB' : IsFilteredPreBrownianMotion B' ℱ' P') {Z' : Ω' → EuclideanSpace ℝ (Fin n)}
    (hZ' : Measurable Z') {Y' Y₁' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY'm : Measurable (Function.uncurry Y')) (hY'a : Adapted ℱ' Y')
    (hY'2 : ∫⁻ ω, ∫⁻ t, ‖Y' t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P' < ∞)
    (hY₁'m : Measurable (Function.uncurry Y₁'))
    (hY₁' : ∀ t ≤ T, ∀ i, (fun ω ↦ Y₁' t ω i) =ᵐ[P'] fun ω ↦
      Z' ω i + ∫ s, b s (Y' s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B' s ω j) ℱ' P' 0 t (fun s ω ↦ σ s (Y' s ω) i j) ω)
    (hlaw : P.map (sdePath Z Y B T) = P'.map (sdePath Z' Y' B' T)) :
    P.map (sdePath Z Y₁ B T) = P'.map (sdePath Z' Y₁' B' T) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hP' : IsProbabilityMeasure P' := hB'.toIsPreBrownianMotion.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB.adapted t).mono (ℱ.le t) le_rfl
  have hB'm : ∀ t, Measurable (B' t) := fun t ↦ (hB'.adapted t).mono (ℱ'.le t) le_rfl
  refine map_eq_map_of_forall_finset (measurable_sdePath hZ hY₁m hBm T)
    (measurable_sdePath hZ' hY₁'m hB'm T) fun I ↦ ?_
  obtain ⟨hFm, hF2⟩ := picardFamily_measurable_lintegral hb hσ hC hYm hY2 I
  obtain ⟨hF'm, hF'2⟩ := picardFamily_measurable_lintegral hb hσ hC hY'm hY'2 I
  obtain ⟨M, δ, θ, hδ, herr, herr'⟩ := exists_gridErr_tendsto_zero hFm hF'm hF2 hF'2
  obtain ⟨U, hU, hlawU⟩ :=
    exists_tendstoInMeasure_picardGrid hb hσ hC hB hZ hYm hYa hY2 hY₁ I hδ herr
  obtain ⟨U', hU', hlawU'⟩ :=
    exists_tendstoInMeasure_picardGrid hb hσ hC hB' hZ' hY'm hY'a hY'2 hY₁' I hδ herr'
  have hg := measurable_picardGrid hb hσ T I
  have hlim : P.map U = P'.map U' := by
    refine map_eq_map_of_tendstoInMeasure hU hU'
      (fun N ↦ ((hg _ _ _).comp (measurable_sdePath hZ hYm hBm T)).aemeasurable)
      (fun N ↦ ((hg _ _ _).comp (measurable_sdePath hZ' hY'm hB'm T)).aemeasurable) fun N ↦ ?_
    rw [← Measure.map_map (hg _ _ _) (measurable_sdePath hZ hYm hBm T),
      ← Measure.map_map (hg _ _ _) (measurable_sdePath hZ' hY'm hB'm T), hlaw]
  rw [hlawU, hlawU', hlim]

end Laws

/-- **Weak uniqueness of solutions of stochastic differential equations** (Øksendal,
Lemma 5.3.1): let `b` and `σ` be measurable, with linear growth (5.2.1) and Lipschitz (5.2.2) in
`x` for `t ≤ T`. Two solutions of `dX_t = b(t, X_t) dt + σ(t, X_t) dB_t`, `0 ≤ t ≤ T`, possibly on
different probability spaces with different Brownian motions and filtrations, whose initial values
have the same law, have the same finite-dimensional distributions at times `≤ T`. -/
theorem map_eq_map_of_isSDESolution {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable[ℱ 0] Z) (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSDESolution X b σ Z B ℱ P T)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    (hB' : IsFilteredPreBrownianMotion B' ℱ' P') (hBm' : Measurable (Function.uncurry B'))
    (hBc' : ∀ᵐ ω ∂P', Continuous fun t ↦ B' t ω) {Z' : Ω' → EuclideanSpace ℝ (Fin n)}
    (hZ' : Measurable[ℱ' 0] Z') (hZZ' : P.map Z = P'.map Z')
    {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)} (hX' : IsSDESolution X' b σ Z' B' ℱ' P' T)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    P.map (fun ω i ↦ X (t i) ω) = P'.map (fun ω i ↦ X' (t i) ω) := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hP' : IsProbabilityMeasure P' := hB'.toIsPreBrownianMotion.isProbabilityMeasure
  have hBt : ∀ s, Measurable (B s) := fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl
  have hB't : ∀ s, Measurable (B' s) := fun s ↦ (hB'.adapted s).mono (ℱ'.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  have hZ'm : Measurable Z' := hZ'.mono (ℱ'.le 0) le_rfl
  -- `E|Z'|² < ∞`, from the law of `Z`
  have hZ'2 : ∫⁻ ω, ‖Z' ω‖ₑ ^ 2 ∂P' < ∞ := by
    have hg : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ₑ ^ 2 :=
      measurable_enorm.pow_const 2
    have h1 := lintegral_map hg hZ'm (μ := P')
    have h2 := lintegral_map hg hZm (μ := P)
    rw [hZZ'] at h2
    exact (h1.symm.trans h2).trans_lt hZ2
  -- the Picard iterates on both spaces
  obtain ⟨Y, -, -, hY0, hYm, hYa, -, hY2, hYeq, -⟩ :=
    exists_sde_picard_iterates hB hBm hBc hb hσ hC hD hZ hZ2
  obtain ⟨Y', -, -, hY'0, hY'm, hY'a, -, hY'2, hY'eq, -⟩ :=
    exists_sde_picard_iterates hB' hBm' hBc' hb hσ hC hD hZ' hZ'2
  -- the frozen paths of `(Z, Y_k, B)` and `(Z', Y'_k, B')` have the same law
  have hlaw : ∀ k, P.map (sdePath Z (Y k) B T) = P'.map (sdePath Z' (Y' k) B' T) := by
    intro k
    induction k with
    | zero =>
      rw [hY0, hY'0]
      exact map_sdePath_initial T hB hZ hB' hZ' hZZ'
    | succ k ih =>
      exact map_sdePath_succ hb hσ hC hB hZm (hYm k) (hYa k) (hY2 k) (hYm (k + 1)) (hYeq k)
        hB' hZ'm (hY'm k) (hY'a k) (hY'2 k) (hY'm (k + 1)) (hY'eq k) ih
  -- so have the iterates at the times `t i`
  have hπ : Measurable fun x : ℝ≥0 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ fun i ↦ (x (t i)).2.1 :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).snd.fst
  have hlawk : ∀ k, P.map (fun ω i ↦ Y k (t i) ω) = P'.map (fun ω i ↦ Y' k (t i) ω) := by
    intro k
    have h1 : (fun ω i ↦ Y k (t i) ω) =
        (fun x i ↦ (x (t i)).2.1) ∘ sdePath Z (Y k) B T := by
      funext ω i
      simp [sdePath, min_eq_left (ht i)]
    have h2 : (fun ω i ↦ Y' k (t i) ω) =
        (fun x i ↦ (x (t i)).2.1) ∘ sdePath Z' (Y' k) B' T := by
      funext ω i
      simp [sdePath, min_eq_left (ht i)]
    rw [h1, h2, ← Measure.map_map hπ (measurable_sdePath hZm (hYm k) hBt T),
      ← Measure.map_map hπ (measurable_sdePath hZ'm (hY'm k) hB't T), hlaw k]
  -- the iterates converge to the solutions in probability
  refine map_eq_map_of_tendstoInMeasure (U := fun k ω i ↦ Y k (t i) ω)
    (V := fun k ω i ↦ Y' k (t i) ω) ?_ ?_ (fun k ↦ ?_) (fun k ↦ ?_) hlawk
  · exact tendstoInMeasure_pi fun i ↦
      tendstoInMeasure_of_isSDESolution hB hb hσ hC hD hX hYm hYa hY2 hYeq (ht i)
  · exact tendstoInMeasure_pi fun i ↦
      tendstoInMeasure_of_isSDESolution hB' hb hσ hC hD hX' hY'm hY'a hY'2 hY'eq (ht i)
  · exact (Measurable.of_eval fun i ↦ (hYm k).of_uncurry_left).aemeasurable
  · exact (Measurable.of_eval fun i ↦ (hY'm k).of_uncurry_left).aemeasurable

end AnalysisBase.Stochastic
