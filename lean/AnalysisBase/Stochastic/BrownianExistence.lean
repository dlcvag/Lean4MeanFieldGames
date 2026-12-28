/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.BrownianCountable
import AnalysisBase.Stochastic.DyadicExtension
import AnalysisBase.Stochastic.DyadicKolmogorov
import AnalysisBase.Stochastic.BrownianMotionFromReal

/-!
# Existence of Brownian motion

Øksendal, *Stochastic Differential Equations*, Section 2.2, pp. 12–15: Kolmogorov's extension
theorem gives a process with the finite-dimensional laws of Brownian motion, and Kolmogorov's
continuity theorem, with the fourth moment (2.2.14), a continuous version of it. Both are used
here on countable sets of times only.

On `Ω = D → ℝ`, `D` the dyadic times, with the law of Brownian motion at the times of `D`
(`BrownianCountable.lean`), the path `t ↦ ω t` known at the dyadic times has, almost surely,
small dyadic increments (`DyadicKolmogorov.lean`), and then extends continuously
(`DyadicExtension.lean`). The extension, set to `0` where the increments are not small, is the
Brownian motion. Its law at a finite set `I` of times is computed on `S = D ∪ I`: there the
extension of the coordinates at `D` has the same law, by uniqueness of projective limits, and
agrees almost surely with the coordinate at each `t ∈ I`, since the dyadic floors of `t`
converge to `t`.

## Main definitions

* `AnalysisBase.Stochastic.dyadicContinuation x`: the extension of a path `x` from the dyadic
  times when its dyadic increments are small, and `0` otherwise.

## Main statements

* `AnalysisBase.Stochastic.exists_isBrownianReal`: a real Brownian motion with every path
  continuous exists.
* `AnalysisBase.Stochastic.exists_isBrownianMotion`: an `n`-dimensional Brownian motion started at
  any `x` exists.
* `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal`: a jointly measurable pre-Brownian
  motion for a filtration, with every path continuous, exists.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Continuation

/-- The continuous version of a path known at the dyadic times: its extension from the dyadic
times (`dyadicExtension`) when, on every `[0, N]`, its increments between consecutive dyadic points
of level `n` are at most `(9 / 10) ^ n` for all large `n`, and `0` otherwise. -/
noncomputable def dyadicContinuation (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  open Classical in
  if DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x then dyadicExtension x else 0

lemma summable_nine_div_ten_pow : Summable fun n : ℕ ↦ (9 / 10 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Every path of the dyadic continuation is continuous. -/
theorem continuous_dyadicContinuation (x : ℝ≥0 → ℝ) : Continuous (dyadicContinuation x) := by
  unfold dyadicContinuation
  split_ifs with h
  · exact continuous_dyadicExtension summable_nine_div_ten_pow h
  · exact continuous_const

lemma dyadicContinuation_of_bounded {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x) :
    dyadicContinuation x = dyadicExtension x := by
  simp [dyadicContinuation, hx]

lemma dyadicContinuation_of_not_bounded {x : ℝ≥0 → ℝ}
    (hx : ¬ DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x) :
    dyadicContinuation x = 0 := by
  simp [dyadicContinuation, hx]

/-- On a path with small dyadic increments, the values at the dyadic floors of `t` converge to
the continuation at `t`. -/
lemma tendsto_dyadicContinuation {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x) (t : ℝ≥0) :
    Tendsto (fun n ↦ x (dyadicFloor n t)) atTop (𝓝 (dyadicContinuation x t)) := by
  rw [dyadicContinuation_of_bounded hx]
  exact tendsto_dyadicExtension summable_nine_div_ten_pow hx t

/-- The dyadic continuation of a path depends only on its values at the dyadic times. -/
theorem dyadicContinuation_congr {x x' : ℝ≥0 → ℝ}
    (h : ∀ k n : ℕ, x ((k : ℝ≥0) / 2 ^ n) = x' ((k : ℝ≥0) / 2 ^ n)) :
    dyadicContinuation x = dyadicContinuation x' := by
  have hD : DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x ↔
      DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x' := by
    simp only [DyadicIncrementsBounded, h]
  have hE : dyadicExtension x = dyadicExtension x' := by
    funext t
    simp only [dyadicExtension, dyadicFloor, h]
  by_cases hx : DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) x
  · rw [dyadicContinuation_of_bounded hx, dyadicContinuation_of_bounded (hD.mp hx), hE]
  · rw [dyadicContinuation_of_not_bounded hx,
      dyadicContinuation_of_not_bounded fun h' ↦ hx (hD.mpr h')]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a process with measurable values, the event that its dyadic increments are small is
measurable. -/
lemma measurableSet_dyadicIncrementsBounded {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (a : ℕ → ℝ) : MeasurableSet {ω | DyadicIncrementsBounded a (Y · ω)} := by
  simp only [DyadicIncrementsBounded, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  have h1 := hY (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)
  have h2 := hY ((k : ℝ≥0) / 2 ^ n)
  exact measurableSet_le (by fun_prop) measurable_const

/-- For a process with measurable values, the dyadic continuation of its paths is measurable at
each time: it is the pointwise limit of the values at the dyadic floors on the measurable event
where the dyadic increments are small, and `0` off it. -/
theorem measurable_dyadicContinuation {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (t : ℝ≥0) : Measurable fun ω ↦ dyadicContinuation (Y · ω) t := by
  classical
  let G := {ω | DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) (Y · ω)}
  have hG : MeasurableSet G := measurableSet_dyadicIncrementsBounded hY _
  refine measurable_of_tendsto_metrizable (f := fun n ↦ G.piecewise (Y (dyadicFloor n t)) 0)
    (fun n ↦ Measurable.piecewise hG (hY _) measurable_const) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ G
  · simp only [Set.piecewise_eq_of_mem _ _ _ hω]
    exact tendsto_dyadicContinuation hω t
  · simp only [Set.piecewise_eq_of_notMem _ _ _ hω]
    rw [dyadicContinuation_of_not_bounded hω]
    exact tendsto_const_nhds

end Continuation

section Version

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set ℝ≥0} {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The increment between two times of `S` of a pre-Brownian motion at the times of `S` is
centred Gaussian, with variance the distance between the times. -/
lemma IsPreBrownianOn.hasLaw_sub (hY : IsPreBrownianOn S Y P) {s t : ℝ≥0} (hs : s ∈ S)
    (ht : t ∈ S) : HasLaw (fun ω ↦ Y s ω - Y t ω) (gaussianReal 0 (nndist s t)) P := by
  classical
  have hI : (↑({s, t} : Finset ℝ≥0) : Set ℝ≥0) ⊆ S := by
    intro r hr
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact hs
    · exact ht
  exact (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily {s, t}
    ⟨s, by simp⟩ ⟨t, by simp⟩).hasLaw.comp (hY _ hI)

lemma nndist_natCast_succ_div_two_pow (k n : ℕ) :
    nndist (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ((k : ℝ≥0) / 2 ^ n) = (2 ^ n)⁻¹ := by
  apply NNReal.eq
  rw [coe_nndist, NNReal.dist_eq]
  push_cast
  rw [← sub_div, add_sub_cancel_left, one_div, abs_of_nonneg (by positivity)]

/-- The increments of a pre-Brownian motion at the dyadic times between consecutive dyadic points
of level `n` are centred Gaussian with variance `2 ^ (-n)`. -/
lemma IsPreBrownianOn.hasLaw_dyadic_increment (hDS : dyadicTimes ⊆ S)
    (hY : IsPreBrownianOn S Y P) (n k : ℕ) :
    HasLaw (fun ω ↦ Y (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - Y ((k : ℝ≥0) / 2 ^ n) ω)
      (gaussianReal 0 (2 ^ n)⁻¹) P := by
  have h := hY.hasLaw_sub (hDS (natCast_div_pow_mem_dyadicTimes (k + 1) n))
    (hDS (natCast_div_pow_mem_dyadicTimes k n))
  rwa [nndist_natCast_succ_div_two_pow] at h

lemma dyadicFloor_mem_dyadicTimes (n : ℕ) (t : ℝ≥0) : dyadicFloor n t ∈ dyadicTimes :=
  natCast_div_pow_mem_dyadicTimes _ n

/-- The distance from a time to its dyadic floor of level `n` is at most `2 ^ (-n)`. -/
lemma dist_dyadicFloor_le (n : ℕ) (t : ℝ≥0) :
    dist ((dyadicFloor n t : ℝ≥0) : ℝ) (t : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have h1 : ((dyadicFloor n t : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast dyadicFloor_le n t
  have h2 : (t : ℝ) ≤ dyadicFloor n t + ((2 : ℝ) ^ n)⁻¹ := by
    exact_mod_cast le_dyadicFloor_add n t
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- **The dyadic continuation is a version.** For a pre-Brownian motion `Y` at the times of a set
`S` containing the dyadic times, with measurable values, the dyadic continuation of its paths
agrees almost surely with `Y t` at every time `t ∈ S`. -/
theorem IsPreBrownianOn.dyadicContinuation_ae_eq [IsProbabilityMeasure P]
    (hDS : dyadicTimes ⊆ S) (hY : IsPreBrownianOn S Y P) (hYm : ∀ t, Measurable (Y t))
    {t : ℝ≥0} (ht : t ∈ S) :
    (fun ω ↦ dyadicContinuation (Y · ω) t) =ᵐ[P] Y t := by
  have hgood : ∀ᵐ ω ∂P, DyadicIncrementsBounded (fun n ↦ (9 / 10 : ℝ) ^ n) (Y · ω) :=
    ae_abs_dyadic_increment_le (hY.hasLaw_dyadic_increment hDS)
  have h1 : TendstoInMeasure P (fun n ↦ Y (dyadicFloor n t)) atTop
      (fun ω ↦ dyadicContinuation (Y · ω) t) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hYm _).aestronglyMeasurable) ?_
    filter_upwards [hgood] with ω hω
    exact tendsto_dyadicContinuation hω t
  have h2 : TendstoInMeasure P (fun n ↦ Y (dyadicFloor n t)) atTop (Y t) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hbound : ∀ n, P {ω | ε ≤ dist (Y (dyadicFloor n t) ω) (Y t ω)} ≤
        ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ / ε ^ 2) := by
      intro n
      have hlaw := hY.hasLaw_sub (hDS (dyadicFloor_mem_dyadicTimes n t)) ht
      have hm : MemLp (fun ω ↦ Y (dyadicFloor n t) ω - Y t ω) 2 P :=
        hlaw.memLp (memLp_id_gaussianReal 2)
      have hmean : P[fun ω ↦ Y (dyadicFloor n t) ω - Y t ω] = 0 := by
        rw [hlaw.integral_eq, integral_id_gaussianReal]
      have hvar : variance (fun ω ↦ Y (dyadicFloor n t) ω - Y t ω) P =
          dist ((dyadicFloor n t : ℝ≥0) : ℝ) (t : ℝ) := by
        rw [hlaw.variance_eq, variance_id_gaussianReal, coe_nndist, NNReal.dist_eq, Real.dist_eq]
      have hcheb := meas_ge_le_variance_div_sq hm hε
      rw [hmean, hvar] at hcheb
      simp only [sub_zero] at hcheb
      simp only [Real.dist_eq]
      refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact dist_dyadicFloor_le n t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      hbound
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using this.div_const (ε ^ 2)
  exact tendstoInMeasure_ae_unique h1 h2

end Version

section Existence

/-- The law at a finite set `I` of times of the dyadic continuation of the coordinate process on
`dyadicTimes → ℝ`, under the law of Brownian motion at the dyadic times, is the law of Brownian
motion at `I`. -/
theorem hasLaw_restrict_dyadicContinuation {μ : Measure (dyadicTimes → ℝ)}
    (hμ : IsProjectiveLimit μ (brownianFamilyOn dyadicTimes)) (I : Finset ℝ≥0) :
    HasLaw (fun ω ↦ I.restrict fun t ↦ dyadicContinuation (coordProcessOn dyadicTimes · ω) t)
      (BrownianReal.projectiveFamily I) μ := by
  classical
  have hS : (dyadicTimes ∪ ↑I).Countable := countable_dyadicTimes.union I.countable_toSet
  obtain ⟨ν, hνprob, hν⟩ := exists_isProjectiveLimit_brownianFamilyOn hS
  have hY := isPreBrownianOn_coordProcessOn hν
  have hDS : dyadicTimes ⊆ dyadicTimes ∪ ↑I := Set.subset_union_left
  let ρ : (↥(dyadicTimes ∪ ↑I) → ℝ) → (↥dyadicTimes → ℝ) :=
    fun ω q ↦ coordProcessOn (dyadicTimes ∪ ↑I) q ω
  have hρ : Measurable ρ := Measurable.of_eval fun q ↦ measurable_coordProcessOn _ _
  have hlaw : ν.map ρ = μ :=
    (hY.isProjectiveLimit_map hDS (measurable_coordProcessOn _)).unique hμ
  let Φ : (↥dyadicTimes → ℝ) → (I → ℝ) :=
    fun ω ↦ I.restrict fun t ↦ dyadicContinuation (coordProcessOn dyadicTimes · ω) t
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun i ↦ measurable_dyadicContinuation (measurable_coordProcessOn _) i
  have hcomp : ∀ ω', Φ (ρ ω') =
      I.restrict fun t ↦ dyadicContinuation (coordProcessOn (dyadicTimes ∪ ↑I) · ω') t := by
    intro ω'
    have hc : dyadicContinuation (coordProcessOn dyadicTimes · (ρ ω')) =
        dyadicContinuation (coordProcessOn (dyadicTimes ∪ ↑I) · ω') := by
      refine dyadicContinuation_congr fun k n ↦ ?_
      rw [coordProcessOn_of_mem (natCast_div_pow_mem_dyadicTimes k n)]
    simp only [Φ, hc]
  have hae : (fun ω' ↦ Φ (ρ ω')) =ᵐ[ν]
      fun ω' ↦ I.restrict (coordProcessOn (dyadicTimes ∪ ↑I) · ω') := by
    have h : ∀ᵐ ω' ∂ν, ∀ i : I, dyadicContinuation (coordProcessOn (dyadicTimes ∪ ↑I) · ω') i =
        coordProcessOn (dyadicTimes ∪ ↑I) i ω' :=
      ae_all_iff.2 fun i ↦ hY.dyadicContinuation_ae_eq hDS (measurable_coordProcessOn _)
        (Set.mem_union_right _ i.2)
    filter_upwards [h] with ω' hω'
    rw [hcomp]
    funext i
    exact hω' i
  have hlawS : HasLaw (fun ω' ↦ Φ (ρ ω')) (BrownianReal.projectiveFamily I) ν :=
    (hY I Set.subset_union_right).congr hae
  refine ⟨hΦ.aemeasurable, ?_⟩
  rw [← hlaw, Measure.map_map hΦ hρ]
  exact hlawS.map_eq

/-- **A real Brownian motion exists** (Øksendal, Section 2.2, pp. 12–15, with `n = 1` and started
at `0`): some probability space carries a real Brownian motion `B` in Mathlib's sense
(`IsBrownianReal`), each `B t` measurable, and every path `t ↦ B t ω` continuous. -/
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianReal B P := by
  obtain ⟨μ, hμprob, hμ⟩ := exists_isProjectiveLimit_brownianFamilyOn countable_dyadicTimes
  have hBm : ∀ t, Measurable fun ω ↦ dyadicContinuation (coordProcessOn dyadicTimes · ω) t :=
    measurable_dyadicContinuation (measurable_coordProcessOn _)
  exact ⟨↥dyadicTimes → ℝ, inferInstance, μ,
    fun t ω ↦ dyadicContinuation (coordProcessOn dyadicTimes · ω) t, hμprob,
    fun t ↦ (hBm t).stronglyMeasurable, fun ω ↦ continuous_dyadicContinuation _,
    ⟨⟨hasLaw_restrict_dyadicContinuation hμ⟩,
      ae_of_all _ fun ω ↦ continuous_dyadicContinuation _⟩⟩

/-- **An `n`-dimensional Brownian motion started at any `x` exists** (Øksendal, Section 2.2,
pp. 12–15): some probability space carries an `n`-dimensional Brownian motion `B` started at `x`
(`IsBrownianMotion`, Definition 2.2.1 in the coordinate form (2.2.15)), each `B t` measurable, and
every path `t ↦ B t ω` continuous. -/
theorem exists_isBrownianMotion (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianMotion B x P :=
  exists_isBrownianMotion_of_exists_isBrownianReal exists_isBrownianReal n x

/-- **The hypotheses of the theorems on the Itô integral can be met** (Øksendal, Chapter 3): some
probability space carries a filtration `ℱ` and a real pre-Brownian motion `B` for `ℱ`
(`IsFilteredPreBrownianReal`), jointly measurable in `(t, ω)`, with every path continuous. -/
theorem exists_isFilteredPreBrownianReal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 mΩ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry B) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsFilteredPreBrownianReal B ℱ P :=
  exists_isFilteredPreBrownianReal_of_exists_isBrownianReal exists_isBrownianReal

end Existence

end AnalysisBase.Stochastic
