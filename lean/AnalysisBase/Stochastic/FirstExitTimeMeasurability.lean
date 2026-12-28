/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.AnalyticSet
import AnalysisBase.Stochastic.FirstExitTimeBasic

/-! # First exit times from Borel sets are random variables

Øksendal, *Stochastic Differential Equations*, Example 7.2.2 and Section 7.2: for a Borel set `H`,
the first exit time `τ_H^a = inf {t > a ; X_t ∉ H}` of a process with almost every path continuous,
and the place of exit, are random variables up to a null set, and `τ_H` is a stopping time when the
filtration is right-continuous and contains the null sets.

**Proof.** The space `ℝ≥0 → E` of all paths has the product σ-algebra over uncountably many times,
so a first exit time is in general not measurable on it. But a continuous path `w` is determined by
the sequence `q` of its values at the dyadic times `k / 2 ^ n`: `w t = R (q, t)`, where `R (q, t)`
is the limit of `q (n, ⌊t 2 ^ n⌋)` as `n → ∞`, or some constant element of `E` if there is no limit.
This `R` is measurable because `E` is Polish. The path `R (q, ·)` leaves `H` before `c` exactly when
`R (q, s) ∉ H` for some `s` with `a < s < c`. So the set of these `q` is the projection of a Borel
set of pairs `(q, s)`. It is analytic, and measurable up to a null set by Lusin's theorem, for every
finite measure. Hence the first exit time of `R (q, ·)` agrees with a measurable function at almost
every `q`, and `R` at that time gives the place of exit. For a process, this is applied to the law
of its path, and for the event `{τ_H^a < t}` to the law of its path stopped at `t`, which is
measurable for `ℱ_t` and leaves `H` before `t` exactly when the path itself does. If `ℱ` contains
the null sets, the event `{τ_H < t}` is therefore in `ℱ_t` for every `t`, and this is enough for a
stopping time because `ℱ` is right-continuous.

## Main results

* `AnalysisBase.Stochastic.exists_measurable_firstExitTime_eq`,
  `AnalysisBase.Stochastic.exists_measurable_comp_firstExitTime_eq`: for a finite measure on the
  space of all paths, the first exit time and the place of exit agree with measurable functions at
  almost all continuous paths.
* `AnalysisBase.Stochastic.aemeasurable_firstExitTime`,
  `AnalysisBase.Stochastic.aemeasurable_comp_firstExitTime`: the first exit time and the place of
  exit of a process are random variables, up to a null set.
* `AnalysisBase.Stochastic.exists_measurableSet_ae_eq_firstExitTime_lt`: for an adapted process,
  `{τ_H^a < t}` is in `ℱ_t`, up to a null set.
* `AnalysisBase.Stochastic.isStoppingTime_firstExitTime`: Example 7.2.2 for a Borel set. -/

open MeasureTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- The dyadic times `⌊t 2 ^ n⌋ / 2 ^ n` converge to `t`. -/
private lemma tendsto_floor_mul_two_pow_div (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 t) := by
  refine NNReal.tendsto_coe.1 (((tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).congr fun n ↦ ?_)
  have h : ⌊((t * 2 ^ n : ℝ≥0) : ℝ)⌋₊ = ⌊t * 2 ^ n⌋₊ := Nonneg.nat_floor_coe _
  push_cast at h ⊢
  rw [Function.comp_apply, h]

/-- A continuous path is recovered from its values at the dyadic times `k / 2 ^ n`, by one
measurable function of these values and of the time. -/
theorem exists_measurable_forall_continuous_eq (E : Type*) [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ R : (ℕ × ℕ → E) × ℝ≥0 → E, Measurable R ∧
      ∀ w : ℝ≥0 → E, Continuous w → ∀ t, R (fun p ↦ w (p.2 / 2 ^ p.1), t) = w t := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨fun x ↦ x.1 (0, 0), (measurable_pi_apply _).comp measurable_fst,
      fun w _ _ ↦ isEmptyElim (w 0)⟩
  refine ⟨fun x ↦ limUnder atTop fun n : ℕ ↦ x.1 (n, ⌊x.2 * 2 ^ n⌋₊), ?_, fun w hw t ↦ ?_⟩
  · refine (StronglyMeasurable.limUnder fun n ↦ Measurable.stronglyMeasurable ?_).measurable
    exact (measurable_from_prod_countable_left (f := fun y : (ℕ × ℕ → E) × ℕ ↦ y.1 (n, y.2))
      fun k ↦ measurable_pi_apply (n, k)).comp
        (measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _)))
  · exact ((hw.tendsto t).comp (tendsto_floor_mul_two_pow_div t)).limUnder_eq

/-- For a measurable `R`, the sequences `q` for which the path `R (q, ·)` leaves `H` before `c` form
the projection of a Borel set. So this set is analytic, and measurable up to a null set. -/
private lemma nullMeasurableSet_firstExitTime_lt {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0)
    {R : (ℕ × ℕ → E) × ℝ≥0 → E} (hR : Measurable R) (ν : Measure (ℕ × ℕ → E)) [IsFiniteMeasure ν]
    (c : WithTop ℝ≥0) :
    NullMeasurableSet {q | firstExitTime H a (fun s ↦ R (q, s)) < c} ν := by
  have hS : MeasurableSet
      {y : (ℕ × ℕ → E) × ℝ≥0 | a < y.2 ∧ (y.2 : WithTop ℝ≥0) < c ∧ R y ∉ H} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd.withTop_coe measurable_const).inter (hR hH.compl))
  have himage : {q | firstExitTime H a (fun s ↦ R (q, s)) < c} =
      Prod.fst '' {y : (ℕ × ℕ → E) × ℝ≥0 | a < y.2 ∧ (y.2 : WithTop ℝ≥0) < c ∧ R y ∉ H} := by
    ext q
    rw [Set.mem_ofPred_eq, firstExitTime_lt_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨(q, s), hs, rfl⟩
    · rintro ⟨⟨q, s⟩, hs, rfl⟩
      exact ⟨s, hs⟩
  rw [himage]
  exact Upstream.nullMeasurableSet_of_analyticSet (hS.analyticSet_image measurable_fst) ν

/-- The values of a path at the dyadic times `k / 2 ^ n` are a measurable function of the path. -/
private lemma measurable_dyadicValues (E : Type*) [MeasurableSpace E] :
    Measurable fun (w : ℝ≥0 → E) (p : ℕ × ℕ) ↦ w (p.2 / 2 ^ p.1) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- **The first exit time from a Borel set is universally measurable on continuous paths**: for
every finite measure `μ` on the space of all paths, with the product σ-algebra, it agrees with a
measurable function at `μ`-almost every path that is continuous. -/
theorem exists_measurable_firstExitTime_eq {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0)
    (μ : Measure (ℝ≥0 → E)) [IsFiniteMeasure μ] :
    ∃ T : (ℝ≥0 → E) → WithTop ℝ≥0, Measurable T ∧
      ∀ᵐ w ∂μ, Continuous w → firstExitTime H a w = T w := by
  obtain ⟨R, hR, hRw⟩ := exists_measurable_forall_continuous_eq E
  have hD := measurable_dyadicValues E
  have hF : NullMeasurable (fun q : ℕ × ℕ → E ↦ firstExitTime H a fun s ↦ R (q, s))
      (μ.map fun (w : ℝ≥0 → E) (p : ℕ × ℕ) ↦ w (p.2 / 2 ^ p.1)) :=
    measurable_of_Iio fun c ↦ nullMeasurableSet_firstExitTime_lt hH a hR _ c
  have hF' := hF.aemeasurable
  refine ⟨fun w ↦ hF'.mk _ fun p ↦ w (p.2 / 2 ^ p.1), hF'.measurable_mk.comp hD, ?_⟩
  filter_upwards [ae_of_ae_map hD.aemeasurable hF'.ae_eq_mk] with w hw hc
  rw [← hw]
  exact congrArg _ (funext fun s ↦ (hRw w hc s).symm)

/-- **The place of exit from a Borel set is universally measurable on continuous paths**: for every
finite measure `μ` on the space of all paths, with the product σ-algebra, it agrees with a
measurable function at `μ`-almost every path that is continuous. -/
theorem exists_measurable_comp_firstExitTime_eq {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0)
    (μ : Measure (ℝ≥0 → E)) [IsFiniteMeasure μ] :
    ∃ Z : (ℝ≥0 → E) → E, Measurable Z ∧
      ∀ᵐ w ∂μ, Continuous w → w (firstExitTime H a w).untopA = Z w := by
  obtain ⟨R, hR, hRw⟩ := exists_measurable_forall_continuous_eq E
  obtain ⟨T, hT, hTw⟩ := exists_measurable_firstExitTime_eq hH a μ
  refine ⟨fun w ↦ R (fun p ↦ w (p.2 / 2 ^ p.1), (T w).untopA),
    hR.comp ((measurable_dyadicValues E).prodMk hT.untopA), ?_⟩
  filter_upwards [hTw] with w hw hc
  rw [hw hc]
  exact (hRw w hc _).symm

/-- **First exit times are random variables**: for a Borel set `H` and a process with almost every
path continuous, `τ_H^a = inf {t > a ; X_t ∉ H}` is measurable up to a null set. -/
theorem aemeasurable_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0) :
    AEMeasurable (fun ω ↦ firstExitTime H a fun t ↦ X t ω) P := by
  have hΦ : Measurable fun ω t ↦ X t ω := measurable_pi_iff.mpr hX
  obtain ⟨T, hT, hTw⟩ := exists_measurable_firstExitTime_eq hH a (P.map fun ω t ↦ X t ω)
  refine ⟨fun ω ↦ T fun t ↦ X t ω, hT.comp hΦ, ?_⟩
  filter_upwards [ae_of_ae_map hΦ.aemeasurable hTw, hXc] with ω hω hc
  exact hω hc

/-- **The place of exit is a random variable**: for a Borel set `H` and a process with almost every
path continuous, `X` at the time `τ_H^a = inf {t > a ; X_t ∉ H}` is measurable up to a null set. -/
theorem aemeasurable_comp_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) (a : ℝ≥0) :
    AEMeasurable (fun ω ↦ X (firstExitTime H a fun t ↦ X t ω).untopA ω) P := by
  have hΦ : Measurable fun ω t ↦ X t ω := measurable_pi_iff.mpr hX
  obtain ⟨Z, hZ, hZw⟩ := exists_measurable_comp_firstExitTime_eq hH a (P.map fun ω t ↦ X t ω)
  refine ⟨fun ω ↦ Z fun t ↦ X t ω, hZ.comp hΦ, ?_⟩
  filter_upwards [ae_of_ae_map hΦ.aemeasurable hZw, hXc] with ω hω hc
  exact hω hc

/-- The path stopped at the time `t` is measurable for every σ-algebra for which the process is
measurable at all times up to `t`. -/
private lemma measurable_stoppedPath {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} {t : ℝ≥0} (hX : ∀ s ≤ t, Measurable (X s)) :
    Measurable fun ω s ↦ X (min s t) ω :=
  measurable_pi_iff.mpr fun s ↦ hX _ (min_le_right s t)

/-- Whether a path leaves `H` before `t` depends only on the path stopped at the time `t`. -/
private lemma firstExitTime_min_lt_iff {E : Type*} {H : Set E} {a t : ℝ≥0} {w : ℝ≥0 → E} :
    firstExitTime H a (fun s ↦ w (min s t)) < t ↔ firstExitTime H a w < t := by
  rw [firstExitTime_lt_coe_iff, firstExitTime_lt_coe_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun hst ↦ ?_
  rw [min_eq_left hst.le]

/-- **Whether a process has left a Borel set before `t` is known at time `t`**: for an adapted
process with almost every path continuous and a Borel set `H`, the event `{τ_H^a < t}` agrees with
an event of `ℱ_t` up to a null set. -/
theorem exists_measurableSet_ae_eq_firstExitTime_lt {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E}
    (hX : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E}
    (hH : MeasurableSet H) (a t : ℝ≥0) :
    ∃ C, MeasurableSet[ℱ t] C ∧
      C =ᵐ[P] ({ω | firstExitTime H a (fun s ↦ X s ω) < t} : Set Ω) := by
  have hΦ : Measurable[ℱ t] fun ω s ↦ X (min s t) ω :=
    measurable_stoppedPath fun s hs ↦ (hX s).mono (ℱ.mono hs) le_rfl
  have hΦ' : Measurable fun ω s ↦ X (min s t) ω := hΦ.mono (ℱ.le t) le_rfl
  obtain ⟨T, hT, hTw⟩ :=
    exists_measurable_firstExitTime_eq hH a (P.map fun ω s ↦ X (min s t) ω)
  refine ⟨(fun ω s ↦ X (min s t) ω) ⁻¹' {w | T w < t},
    hΦ (measurableSet_lt hT measurable_const), eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [ae_of_ae_map hΦ'.aemeasurable hTw, hXc] with ω hω hc
  rw [Set.mem_preimage, Set.mem_ofPred_eq,
    ← hω (hc.comp (continuous_id.min continuous_const))]
  exact firstExitTime_min_lt_iff (w := fun s ↦ X s ω)

/-- **The first exit time from a Borel set is a stopping time** (Øksendal, Example 7.2.2): let `ℱ`
be right-continuous and contain the sets of measure `0`, and let `X` be adapted to `ℱ` with almost
every path continuous. For every Borel set `H`, `τ_H = inf {t > 0 ; X_t ∉ H}` is a stopping time
for `ℱ`. -/
theorem isStoppingTime_firstExitTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P]
    (hℱ : ∀ N, P N = 0 → MeasurableSet[ℱ 0] N) {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {H : Set E} (hH : MeasurableSet H) :
    IsStoppingTime ℱ fun ω ↦ firstExitTime H 0 fun t ↦ X t ω := by
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ ?_
  obtain ⟨C, hC, hCS⟩ := exists_measurableSet_ae_eq_firstExitTime_lt hX hXc hH 0 t
  obtain ⟨h₁, h₂⟩ := ae_eq_set.1 hCS
  have hnull : ∀ N, P N = 0 → MeasurableSet[ℱ t] N := fun N hN ↦ ℱ.mono zero_le _ (hℱ N hN)
  generalize {ω | firstExitTime H 0 (fun s ↦ X s ω) < t} = S at h₁ h₂ ⊢
  have hS : S = C \ (C \ S) ∪ S \ C := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hS]
  exact (hC.diff (hnull _ h₁)).union (hnull _ h₂)

end AnalysisBase.Stochastic
