/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.TransitionDensity
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.BrownianMotionTransition
import AnalysisBase.Stochastic.BrownianExistence
import AnalysisBase.Stochastic.ProcessLaw

/-! # The coordinates of Brownian motion

Øksendal, *Stochastic Differential Equations*, (2.2.15), which is his Exercise 2.11: if `B` is an
`n`-dimensional Brownian motion in the sense of Definition 2.2.1, a process with the
finite-dimensional laws (2.2.2), then its coordinates are independent real Brownian motions. The
library defines Brownian motion by that coordinate form (`IsPreBrownianMotion`), and
`IsPreBrownianMotion.measure_forall_mem_eq_lintegral` proves the laws (2.2.2) from it. This file
proves the converse, so that the library's definition and the book's agree.

No Gaussian computation is needed: the coordinate form is carried over along laws. Some probability
space carries a Brownian motion `B'` started at `x` (`exists_isBrownianMotion`), and `B'` has the
laws (2.2.2). For times `0 = t₀ < t₁ < ⋯ < t_k`, the vectors `(B_{t₁}, …, B_{t_k})` and
`(B'_{t₁}, …, B'_{t_k})` then give the same measure to every box `F₁ × ⋯ × F_k`, and boxes form a
π-system that generates the product σ-algebra, so the two vectors have the same law. Since
`B 0 = x = B' 0` almost surely, the values of `B` and of `B'` at a finite set `I` of times are the
same measurable function of their values at the positive times of `I`, in increasing order, so `B`
and `B'` have the same finite-dimensional laws, and so the same law as random paths
(`map_eq_map_of_forall_finset`). Being a pre-Brownian motion in the coordinate form is a property
of that law alone (`IsPreBrownianMotion.of_map_eq`), which `B'` has.

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.of_map_eq`: a process with measurable values that
  has, as a random path, the law of a pre-Brownian motion started at `x` is one.
* `AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral`: a process
  started at `x` with the laws (2.2.2) is a pre-Brownian motion started at `x` (Øksendal (2.2.15)).
* `AnalysisBase.Stochastic.isBrownianMotion_of_measure_forall_mem_eq_lintegral`: the same with
  continuous paths, for Brownian motion.
* `AnalysisBase.Stochastic.isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral`: the library's
  definition of Brownian motion and the book's agree. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Law

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Two random elements with the same law: every measurable function of them has the same law. -/
private lemma map_comp_eq_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → α} {X' : Ω' → α} (hX : Measurable X)
    (hX' : Measurable X') (h : P.map X = P'.map X') {f : α → β} (hf : Measurable f) :
    P.map (fun ω ↦ f (X ω)) = P'.map (fun ω ↦ f (X' ω)) := by
  change P.map (f ∘ X) = P'.map (f ∘ X')
  rw [← Measure.map_map hf hX, h, Measure.map_map hf hX']

/-- Two random vectors of `E`, on two spaces and the first with a finite measure, that give the
same measure to every box `F₀ × ⋯ × F_{k-1}` of measurable sets have the same law. -/
private lemma map_eq_map_of_forall_univ_pi {E : Type*} [MeasurableSpace E] {k : ℕ}
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] {V : Ω → Fin k → E}
    {V' : Ω' → Fin k → E} (hV : Measurable V) (hV' : Measurable V')
    (h : ∀ F : Fin k → Set E, (∀ j, MeasurableSet (F j)) →
      P {ω | ∀ j, V ω j ∈ F j} = P' {ω | ∀ j, V' ω j ∈ F j}) :
    P.map V = P'.map V' := by
  have hbox : ∀ F : Fin k → Set E, (∀ j, MeasurableSet (F j)) →
      P.map V (Set.univ.pi F) = P'.map V' (Set.univ.pi F) := by
    intro F hF
    rw [Measure.map_apply hV (MeasurableSet.univ_pi hF),
      Measure.map_apply hV' (MeasurableSet.univ_pi hF)]
    convert h F hF using 2 <;> ext ω <;> simp
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩
    exact hbox F fun j ↦ hF j (Set.mem_univ j)
  · simpa using hbox (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ

end Law

section FiniteSets

/-- The positive times of a finite set `I` of times. -/
private noncomputable def posTimes (I : Finset ℝ≥0) : Finset ℝ≥0 :=
  I.filter (0 < ·)

/-- The positive times of `I` in increasing order. -/
private noncomputable def posTimesIso (I : Finset ℝ≥0) : Fin (posTimes I).card ≃o posTimes I :=
  (posTimes I).orderIsoOfFin rfl

/-- The times `0 = t₀ < t₁ < ⋯ < t_k` at which (2.2.2) gives the law of the values at `I`: the time
`0`, then the positive times of `I` in increasing order. -/
private noncomputable def finsetTimes (I : Finset ℝ≥0) : Fin ((posTimes I).card + 1) → ℝ≥0 :=
  Fin.cons 0 fun j ↦ (posTimesIso I j : ℝ≥0)

/-- The values at the times of `I` read off the values `v` at the positive times of `I`, with the
value `x` at the time `0`. -/
private noncomputable def finsetValues {E : Type*} (I : Finset ℝ≥0) (x : E)
    (v : Fin (posTimes I).card → E) (i : I) : E :=
  if hi : 0 < (i : ℝ≥0) then v ((posTimesIso I).symm ⟨i, Finset.mem_filter.2 ⟨i.2, hi⟩⟩) else x

/-- The first of the times `finsetTimes I` is `0`. -/
private lemma finsetTimes_zero (I : Finset ℝ≥0) : finsetTimes I 0 = 0 :=
  rfl

/-- The times `finsetTimes I` are strictly increasing. -/
private lemma strictMono_finsetTimes (I : Finset ℝ≥0) : StrictMono (finsetTimes I) :=
  Fin.strictMono_cons.2 ⟨fun j ↦ (Finset.mem_filter.1 (posTimesIso I j).2).2,
    fun _ _ hab ↦ (posTimesIso I).strictMono hab⟩

/-- Reading off the values at the times of `I` is measurable. -/
private lemma measurable_finsetValues {E : Type*} [MeasurableSpace E] (I : Finset ℝ≥0) (x : E) :
    Measurable (finsetValues I x) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : 0 < (i : ℝ≥0)
  · simp only [finsetValues, hi, dite_true]
    exact measurable_pi_apply _
  · simp only [finsetValues, hi, dite_false]
    exact measurable_const

/-- A path `b` is recovered at the times of `I` from its value at `0` and its values at the positive
times of `I`. -/
private lemma finsetValues_finsetTimes {E : Type*} (I : Finset ℝ≥0) (b : ℝ≥0 → E) :
    finsetValues I (b 0) (fun j ↦ b (finsetTimes I j.succ)) = fun i : I ↦ b i := by
  funext i
  by_cases hi : 0 < (i : ℝ≥0)
  · simp only [finsetValues, hi, dite_true, finsetTimes, Fin.cons_succ,
      OrderIso.apply_symm_apply]
  · have hi0 : (i : ℝ≥0) = 0 := by simpa [pos_iff_ne_zero] using hi
    simp only [finsetValues, hi, dite_false]
    rw [hi0]

/-- The law of the values at the times of `I` of a process at `x` at time `0` almost surely is the
image of the law of its values at the positive times of `I`. -/
private lemma map_restrict_eq_map_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {B : ℝ≥0 → Ω → E} {x : E} {P : Measure Ω} (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = x) (I : Finset ℝ≥0) :
    P.map (fun ω (i : I) ↦ B i ω) =
      (P.map fun ω j ↦ B (finsetTimes I j.succ) ω).map (finsetValues I x) := by
  have hV : Measurable fun ω (j : Fin (posTimes I).card) ↦ B (finsetTimes I j.succ) ω :=
    Measurable.of_eval fun j ↦ hBm _
  rw [Measure.map_map (measurable_finsetValues I x) hV]
  refine Measure.map_congr ?_
  filter_upwards [hB0] with ω hω
  rw [Function.comp_apply, ← hω]
  exact (finsetValues_finsetTimes I fun t ↦ B t ω).symm

/-- Two processes with measurable values, at the same point `x` at time `0` almost surely, that give
the same measure to the events `{X_{t₁} ∈ F₁, …, X_{t_k} ∈ F_k}` for all times
`0 = t₀ < t₁ < ⋯ < t_k`, have the same finite-dimensional laws. -/
private lemma map_restrict_eq_of_measure_eq {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {B : ℝ≥0 → Ω → E} {B' : ℝ≥0 → Ω' → E} {x : E}
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] (hBm : ∀ t, Measurable (B t))
    (hB'm : ∀ t, Measurable (B' t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x) (hB'0 : ∀ᵐ ω ∂P', B' 0 ω = x)
    (h : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set E, (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} = P' {ω | ∀ j, B' (t j.succ) ω ∈ F j})
    (I : Finset ℝ≥0) :
    P.map (fun ω (i : I) ↦ B i ω) = P'.map (fun ω (i : I) ↦ B' i ω) := by
  have hV : Measurable fun ω (j : Fin (posTimes I).card) ↦ B (finsetTimes I j.succ) ω :=
    Measurable.of_eval fun j ↦ hBm _
  have hV' : Measurable fun ω (j : Fin (posTimes I).card) ↦ B' (finsetTimes I j.succ) ω :=
    Measurable.of_eval fun j ↦ hB'm _
  rw [map_restrict_eq_map_map hBm hB0, map_restrict_eq_map_map hB'm hB'0,
    map_eq_map_of_forall_univ_pi hV hV'
      (h _ _ (strictMono_finsetTimes I) (finsetTimes_zero I))]

end FiniteSets

/-- **Being a pre-Brownian motion is a property of the law of the path**: if a process `B'` with
measurable values has, as a random path, the law of a pre-Brownian motion `B` started at `x`,
possibly on another probability space, then `B'` is a pre-Brownian motion started at `x`. -/
theorem IsPreBrownianMotion.of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω} {P' : Measure Ω'}
    (hB : IsPreBrownianMotion B x P) (hBm : ∀ t, Measurable (B t))
    (hB'm : ∀ t, Measurable (B' t)) (h : P.map (fun ω t ↦ B t ω) = P'.map (fun ω t ↦ B' t ω)) :
    IsPreBrownianMotion B' x P' := by
  have hΓ : Measurable fun ω t ↦ B t ω := Measurable.of_eval hBm
  have hΓ' : Measurable fun ω t ↦ B' t ω := Measurable.of_eval hB'm
  have := hB.isProbabilityMeasure
  have : IsProbabilityMeasure P' := by
    rw [← Measure.isProbabilityMeasure_map_iff hΓ'.aemeasurable, ← h]
    exact (Measure.isProbabilityMeasure_map_iff hΓ.aemeasurable).2 inferInstance
  have hproj : ∀ i, Measurable fun v : EuclideanSpace ℝ (Fin n) ↦ v i := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable
  have hc : ∀ i, Measurable fun (γ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) ↦ γ t i :=
    fun i ↦ Measurable.of_eval fun t ↦ (hproj i).comp (measurable_pi_apply t)
  refine ⟨fun i ↦ ⟨fun I ↦ ?_⟩, ?_⟩
  · have hf : Measurable fun (γ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (s : I) ↦ γ s i - x i :=
      Measurable.of_eval fun s : I ↦ ((measurable_pi_apply (s : ℝ≥0)).comp (hc i)).sub_const _
    refine ⟨(hf.comp hΓ').aemeasurable, ?_⟩
    rw [← ((hB.isPreBrownianReal_coord i).hasLaw I).map_eq]
    exact (map_comp_eq_of_map_eq hΓ hΓ' h hf).symm
  · have hj : Measurable fun (γ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ≥0) ↦ γ t i :=
      Measurable.of_eval hc
    have hcB : ∀ i, Measurable fun ω (t : ℝ≥0) ↦ B t ω i := fun i ↦ (hc i).comp hΓ
    have hcB' : ∀ i, Measurable fun ω (t : ℝ≥0) ↦ B' t ω i := fun i ↦ (hc i).comp hΓ'
    have hind := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hcB i).aemeasurable).1
      hB.iIndepFun_coord
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hcB' i).aemeasurable).2 ?_
    calc P'.map (fun ω i t ↦ B' t ω i) = P.map (fun ω i t ↦ B t ω i) :=
          (map_comp_eq_of_map_eq hΓ hΓ' h hj).symm
      _ = Measure.pi fun i ↦ P.map (fun ω t ↦ B t ω i) := hind
      _ = Measure.pi fun i ↦ P'.map (fun ω t ↦ B' t ω i) := by
          congr 1
          funext i
          exact map_comp_eq_of_map_eq hΓ hΓ' h (hc i)

/-- **The coordinates of Brownian motion** (Øksendal (2.2.15), Exercise 2.11): a process `B` in
`ℝⁿ` with measurable values, at `x` at time `0` almost surely, and with the finite-dimensional laws
(2.2.2) at all times `0 = t₀ < t₁ < ⋯ < t_k`, is a pre-Brownian motion started at `x` in the
coordinate form: the coordinates of `B - x` are independent real pre-Brownian motions. -/
theorem isPreBrownianMotion_of_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x)
    (hB : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
          ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
            (t j.succ - t j.castSucc : ℝ)
            ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j))) :
    IsPreBrownianMotion B x P := by
  obtain ⟨Ω', _, P', B', _, hB'm, -, hB'⟩ := exists_isBrownianMotion n x
  have hB'm' : ∀ t, Measurable (B' t) := fun t ↦ (hB'm t).measurable
  have hfin : ∀ I : Finset ℝ≥0,
      P'.map (fun ω (i : I) ↦ B' i ω) = P.map (fun ω (i : I) ↦ B i ω) :=
    map_restrict_eq_of_measure_eq hB'm' hBm hB'.toIsPreBrownianMotion.ae_eq_start hB0
      fun k t ht ht0 F hF ↦
        (hB'.toIsPreBrownianMotion.measure_forall_mem_eq_lintegral ht ht0 hF).trans
          (hB k t ht ht0 F hF).symm
  exact hB'.toIsPreBrownianMotion.of_map_eq hB'm' hBm
    (map_eq_map_of_forall_finset (Measurable.of_eval hB'm') (Measurable.of_eval hBm) hfin)

/-- **The coordinates of Brownian motion, with continuous paths** (Øksendal (2.2.15), for the
continuous version the book takes from page 15 on): a process `B` as in
`isPreBrownianMotion_of_measure_forall_mem_eq_lintegral` whose paths are continuous almost surely
is a Brownian motion started at `x`: its coordinates, less those of `x`, are independent real
Brownian motions. -/
theorem isBrownianMotion_of_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = x)
    (hB : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
        P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
          ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
            (t j.succ - t j.castSucc : ℝ)
            ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    IsBrownianMotion B x P :=
  ⟨isPreBrownianMotion_of_measure_forall_mem_eq_lintegral hBm hB0 hB, hBc⟩

/-- **The library's Brownian motion is the book's** (Øksendal, Definition 2.2.1, (2.2.2) and
(2.2.15)): a process `B` in `ℝⁿ` with measurable values is a pre-Brownian motion started at `x` in
the coordinate form if and only if `B 0 = x` almost surely and `B` has the finite-dimensional laws
(2.2.2) at all times `0 = t₀ < t₁ < ⋯ < t_k`. -/
theorem isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hBm : ∀ t, Measurable (B t)) :
    IsPreBrownianMotion B x P ↔ (∀ᵐ ω ∂P, B 0 ω = x) ∧
      ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), StrictMono t → t 0 = 0 →
        ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ j, MeasurableSet (F j)) →
          P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
            ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
              (t j.succ - t j.castSucc : ℝ)
              ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)) :=
  ⟨fun h ↦ ⟨h.ae_eq_start, fun _ _ ht ht0 _ hF ↦ h.measure_forall_mem_eq_lintegral ht ht0 hF⟩,
    fun h ↦ isPreBrownianMotion_of_measure_forall_mem_eq_lintegral hBm h.1 h.2⟩

end AnalysisBase.Stochastic
