/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# The class `V(S, T)` is closed and contains the elementary processes

Øksendal, *Stochastic Differential Equations*, Definition 3.1.4, defines the class `V(S, T)` of
processes `f(t, ω)` that are jointly measurable, adapted, and square integrable on `[S, T] × Ω`.
In `AnalysisBase.Spec.Stochastic.ItoIntegral` it is the subspace `itoClass` of `L²(dt ⊗ P)` of the
classes with a jointly measurable adapted representative. This file shows that this subspace is
closed, and that it contains the elementary processes of (3.1.9), and so their closure.

The closedness holds for every measure `P`, with no finiteness assumption. Given classes
`F n ∈ V(S, T)` converging to `F` in `L²`, a subsequence converges almost everywhere, and the
pointwise limit, taken with `limUnder` at every point, of the chosen representatives is a
representative of `F`. It is jointly measurable, and adapted, because `limUnder` of a sequence of
measurable functions is measurable for any σ-algebra (`StronglyMeasurable.limUnder`). The limit is
taken everywhere, not only almost everywhere, since the filtration `ℱ` is not assumed complete.

## Main results

* `AnalysisBase.Stochastic.mem_itoClass`: membership in `V(S, T)`, unfolded.
* `AnalysisBase.Stochastic.isClosed_itoClass`: `V(S, T)` is closed in `L²(dt ⊗ P)` (Øksendal,
  Definition 3.1.4).
* `AnalysisBase.Stochastic.elementaryClosure_le_itoClass`: the elementary processes (Øksendal
  (3.1.9)) lie in `V(S, T)`, and so does their closure.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- Membership in **`V(S, T)`** (Øksendal, Definition 3.1.4), unfolded: a class in `L²(dt ⊗ P)` on
`[S, T] × Ω` lies in `V(S, T)` when it has a jointly measurable adapted representative. -/
theorem mem_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {S T : ℝ≥0} {F : Lp ℝ 2 ((timeVolume S T).prod P)} :
    F ∈ itoClass ℱ P S T ↔ ∃ f : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      F =ᵐ[(timeVolume S T).prod P] Function.uncurry f :=
  Iff.rfl

/-- The pointwise `limUnder` of a sequence of real functions that are measurable for a σ-algebra
`m` is `m`-measurable. The σ-algebra is an implicit argument, so this applies to `ℱ t`. -/
private theorem measurable_limUnder_atTop {X : Type*} {m : MeasurableSpace X} {f : ℕ → X → ℝ}
    (hf : ∀ k, Measurable[m] (f k)) : Measurable[m] fun x ↦ limUnder atTop (f · x) :=
  (StronglyMeasurable.limUnder fun k ↦ (hf k).stronglyMeasurable).measurable

/-- **`V(S, T)` is closed** in `L²(dt ⊗ P)` (Øksendal, Definition 3.1.4): an `L²` limit of jointly
measurable adapted processes has a jointly measurable adapted representative. -/
theorem isClosed_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (S T : ℝ≥0) :
    IsClosed (itoClass ℱ P S T : Set (Lp ℝ 2 ((timeVolume S T).prod P))) := by
  refine IsSeqClosed.isClosed fun {F} {G} hF hlim ↦ ?_
  choose f hfm hfa hFf using fun n ↦ mem_itoClass.1 (hF n)
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine mem_itoClass.2 ⟨fun t ω ↦ limUnder atTop (fun k ↦ f (ns k) t ω), ?_, ?_, ?_⟩
  · exact measurable_limUnder_atTop (f := fun k ↦ Function.uncurry (f (ns k)))
      fun k ↦ hfm (ns k)
  · intro t
    exact measurable_limUnder_atTop (f := fun k ↦ f (ns k) t) fun k ↦ hfa (ns k) t
  · filter_upwards [hae, ae_all_iff.2 fun k ↦ hFf (ns k)] with x hx hxk
    exact ((hx.congr hxk).limUnder_eq).symm

/-- The process `e(ω) 1_{[a, b)}(t)` of a generator is jointly measurable. -/
private theorem ElementaryGen.measurable_uncurry_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (g : ElementaryGen ℱ S T) :
    Measurable (Function.uncurry g.process) := by
  change Measurable fun p : ℝ≥0 × Ω ↦ (Set.Ico g.a g.b).indicator 1 p.1 * g.e p.2
  exact ((measurable_one.indicator measurableSet_Ico).comp measurable_fst).mul
    ((g.measurable_e.mono (ℱ.le g.a) le_rfl).comp measurable_snd)

/-- The process `e(ω) 1_{[a, b)}(t)` of a generator is adapted: it vanishes for `t < a`, and for
`a ≤ t` the coefficient `e` is `ℱ a`-measurable, hence `ℱ t`-measurable. -/
private theorem ElementaryGen.adapted_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (g : ElementaryGen ℱ S T) :
    Adapted ℱ g.process := by
  intro t
  change Measurable[ℱ t] fun ω ↦ (Set.Ico g.a g.b).indicator 1 t * g.e ω
  by_cases ht : t ∈ Set.Ico g.a g.b
  · exact (g.measurable_e.mono (ℱ.mono ht.1) le_rfl).const_mul _
  · simp only [Set.indicator_of_notMem ht, zero_mul]
    exact measurable_const

/-- The class in `L²(dt ⊗ P)` of a generator lies in `V(S, T)`. -/
private theorem ElementaryGen.toLp_mem_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (g : ElementaryGen ℱ S T) (P : Measure Ω) :
    g.toLp P ∈ itoClass ℱ P S T := by
  unfold ElementaryGen.toLp
  split_ifs with h
  · exact mem_itoClass.2 ⟨g.process, g.measurable_uncurry_process, g.adapted_process,
      h.coeFn_toLp⟩
  · exact zero_mem _

/-- **The elementary processes lie in `V(S, T)`** (Øksendal (3.1.9): "a function `φ ∈ V` is
called elementary"), and so does their closure. -/
theorem elementaryClosure_le_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S T : ℝ≥0) :
    elementaryClosure ℱ P S T ≤ itoClass ℱ P S T := by
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_itoClass ℱ P S T)
  rw [elementaryEmbedding, Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact g.toLp_mem_itoClass P

end AnalysisBase.Stochastic
