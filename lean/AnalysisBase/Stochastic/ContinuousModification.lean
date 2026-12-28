/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Continuous modifications are indistinguishable

Two processes with almost surely continuous paths that are modifications of each other
(`X t = Y t` almost surely for each `t`) agree almost surely for all `t` simultaneously, that is,
they are indistinguishable. The index space is second countable, so a countable dense set of
times suffices.

## Main results

* `AnalysisBase.Stochastic.ae_forall_mem_eq_of_continuousOn`: the same on a set `s` of times.
* `AnalysisBase.Stochastic.indistinguishable_of_continuous`: continuous modifications are
  indistinguishable.

The uniqueness in Øksendal's Theorem 5.2.1 (5.2.8) uses this to pass from "`X t = Y t` a.s. for
each `t`" to "a.s. for all `t`".
-/

open MeasureTheory ProbabilityTheory

namespace AnalysisBase.Stochastic

/-- **Continuous modifications agree on a set.** If two processes are almost surely continuous
on `s` and are modifications of each other at every time of `s`, then almost surely they agree
at all times of `s`. -/
theorem ae_forall_mem_eq_of_continuousOn {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace ι] [SecondCountableTopology ι] [TopologicalSpace E] [T2Space E]
    {P : Measure Ω} {X Y : ι → Ω → E} {s : Set ι}
    (hX : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) s)
    (hY : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) s)
    (hXY : ∀ t ∈ s, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t ∈ s, X t ω = Y t ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense s
  have hD : ∀ᵐ ω ∂P, ∀ d ∈ D, X d ω = Y d ω :=
    (ae_ball_iff (Set.countable_coe_iff.mp hDc)).2 fun d _ ↦ hXY d d.2
  filter_upwards [hX, hY, hD] with ω hXω hYω hDω t ht
  have hc : Continuous (s.domRestrict fun t ↦ X t ω) := hXω.domRestrict
  have hc' : Continuous (s.domRestrict fun t ↦ Y t ω) := hYω.domRestrict
  have := congrFun (hc.ext_on hDd hc' (fun d hd ↦ hDω d hd)) ⟨t, ht⟩
  exact this

/-- **Continuous modifications are indistinguishable.** If two processes have almost surely
continuous paths and `X t = Y t` almost surely for every `t`, then almost surely `X t = Y t` for
all `t` simultaneously. -/
theorem indistinguishable_of_continuous {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace ι] [SecondCountableTopology ι] [TopologicalSpace E] [T2Space E]
    {P : Measure Ω} {X Y : ι → Ω → E}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hXY : ∀ t, X t =ᵐ[P] Y t) : Indistinguishable P X Y := by
  have h := ae_forall_mem_eq_of_continuousOn (s := Set.univ)
    (hX.mono fun _ h ↦ h.continuousOn) (hY.mono fun _ h ↦ h.continuousOn) fun t _ ↦ hXY t
  filter_upwards [h] with ω hω t using hω t (Set.mem_univ t)

end AnalysisBase.Stochastic
