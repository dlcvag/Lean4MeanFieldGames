/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.StrongMarkovProperty
import AnalysisBase.Stochastic.UnitIntegrandExpMartingale

/-! # Hitting distributions and the mean value property for Itô diffusions

Øksendal, *Stochastic Differential Equations*, Section 7.2, (7.2.8) and (7.2.9): let `X` be an Itô
diffusion started at `x ∈ G`, let `G` and `H` be Borel sets with `closure G ⊆ H`, and let `τ_H` be
finite almost surely. Then `E^x[f(X_{τ_H})] = ∫_{∂G} E^y[f(X_{τ_H})] dμ^x_G(y)`, where the harmonic
measure `μ^x_G` is the law of `X_{τ_G}`.

**Proof.** To leave `H` the path must first leave `G`, and it leaves `H` where its part after `τ_G`
does, by (7.2.6) and (7.2.7). The time `τ_G` is a stopping time up to null sets
(`exists_measurableSet_ae_eq_firstExitTime_lt`), which is enough for the strong Markov property for
laws: the law `ν` of the path after `τ_G` is the mixture of the laws of the diffusions `Y y`, with
`y` distributed as `X_{τ_G}`. The place where a path leaves `H` isn't a measurable function on the
space of all paths, but it agrees with one, `Z`, at `ν`-almost every continuous path
(`exists_measurable_comp_firstExitTime_eq`). A null set for the mixture `ν` is a null set for the
law of `Y y`, for almost every `y`. So both sides are the integral of `f ∘ Z` against `ν`.

## Main results

* `AnalysisBase.Stochastic.IsItoDiffusion.ae_eq_initial`: `X_0 = x` almost surely.
* `AnalysisBase.Stochastic.ae_firstExitTime_ne_top_of_isItoDiffusion`: `τ_H` is finite from almost
  every point where the diffusion leaves `G`.
* `AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_integral_frontier`: (7.2.8), (7.2.9). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Let `closure G ⊆ H`, and let the continuous path `w` leave `H`. Then it leaves `G`, at a time
`τ_G`, the path after `τ_G` leaves `H`, and `w` leaves `H` at the same place as that path. -/
private lemma comp_firstExitTime_eq {E : Type*} [TopologicalSpace E] {G H : Set E}
    (hGH : closure G ⊆ H) {w : ℝ≥0 → E} (hw : Continuous w) (h : firstExitTime H 0 w ≠ ⊤) :
    firstExitTime G 0 w ≠ ⊤ ∧
      firstExitTime H 0 (fun r ↦ w ((firstExitTime G 0 w).untopA + r)) ≠ ⊤ ∧
      w (firstExitTime H 0 w).untopA = w ((firstExitTime G 0 w).untopA +
        (firstExitTime H 0 fun r ↦ w ((firstExitTime G 0 w).untopA + r)).untopA) := by
  have hG : firstExitTime G 0 w ≠ ⊤ :=
    ne_top_of_le_ne_top h (firstExitTime_mono (subset_closure.trans hGH) 0 w)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hG
  have h1 : firstExitTime H 0 w = a + firstExitTime H 0 fun r ↦ w (a + r) := by
    rw [← firstExitTime_eq_of_closure_subset hGH hw ha.symm, firstExitTime_eq_add]
  have h2 : firstExitTime H 0 (fun r ↦ w (a + r)) ≠ ⊤ := fun h0 ↦ h (by rw [h1, h0, add_top])
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 h2
  have hu : ∀ t : ℝ≥0, (t : WithTop ℝ≥0).untopA = t := fun t ↦ WithTop.untopD_coe _ t
  refine ⟨hG, ?_⟩
  rw [← ha, hu, h1, ← hc, ← WithTop.coe_add, hu, hu]
  exact ⟨WithTop.coe_ne_top, rfl⟩

section Diffusion

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
  {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}

/-- **A diffusion starts at its initial point** (Øksendal, (7.1.4)): `X_s = x` almost surely. -/
theorem IsItoDiffusion.ae_eq_initial {s : ℝ≥0} (hX : IsItoDiffusion X b σ s x B ℱ P) :
    ∀ᵐ ω ∂P, X s ω = x := by
  have h0 : timeVolume s s = 0 := by
    have h := timeVolume_singleton s s s
    rw [timeVolume, Set.Icc_self, Measure.restrict_apply_self] at h
    rw [timeVolume, Set.Icc_self]
    exact Measure.restrict_eq_zero.2 h
  have hj : ∀ i, ∀ᵐ ω ∂P, ∀ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P s s
      (fun r ω ↦ σ (X r ω) i j) ω = 0 := fun i ↦
    ae_all_iff.2 fun j ↦ itoIntegralW_self_ae (hX.brownian.isFilteredPreBrownianReal_coord j) s _
  filter_upwards [ae_all_iff.2 fun i ↦ hX.ae_eq s le_rfl i, ae_all_iff.2 hj] with ω hω hjω
  ext i
  rw [hω i, h0, integral_zero_measure, add_zero, Finset.sum_eq_zero fun j _ ↦ hjω i j, add_zero]

/-- Almost every path of a diffusion started at time `0` is continuous. -/
private lemma ae_continuous_path (hX : IsItoDiffusion X b σ 0 x B ℱ P) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
  hX.ae_continuousOn.mono fun _ hω ↦
    continuousOn_univ.1 (hω.mono fun _ _ ↦ Set.mem_Ici.2 zero_le)

/-- The path of a diffusion after `τ_G` is a random element of the space of all paths, up to a null
set. -/
private lemma aemeasurable_path_firstExitTime (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) :
    AEMeasurable (fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω) P := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hτ : AEMeasurable (fun ω ↦ (firstExitTime G 0 fun t ↦ X t ω).untopA) P :=
    WithTop.measurable_untopA.comp_aemeasurable (aemeasurable_firstExitTime
      (fun t ↦ hX.measurable.of_uncurry_left) (ae_continuous_path hX) hG 0)
  refine ⟨fun ω r ↦ X (hτ.mk _ ω + r) ω, measurable_pi_iff.2 fun r ↦
    hX.measurable.comp ((hτ.measurable_mk.add_const r).prodMk measurable_id), ?_⟩
  filter_upwards [hτ.ae_eq_mk] with ω hω
  simp only [← hω]

/-- **The strong Markov property at `τ_G`, for laws**: if `τ_G` is finite almost surely, the law of
the path after `τ_G` is the mixture of the laws of the diffusions `Y y`, with `y` distributed as
`X_{τ_G}`. -/
private lemma map_path_firstExitTime_eq_bind (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G)
    (hτ : ∀ᵐ ω ∂P, firstExitTime G 0 (fun t ↦ X t ω) ≠ ⊤) :
    P.map (fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω) =
      (P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω).bind
        fun y ↦ P'.map fun ω' r ↦ Y y r ω' := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have h := map_path_eq_bind_of_isItoDiffusion hX hY
    (τ := fun ω ↦ firstExitTime G 0 fun t ↦ X t ω) (A := Set.univ)
    (WithTop.measurable_untopA.comp_aemeasurable (aemeasurable_firstExitTime
      (fun t ↦ hX.measurable.of_uncurry_left) (ae_continuous_path hX) hG 0))
    (hτ.mono fun _ hω _ ↦ hω) fun t ↦ by
      simpa only [Set.univ_inter] using
        exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted (ae_continuous_path hX) hG 0 t
  rwa [Measure.restrict_univ] at h

end Diffusion

/-- **The exit time is finite from the boundary of `G`** (Øksendal, p. 123): let `X` be the Itô
diffusion started at `x`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same coefficients,
`Y y` started at `y`. Let `G` and `H` be Borel sets with `closure G ⊆ H`. If `τ_H < ∞` almost surely
for `X`, then, for almost every `y` for the harmonic measure `μ^x_G`, the law of `X_{τ_G}`, also
`τ_H < ∞` almost surely for `Y y`. -/
theorem ae_firstExitTime_ne_top_of_isItoDiffusion {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G H : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hGH : closure G ⊆ H) (hτ : ∀ᵐ ω ∂P, firstExitTime H 0 (fun t ↦ X t ω) ≠ ⊤) :
    ∀ᵐ y ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω),
      ∀ᵐ ω' ∂P', firstExitTime H 0 (fun t ↦ Y y t ω') ≠ ⊤ := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXc := ae_continuous_path hX
  have hΦ := aemeasurable_path_firstExitTime hX hG
  have hlaw := map_path_firstExitTime_eq_bind hX hY hG (by
    filter_upwards [hXc, hτ] with ω hc h using (comp_firstExitTime_eq hGH hc h).1)
  -- a measurable version `T` of the exit time of a path
  obtain ⟨T, hT, hTeq⟩ := exists_measurable_firstExitTime_eq hH 0
    (P.map fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω)
  have hT' : ∀ᵐ w ∂(P.map fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω),
      T w ≠ ⊤ := by
    have hm : MeasurableSet {w | T w ≠ ⊤} := hT (measurableSet_singleton ⊤).compl
    rw [ae_map_iff hΦ hm]
    filter_upwards [hXc, hτ, ae_of_ae_map hΦ hTeq] with ω hc h he
    rw [← he (hc.comp (continuous_const.add continuous_id))]
    exact (comp_firstExitTime_eq hGH hc h).2.1
  have hall := hTeq.and hT'
  rw [hlaw] at hall
  filter_upwards [Measure.ae_ae_of_ae_bind
    (measurable_map_path_of_isItoDiffusion hY).aemeasurable hall] with y hy
  have hYm : Measurable fun ω' r ↦ Y y r ω' :=
    measurable_pi_iff.2 fun r ↦ (hY y).measurable.of_uncurry_left
  filter_upwards [ae_of_ae_map hYm.aemeasurable hy, ae_continuous_path (hY y)] with ω' h hc
  rw [h.1 hc]
  exact h.2

/-- **The mean value property** (Øksendal, (7.2.8), (7.2.9)): let `X` be the Itô diffusion started
at `x`, and let `Y y`, `y ∈ ℝⁿ`, be Itô diffusions with the same coefficients, `Y y` started at `y`.
Let `G` and `H` be Borel sets with `closure G ⊆ H`, let `x ∈ G`, and suppose that `τ_H < ∞` almost
surely. For a bounded Borel function `f`, let `φ(y) = E^y[f(X_{τ_H})]`. Then
`φ(x) = ∫_{∂G} φ(y) dμ^x_G(y)`, where the harmonic measure `μ^x_G` of `X` on `∂G` is the law of
`X_{τ_G}`. -/
theorem integral_comp_firstExitTime_eq_integral_frontier {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G H : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hGH : closure G ⊆ H) (hx : x ∈ G)
    (hτ : ∀ᵐ ω ∂P, firstExitTime H 0 (fun t ↦ X t ω) ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M) :
    ∫ ω, f (X (firstExitTime H 0 fun t ↦ X t ω).untopA ω) ∂P =
      ∫ y in frontier G, ∫ ω', f (Y y (firstExitTime H 0 fun t ↦ Y y t ω').untopA ω') ∂P'
        ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXc := ae_continuous_path hX
  have hΦ := aemeasurable_path_firstExitTime hX hG
  have hlaw := map_path_firstExitTime_eq_bind hX hY hG (by
    filter_upwards [hXc, hτ] with ω hc h using (comp_firstExitTime_eq hGH hc h).1)
  have hYm : ∀ y, Measurable fun ω' r ↦ Y y r ω' := fun y ↦
    measurable_pi_iff.2 fun r ↦ (hY y).measurable.of_uncurry_left
  obtain ⟨M, hM⟩ := hfb
  -- the diffusion leaves `G` through its boundary
  have hfr : ∀ᵐ y ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω),
      y ∈ frontier G := by
    have hm : MeasurableSet {y | y ∈ frontier G} := isClosed_frontier.measurableSet
    rw [ae_map_iff (aemeasurable_comp_firstExitTime
      (fun t ↦ hX.measurable.of_uncurry_left) hXc hG 0) hm]
    filter_upwards [hXc, hτ, hX.ae_eq_initial] with ω hc h h0
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (comp_firstExitTime_eq hGH hc h).1
    rw [← ha]
    exact mem_frontier_of_firstExitTime_eq hc (h0 ▸ hx) ha.symm
  rw [Measure.restrict_eq_self_of_ae_mem hfr]
  -- a measurable version `Z` of the place where a path leaves `H`
  obtain ⟨Z, hZ, hZeq⟩ := exists_measurable_comp_firstExitTime_eq hH 0
    (P.map fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω)
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ P'.map fun ω' r ↦ Y y r ω', measurable_map_path_of_isItoDiffusion hY⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (P'.map fun ω' r ↦ Y y r ω'))⟩
  calc ∫ ω, f (X (firstExitTime H 0 fun t ↦ X t ω).untopA ω) ∂P
      = ∫ ω, f (Z fun r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hXc, hτ, ae_of_ae_map hΦ hZeq] with ω hc h he
        rw [← he (hc.comp (continuous_const.add continuous_id))]
        exact congrArg f (comp_firstExitTime_eq hGH hc h).2.2
    _ = ∫ w, f (Z w) ∂(P.map fun ω r ↦ X ((firstExitTime G 0 fun t ↦ X t ω).untopA + r) ω) :=
        (integral_map hΦ (hf.comp hZ).aestronglyMeasurable).symm
    _ = ∫ y, ∫ w, f (Z w) ∂(κ y) ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) := by
        rw [hlaw]
        exact integral_comp_of_forall_abs_le (κ := κ) (hf.comp hZ) fun w ↦ hM (Z w)
    _ = ∫ y, ∫ ω', f (Y y (firstExitTime H 0 fun t ↦ Y y t ω').untopA ω') ∂P'
          ∂(P.map fun ω ↦ X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) := by
        rw [hlaw] at hZeq
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_bind
          (measurable_map_path_of_isItoDiffusion hY).aemeasurable hZeq] with y hy
        have hi : ∫ w, f (Z w) ∂(κ y) = ∫ ω', f (Z fun r ↦ Y y r ω') ∂P' :=
          integral_map (hYm y).aemeasurable (hf.comp hZ).aestronglyMeasurable
        rw [hi]
        refine integral_congr_ae ?_
        filter_upwards [ae_of_ae_map (hYm y).aemeasurable hy, ae_continuous_path (hY y)]
          with ω' h hc
        rw [← h hc]

end AnalysisBase.Stochastic
