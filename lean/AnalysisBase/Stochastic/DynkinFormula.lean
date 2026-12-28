/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoDiffusionBasic
import AnalysisBase.Stochastic.ItoProcessExpectation
import AnalysisBase.Stochastic.SDECoefficients
import AnalysisBase.Stochastic.SDEConditioning
import AnalysisBase.Stochastic.SDEStability

/-! # Dynkin's formula

Øksendal, *Stochastic Differential Equations*, Theorem 7.4.1: for the Itô diffusion `X` started at
`x`, a `C²` function `f` with compact support and a stopping time `τ` with `E[τ] < ∞`,
`E[f(X_τ)] = f(x) + E[∫_0^τ L f(X_s) ds]`.

If `τ` is the first exit time from a bounded set, the formula holds for every `C²` function `f`
(Remark (i) after the theorem).

**Proof.** A diffusion is an Itô process with `u = b(X)` and `v = σ(X)`. Lemma 7.3.2 applies, since
the continuous functions `b` and `σ` are bounded on the support of `f`. Now let `f` be `C²` only on
an open set that contains a compact set `K`, and let `X` stay in `K` up to the time `τ`. A `C²`
function with compact support agrees with `f` near `K`, and replacing `f` by it changes neither side
of the formula. For the first exit time from a bounded set `G`, take `K = closure G ∪ {x}`. First
exit times are stopping times only up to null sets, if `ℱ` is not assumed to be right-continuous and
complete, so these two results use the form of Lemma 7.3.2 for such times.

## Main results

* `AnalysisBase.Stochastic.IsItoDiffusion.isItoProcessMultidim`: a diffusion is an Itô process.
* `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoDiffusion`: Theorem 7.4.1.
* `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_forall_mem`: the formula for a function
  that is `C²` near a compact set, up to a time before which the diffusion stays in that set.
* `AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_of_isBounded`: Remark (i). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- **Almost every path of a diffusion started at time `0` is continuous** (Øksendal, Definition
7.1.1 and Theorem 5.2.1). -/
theorem IsItoDiffusion.ae_continuous (hX : IsItoDiffusion X b σ 0 x B ℱ P) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
  hX.ae_continuousOn.mono fun _ hω ↦
    continuousOn_univ.1 (hω.mono fun _ _ ↦ Set.mem_Ici.2 zero_le)

/-- **An Itô diffusion is an Itô process** (Øksendal, Definitions 7.1.1 and 4.2): the diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at time `0` is the `n`-dimensional Itô process with
`u(t, ω) = b(X_t(ω))` and `v(t, ω) = σ(X_t(ω))`. -/
theorem IsItoDiffusion.isItoProcessMultidim (hX : IsItoDiffusion X b σ 0 x B ℱ P) :
    IsItoProcessMultidim X (fun i t ω ↦ b (X t ω) i) (fun i l t ω ↦ σ (X t ω) i l) B ℱ P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_growth_of_lipschitz hD
  have hb : ∀ i, Continuous fun y ↦ b y i := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
      (continuous_of_lipschitz hD).1
  have hbm : ∀ i, Measurable (Function.uncurry fun (_ : ℝ≥0) y ↦ b y i) := fun i ↦
    (hb i).measurable.comp measurable_snd
  refine ⟨fun i l T ↦ (hX.isSDESolution T).diffusion_mem_itoClassW (measurable_of_lipschitz hD).2
      (fun _ _ ↦ hC) le_rfl i l,
    fun i ↦ measurable_uncurry_comp_process (hbm i) hX.measurable,
    fun i ↦ adapted_comp_process (hbm i) hX.adapted, fun i ↦ ?_, fun i t ↦ ?_⟩
  · filter_upwards [hX.ae_continuous] with ω hω t
    have hc : Continuous fun s ↦ b (X s ω) i := (hb i).comp hω
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hc.continuousOn
    have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
    exact (Integrable.of_bound hc.aestronglyMeasurable M (hmem.mono hM)).2
  · filter_upwards [hX.ae_eq t zero_le i, hX.ae_eq_initial] with ω h1 h2
    rw [h1, h2]

end

/-- **Dynkin's formula** (Øksendal, Theorem 7.4.1): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `f` be a `C²` function with compact support,
and let `τ` be a stopping time with `E[τ] < ∞`. Then
`E[f(X_τ)] = f(x) + E[∫_0^τ L f(X_s) ds]`, where `L f = A f` is the right side of (7.3.3). -/
theorem integral_comp_stoppedValue_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue X τ ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_mem_tsupport (continuous_of_lipschitz hD).1
    (continuous_of_lipschitz hD).2 hfc
  exact integral_comp_stoppedValue_eq_of_isItoProcessMultidim hX.brownian hX.measurable_brownian
    hX.ae_continuous_brownian hX.isItoProcessMultidim hX.measurable hX.adapted hX.ae_continuous
    hX.ae_eq_initial hf hfc ⟨C, fun _ _ h ↦ hC _ h⟩ hτ hτi

/-- **Dynkin's formula while the diffusion stays in a compact set**: let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `f` be `C²` on an open set `U`, and let `K ⊆ U`
be compact. Let `τ` be a random time with `E[τ] < ∞` such that, for every `t`, the event `{τ < t}`
agrees with an event of `ℱ_t` up to a null set. If almost surely `X_s ∈ K` for every `s ≤ τ`, then
`E[f(X_τ)] = f(x) + E[∫_0^τ L f(X_s) ds]`. -/
theorem integral_comp_stoppedValue_eq_of_forall_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f U) {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] ({ω | τ ω < t} : Set Ω))
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞)
    (hmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ K) :
    ∫ ω, f (stoppedValue X τ ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨g, hg, hgc, hgf⟩ := exists_contDiff_hasCompactSupport_eventuallyEq hK hU hKU hf
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_mem_tsupport (continuous_of_lipschitz hD).1
    (continuous_of_lipschitz hD).2 hgc
  -- the formula for `g`, which agrees with `f` near `K`
  have h : ∫ ω, g (stoppedValue X τ ω) ∂P = g x +
      ∫ ω, ∫ s, diffusionOperator b σ g (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P :=
    integral_comp_stoppedValue_eq_of_forall_ae_eq hX.brownian hX.measurable_brownian
      hX.ae_continuous_brownian hX.isItoProcessMultidim hX.measurable hX.adapted hX.ae_continuous
      hX.ae_eq_initial hg hgc ⟨C, fun _ _ h ↦ hC _ h⟩ hτ hτi
  have hxK : x ∈ K := by
    obtain ⟨ω, h1, h2⟩ := (hmem.and hX.ae_eq_initial).exists
    exact h2 ▸ h1 0 bot_le
  -- almost surely `τ` is finite, and `X_s ∈ K` for every `s` in `[0, τ]`
  have hτK : ∀ᵐ ω ∂P, ∀ s ≤ (τ ω).untopA, X s ω ∈ K := by
    filter_upwards [hmem, ae_lt_top' (aemeasurable_of_forall_ae_eq hτ) hτi.ne] with ω hω hfin s hs
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    have hu : (τ ω).untopA = c := by rw [← hc]; exact WithTop.untopD_coe _ c
    exact hω s (hc ▸ WithTop.coe_le_coe.2 (hs.trans_eq hu))
  have h1 : ∫ ω, g (stoppedValue X τ ω) ∂P = ∫ ω, f (stoppedValue X τ ω) ∂P :=
    integral_congr_ae (hτK.mono fun ω hω ↦ (hgf _ (hω _ le_rfl)).eq_of_nhds)
  have h2 : ∫ ω, ∫ s, diffusionOperator b σ g (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P =
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
    refine integral_congr_ae (hτK.mono fun ω hω ↦ integral_congr_ae ?_)
    have hs : ∀ᵐ s ∂(timeVolume 0 (τ ω).untopA), s ∈ Set.Icc 0 (τ ω).untopA :=
      ae_restrict_mem measurableSet_Icc
    exact hs.mono fun s hs ↦ diffusionOperator_congr (hgf _ (hω s hs.2))
  rw [← h1, ← h2, ← (hgf x hxK).eq_of_nhds]
  exact h

/-- **Dynkin's formula at the first exit time from a bounded set** (Øksendal, Section 7.4, Remark
(i)): let `X` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `G` be a
bounded Borel set, and let `τ_G = inf {t > 0 ; X_t ∉ G}` satisfy `E[τ_G] < ∞`. Then
`E[f(X_{τ_G})] = f(x) + E[∫_0^{τ_G} L f(X_s) ds]` for every `C²` function `f`. -/
theorem integral_comp_firstExitTime_eq_of_isBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (hτi : ∫⁻ ω, (firstExitTime G 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ ω, f (X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω)
        ∂(timeVolume 0 (firstExitTime G 0 fun t ↦ X t ω).untopA) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  -- up to `τ_G` the diffusion is in the compact set `closure G ∪ {x}`
  refine integral_comp_stoppedValue_eq_of_forall_mem hX
    ((hGb.isCompact_closure.union isCompact_singleton : IsCompact (closure G ∪ {x}))) isOpen_univ
    (Set.subset_univ _) hf.contDiffOn
    (exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted hX.ae_continuous hG 0) hτi ?_
  filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hω h0 s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · exact Or.inr h0
  · exact Or.inl (mem_closure_of_le_firstExitTime hω (pos_iff_ne_zero.2 hs0) hs)

/-- **Exit times from open sets have positive expectation**: the first exit time of an Itô
diffusion started at `x` from an open set `U ∋ x` has `0 < E[τ_U]`, since a continuous path stays
in `U` for some positive time. -/
theorem lintegral_firstExitTime_pos_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hx : x ∈ U) : 0 < ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  have hm : AEMeasurable (fun ω ↦ (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞)) P :=
    aemeasurable_firstExitTime hXm hX.ae_continuous hU.measurableSet 0
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' hm]
  intro h0
  have hF : ∀ᵐ ω ∂P, False := by
    filter_upwards [h0, hX.ae_continuous, hX.ae_eq_initial] with ω h hc hx0
    -- a continuous path stays in `U` for some time
    have hnhds : ∀ᶠ t in nhds (0 : ℝ≥0), X t ω ∈ U :=
      hc.continuousAt.eventually (hU.mem_nhds (show X 0 ω ∈ U by rw [hx0]; exact hx))
    obtain ⟨ε, hε, hεU⟩ := NNReal.nhds_zero_basis.eventually_iff.1 hnhds
    have hlt : firstExitTime U 0 (fun t ↦ X t ω) < ε := by
      have h' : firstExitTime U 0 (fun t ↦ X t ω) = ((0 : ℝ≥0) : WithTop ℝ≥0) := h
      rw [h']
      exact WithTop.coe_lt_coe.2 hε
    obtain ⟨s, -, hs, hsU⟩ := firstExitTime_lt_coe_iff.1 hlt
    exact hsU (hεU hs)
  obtain ⟨_, h⟩ := hF.exists
  exact h

end AnalysisBase.Stochastic
