/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation
import AnalysisBase.Stochastic.GaussianSpace
import AnalysisBase.Stochastic.ItoBrownianIntegral
import AnalysisBase.Stochastic.ItoIntegralDeterministicSpan
import AnalysisBase.Stochastic.ItoIntegralInner

/-! # The closed linear span of a Brownian motion

For a process `Y`, `L(Y, T)` is the closure in `L²(P)` of the linear combinations of `1` and the
`Y_s`, `s ≤ T` (`AnalysisBase.Stochastic.linearClosedSpan`). For a real Brownian motion `B` it
consists of the variables `c + ∫_0^T g dB` with `c` a constant and `g ∈ L²[0, T]` deterministic.

The integral `g ↦ ∫_0^T g dB` is a linear isometry `I` from `L²[0, T]` to `L²(P)`. For
`W ∈ L(B, T)` put `g = I* W`, with `I*` the adjoint. As `B_s = I 1_{[0, s)}`, the isometry gives
`E[(I g) B_s] = ⟨g, 1_{[0, s)}⟩ = E[W B_s]`, so `W - E[W] - I g` is orthogonal to `1` and to every
`B_s`. It lies in `L(B, T)`, so it is `0`. Øksendal, *Stochastic Differential Equations*, uses this
in Section 6.2 for the Brownian motion `R` of Lemma 6.2.6, in the proof of Lemma 6.2.7.

## Main results

* `AnalysisBase.Stochastic.mem_linearClosedSpan_iff`: `W ∈ L(Y, t)` if and only if `W` is
  orthogonal to every `ξ` that is orthogonal to `1` and to the `Y_s`, `s ≤ t`.
* `AnalysisBase.Stochastic.eq_zero_of_mem_linearClosedSpan`: an element of `L(Y, t)` orthogonal to
  `1` and to the `Y_s`, `s ≤ t`, is `0`.
* `AnalysisBase.Stochastic.itoIntegral_mem_linearClosedSpan`: `∫_0^T g dB ∈ L(B, T)`.
* `AnalysisBase.Stochastic.exists_itoIntegral_of_mem_linearClosedSpan`: every `W ∈ L(B, T)` is
  `E[W] + ∫_0^T g dB` for a deterministic `g ∈ L²[0, T]`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### The closed linear span of a process -/

/-- **`L(Y, t)` depends only on the classes of the `Y_s`**: if `Y_s = Y'_s` almost surely for every
`s ≤ t`, then `L(Y, t) = L(Y', t)`. -/
theorem linearClosedSpan_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y Y' : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hYY' : ∀ s ≤ t, Y s =ᵐ[P] Y' s) :
    linearClosedSpan Y P t = linearClosedSpan Y' P t := by
  unfold linearClosedSpan
  congr 2
  ext W
  simp only [Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨s, hs, hW⟩
    exact ⟨s, hs, hW.trans (hYY' s hs)⟩
  · rintro ⟨s, hs, hW⟩
    exact ⟨s, hs, hW.trans (hYY' s hs).symm⟩

/-- **`L(Y, t)` by orthogonality**: for `Y_s ∈ L²(P)`, `s ≤ t`, a class `W` lies in `L(Y, t)` if and
only if `E[ξ W] = 0` for every `ξ ∈ L²(P)` with `E[ξ] = 0` and `E[ξ Y_s] = 0` for all `s ≤ t`. -/
theorem mem_linearClosedSpan_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hY : ∀ s ≤ t, MemLp (Y s) 2 P)
    {W : Lp ℝ 2 P} :
    W ∈ linearClosedSpan Y P t ↔ ∀ ξ : Lp ℝ 2 P, ∫ ω, ξ ω ∂P = 0 →
      (∀ s ≤ t, ∫ ω, ξ ω * Y s ω ∂P = 0) → ∫ ω, ξ ω * W ω ∂P = 0 := by
  rw [linearClosedSpan, mem_topologicalClosure_span_iff]
  refine ⟨fun hW ξ h1 hξY ↦ hW ξ ?_, fun hW ξ hξ ↦ hW ξ ?_ fun s hs ↦ ?_⟩
  · rintro W' (hW' | ⟨s, hs, hW'⟩)
    · rw [← h1]
      exact integral_congr_ae (hW'.mono fun ω hω ↦ by simp only [hω, mul_one])
    · rw [← hξY s hs]
      exact integral_congr_ae (hW'.mono fun ω hω ↦ by simp only [hω])
  · have hc : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
    rw [← hξ (hc.toLp _) (Or.inl hc.coeFn_toLp)]
    exact integral_congr_ae (hc.coeFn_toLp.mono fun ω hω ↦ by simp only [hω, mul_one])
  · rw [← hξ ((hY s hs).toLp _) (Or.inr ⟨s, hs, (hY s hs).coeFn_toLp⟩)]
    exact integral_congr_ae ((hY s hs).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- **Only `0` in `L(Y, t)` is orthogonal to the generators**: if `W ∈ L(Y, t)` has `E[W] = 0` and
`E[W Y_s] = 0` for all `s ≤ t`, where the `Y_s` are in `L²(P)`, then `W = 0`. -/
theorem eq_zero_of_mem_linearClosedSpan {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hY : ∀ s ≤ t, MemLp (Y s) 2 P)
    {W : Lp ℝ 2 P} (hW : W ∈ linearClosedSpan Y P t) (h1 : ∫ ω, W ω ∂P = 0)
    (hWY : ∀ s ≤ t, ∫ ω, W ω * Y s ω ∂P = 0) : W = 0 := by
  have h := (mem_linearClosedSpan_iff hY).1 hW W h1 hWY
  rw [← inner_self_eq_zero (𝕜 := ℝ), L2.inner_def, ← h]
  simp only [Real.inner_apply]

/-- The constants lie in `L(Y, t)`. -/
theorem toLp_const_mem_linearClosedSpan {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (c : ℝ) :
    (memLp_const c : MemLp (fun _ : Ω ↦ c) 2 P).toLp _ ∈ linearClosedSpan Y P t := by
  have hc : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have h1 : hc.toLp _ ∈ linearClosedSpan Y P t :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hc.coeFn_toLp))
  have e : (memLp_const c : MemLp (fun _ : Ω ↦ c) 2 P).toLp _ = c • hc.toLp _ := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ by simp)
  rw [e]
  exact Submodule.smul_mem _ c h1

/-! ### The integral of a deterministic function -/

/-- A deterministic `g ∈ L²[0, T]` with a measurable representative is in `V(0, T)`. (The same as
the private `memV_of_deterministic_span` of
`AnalysisBase.Stochastic.ItoIntegralDeterministicSpan`.) -/
private lemma memV_of_deterministic_cls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- **The Itô isometry for deterministic integrands**: for a real Brownian motion `B` for `ℱ` and
measurable `f, g ∈ L²[0, T]`, `E[(∫_0^T f dB) (∫_0^T g dB)] = ∫_0^T f g ds`. -/
theorem integral_itoIntegral_mul_itoIntegral_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {f g : ℝ≥0 → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 (timeVolume 0 T)) (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    ∫ ω, itoIntegral B ℱ P 0 T (fun s _ ↦ f s) ω * itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω ∂P =
      ∫ s, f s * g s ∂(timeVolume 0 T) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hf1, hf2, hf3⟩ := memV_of_deterministic_cls ℱ P hfm hf
  obtain ⟨hg1, hg2, hg3⟩ := memV_of_deterministic_cls ℱ P hgm hg
  rw [integral_itoIntegral_mul_itoIntegral hB hf1 hf2 hf3 hg1 hg2 hg3]
  simp

/-- **`B_s = ∫_0^T 1_{[0, s)} dB`** for a real Brownian motion `B` for `ℱ` and `s ≤ T`, almost
surely. -/
theorem itoIntegral_indicator_Iio_one_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {s T : ℝ≥0} (hs : s ≤ T) :
    itoIntegral B ℱ P 0 T (fun r _ ↦ (Set.Iio s).indicator 1 r) =ᵐ[P] B s := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h := itoIntegral_indicator_Ico hB (S := 0) (T := T) (a := 0) (b := s) le_rfl (zero_le) hs
    (Z := fun _ ↦ 1) measurable_const (memLp_const 1)
  have e : (fun r (_ : Ω) ↦ (Set.Iio s).indicator (1 : ℝ≥0 → ℝ) r) =
      fun r (_ : Ω) ↦ (Set.Ico 0 s).indicator (fun _ ↦ (1 : ℝ)) r := by
    rw [← bot_eq_zero, Set.Ico_bot]
    rfl
  rw [e]
  filter_upwards [h, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
  rw [h1, h2, one_mul, sub_zero]

/-- The integral `g ↦ ∫_0^T g dB` of deterministic functions is a linear isometry from `L²[0, T]` to
`L²(P)`. -/
private lemma exists_linearIsometry_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (T : ℝ≥0) :
    ∃ I : Lp ℝ 2 (timeVolume 0 T) →ₗᵢ[ℝ] Lp ℝ 2 P, ∀ g : Lp ℝ 2 (timeVolume 0 T),
      I g = itoIntegral B ℱ P 0 T (fun s _ ↦ g s) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hV := fun g : Lp ℝ 2 (timeVolume 0 T) ↦ memV_of_deterministic_cls ℱ P
    (Lp.stronglyMeasurable g).measurable (Lp.memLp g)
  have hcongr : ∀ {f g : ℝ≥0 → ℝ}, f =ᵐ[timeVolume 0 T] g →
      itoIntegral B ℱ P 0 T (fun s _ ↦ f s) = itoIntegral B ℱ P 0 T (fun s _ ↦ g s) :=
    fun hfg ↦ itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 T)
      (ν := P)).ae_eq_comp hfg)
  -- linearity, from `itoIntegral_const_mul_add`
  have hlin : ∀ (c : ℝ) (f g : Lp ℝ 2 (timeVolume 0 T)),
      itoIntegral B ℱ P 0 T (fun s _ ↦ (c • f + g : Lp ℝ 2 (timeVolume 0 T)) s) =
        c • itoIntegral B ℱ P 0 T (fun s _ ↦ f s) + itoIntegral B ℱ P 0 T (fun s _ ↦ g s) := by
    intro c f g
    rw [← itoIntegral_const_mul_add hB (hV f).1 (hV f).2.1 (hV f).2.2 (hV g).1 (hV g).2.1
      (hV g).2.2 c]
    refine hcongr ?_
    filter_upwards [Lp.coeFn_add (c • f) g, Lp.coeFn_smul c f] with s h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have hzero : itoIntegral B ℱ P 0 T (fun s _ ↦ (0 : Lp ℝ 2 (timeVolume 0 T)) s) = 0 := by
    have h := hlin 1 0 0
    rw [smul_zero, zero_add, one_smul] at h
    exact left_eq_add.1 h
  refine ⟨{ toFun := fun g ↦ itoIntegral B ℱ P 0 T (fun s _ ↦ g s)
            map_add' := fun f g ↦ ?_
            map_smul' := fun c f ↦ ?_
            norm_map' := fun g ↦ ?_ }, fun _ ↦ rfl⟩
  · have h := hlin 1 f g
    rwa [one_smul, one_smul] at h
  · have h := hlin c f 0
    rwa [add_zero, hzero, add_zero] at h
  · have h := integral_itoIntegral_mul_itoIntegral_deterministic hB
      (Lp.stronglyMeasurable g).measurable (Lp.memLp g) (Lp.stronglyMeasurable g).measurable
      (Lp.memLp g)
    have h' : inner ℝ (itoIntegral B ℱ P 0 T (fun s _ ↦ g s))
        (itoIntegral B ℱ P 0 T (fun s _ ↦ g s)) = inner ℝ g g := by
      simp only [L2.inner_def, Real.inner_apply]
      exact h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h'
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-! ### The closed linear span of a Brownian motion -/

/-- **The integrals of deterministic functions lie in the closed span of the Brownian motion**: for
a real Brownian motion `B` for `ℱ` and a deterministic `g ∈ L²[0, T]`, `∫_0^T g dB ∈ L(B, T)`. -/
theorem itoIntegral_mem_linearClosedSpan {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (timeVolume 0 T)) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ∈ linearClosedSpan B P T := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine (mem_linearClosedSpan_iff fun s _ ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two).2 fun ξ _ hξB ↦ ?_
  exact integral_mul_itoIntegral_eq_zero_of_forall hB hg (Lp.memLp ξ) hξB

/-- **The closed span of a Brownian motion consists of integrals of deterministic functions**: for
a real Brownian motion `B` for `ℱ`, every `W ∈ L(B, T)` is `E[W] + ∫_0^T g dB` almost surely, for
a deterministic measurable `g ∈ L²[0, T]`. -/
theorem exists_itoIntegral_of_mem_linearClosedSpan {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {W : Lp ℝ 2 P}
    (hW : W ∈ linearClosedSpan B P T) :
    ∃ g : ℝ≥0 → ℝ, Measurable g ∧ MemLp g 2 (timeVolume 0 T) ∧
      (W : Ω → ℝ) =ᵐ[P] fun ω ↦ ∫ ω', W ω' ∂P + itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hBL : ∀ s, MemLp (B s) 2 P := fun s ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  obtain ⟨I, hI⟩ := exists_linearIsometry_itoIntegral hB T
  -- `g = I* W`
  set g : Lp ℝ 2 (timeVolume 0 T) := ContinuousLinearMap.adjoint I.toContinuousLinearMap W with hg
  have hgm : Measurable g := (Lp.stronglyMeasurable g).measurable
  refine ⟨g, hgm, Lp.memLp g, ?_⟩
  set c : ℝ := ∫ ω', W ω' ∂P with hc
  have hcL : MemLp (fun _ : Ω ↦ c) 2 P := memLp_const c
  -- `W - E[W] - I g` is in `L(B, T)` and orthogonal to `1` and to every `B_s`
  set Δ : Lp ℝ 2 P := W - hcL.toLp _ - itoIntegral B ℱ P 0 T (fun s _ ↦ g s) with hΔ
  have hΔmem : Δ ∈ linearClosedSpan B P T :=
    sub_mem (sub_mem hW (toLp_const_mem_linearClosedSpan B T c))
      (itoIntegral_mem_linearClosedSpan hB (Lp.memLp g))
  have hΔcoe : (Δ : Ω → ℝ) =ᵐ[P] fun ω ↦
      W ω - c - itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω := by
    filter_upwards [Lp.coeFn_sub (W - hcL.toLp _) (itoIntegral B ℱ P 0 T (fun s _ ↦ g s)),
      Lp.coeFn_sub W (hcL.toLp _), hcL.coeFn_toLp] with ω h1 h2 h3
    rw [hΔ, h1, Pi.sub_apply, h2, Pi.sub_apply, h3]
  have hWi : Integrable (W : Ω → ℝ) P := (Lp.memLp W).integrable one_le_two
  have hIgL := Lp.memLp (itoIntegral B ℱ P 0 T (fun s _ ↦ g s))
  have hIg0 : ∫ ω, itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω ∂P = 0 := by
    obtain ⟨h1, h2, h3⟩ := memV_of_deterministic_cls ℱ P hgm (Lp.memLp g)
    exact integral_itoIntegral hB h1 h2 h3
  have hΔ1 : ∫ ω, Δ ω ∂P = 0 := by
    have hWc : Integrable (fun ω ↦ W ω - c) P := hWi.sub (integrable_const c)
    rw [integral_congr_ae hΔcoe, integral_sub hWc (hIgL.integrable one_le_two),
      integral_sub hWi (integrable_const c), hIg0]
    simp [hc]
  have hΔB : ∀ s ≤ T, ∫ ω, Δ ω * B s ω ∂P = 0 := by
    intro s hs
    have hkm : Measurable ((Set.Iio s).indicator (1 : ℝ≥0 → ℝ)) :=
      measurable_one.indicator measurableSet_Iio
    have hk : MemLp ((Set.Iio s).indicator (1 : ℝ≥0 → ℝ)) 2 (timeVolume 0 T) :=
      (memLp_const (1 : ℝ)).indicator measurableSet_Iio.nullMeasurableSet
    have hkB := itoIntegral_indicator_Iio_one_ae_eq hB hs
    have hIk : I (hk.toLp _) = itoIntegral B ℱ P 0 T (fun r _ ↦ (Set.Iio s).indicator 1 r) := by
      rw [hI]
      exact itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 T)
        (ν := P)).ae_eq_comp hk.coeFn_toLp)
    -- `E[W B_s] = ⟨W, I k⟩ = ⟨g, k⟩ = ⟨I g, I k⟩ = E[(I g) B_s]`
    have hinner : inner ℝ (I g) (I (hk.toLp _)) = inner ℝ W (I (hk.toLp _)) := by
      rw [I.inner_map_map, hg]
      exact ContinuousLinearMap.adjoint_inner_left I.toContinuousLinearMap (hk.toLp _) W
    rw [hIk, hI, L2.inner_def, L2.inner_def] at hinner
    simp only [Real.inner_apply] at hinner
    have e1 : ∫ ω, itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω * B s ω ∂P = ∫ ω, W ω * B s ω ∂P := by
      refine Eq.trans ?_ (hinner.trans ?_) <;>
      · refine integral_congr_ae ?_
        filter_upwards [hkB] with ω hω
        rw [hω]
    have hi1 : Integrable (fun ω ↦ W ω * B s ω) P := (Lp.memLp W).integrable_mul (hBL s)
    have hi2 : Integrable (fun ω ↦ c * B s ω) P :=
      ((hBL s).integrable one_le_two).const_mul c
    have hi3 : Integrable (fun ω ↦ itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω * B s ω) P :=
      hIgL.integrable_mul (hBL s)
    have hi12 : Integrable (fun ω ↦ W ω * B s ω - c * B s ω) P := hi1.sub hi2
    calc ∫ ω, Δ ω * B s ω ∂P
        = ∫ ω, (W ω * B s ω - c * B s ω -
            itoIntegral B ℱ P 0 T (fun s _ ↦ g s) ω * B s ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hΔcoe] with ω hω
          rw [hω]
          ring
      _ = 0 := by
          rw [integral_sub hi12 hi3, integral_sub hi1 hi2, e1, integral_const_mul,
            hB.integral_eval s]
          ring
  have hzero := eq_zero_of_mem_linearClosedSpan (fun s _ ↦ hBL s) hΔmem hΔ1 hΔB
  have hcoe0 : (Δ : Ω → ℝ) =ᵐ[P] 0 := by
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hΔcoe, hcoe0] with ω h1 h2
  rw [h2, Pi.zero_apply] at h1
  linarith

end AnalysisBase.Stochastic
