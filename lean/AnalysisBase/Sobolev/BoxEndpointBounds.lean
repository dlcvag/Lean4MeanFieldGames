/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Pointwise bounds by `L^∞` norms on a closed box

This file supplies the facts behind the `p = ∞` endpoints of the `C¹` box estimates in
`AnalysisBase.Sobolev.BoxTrace` and `AnalysisBase.Sobolev.BoxPoincare`.

1. `enorm_le_eLpNorm_top_restrict`: a function continuous on a set `s` is bounded at every
   point of `s ∩ closure (interior s)` by its `L^∞` norm for `μ.restrict s`, when `μ` charges
   open sets. A bulk a.e. bound therefore holds at every point of a nondegenerate closed box,
   including its faces and corners.
2. `eLpNorm_restrict_Icc_eq_zero_of_le`: on a box with a collapsed side the restricted volume
   vanishes, so every `eLpNorm` is zero.
3. `enorm_insertNth_sub_le`: on a nondegenerate box, the increment of a `C¹` function between
   two `i`-th coordinate slices is at most `|s - t|` times the `L^∞` norm of `∂ᵢu`, uniformly in
   the transverse variable.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev.BoxEndpoint

/-- A function continuous on `s` is bounded at each point of `s ∩ closure (interior s)` by its
`L^∞` norm for `μ.restrict s`, when `μ` gives positive mass to nonempty open sets. -/
theorem enorm_le_eLpNorm_top_restrict {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [μ.IsOpenPosMeasure]
    {s : Set X} {f : X → E} (hf : ContinuousOn f s) {x : X} (hxs : x ∈ s)
    (hx : x ∈ closure (interior s)) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict s) := by
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  set C := eLpNormEssSup f (μ.restrict s)
  have hint : ∀ y ∈ interior s, ‖f y‖ₑ ≤ C := by
    by_contra! h
    obtain ⟨y, hy, hlt⟩ := h
    set V := interior s ∩ (fun z => ‖f z‖ₑ) ⁻¹' Ioi C with hV_def
    have hVo : IsOpen V :=
      (hf.mono interior_subset).enorm.isOpen_inter_preimage isOpen_interior isOpen_Ioi
    have hnull : μ.restrict s {z | ¬ ‖f z‖ₑ ≤ C} = 0 :=
      ae_iff.mp (enorm_ae_le_eLpNormEssSup f (μ.restrict s))
    have hV0 : μ.restrict s V = 0 :=
      measure_mono_null (fun z hz => not_le.mpr hz.2) hnull
    rw [Measure.restrict_apply hVo.measurableSet,
      inter_eq_left.mpr (inter_subset_left.trans interior_subset)] at hV0
    have hVe : V = ∅ := (hVo.measure_eq_zero_iff μ).mp hV0
    have hyV : y ∈ V := ⟨hy, hlt⟩
    rw [hVe] at hyV
    exact hyV
  exact ContinuousWithinAt.closure_le hx ((hf x hxs).enorm.mono interior_subset)
    continuousWithinAt_const hint

/-- A closed box with positive side lengths is the closure of its interior. -/
theorem closure_interior_Icc {ι : Type*} [Finite ι] {a b : ι → ℝ} (hlt : ∀ j, a j < b j) :
    closure (interior (Icc a b)) = Icc a b := by
  have hsub : (Set.pi univ fun j => Ioo (a j) (b j)) ⊆ Icc a b :=
    fun x hx => ⟨fun j => (hx j (mem_univ j)).1.le, fun j => (hx j (mem_univ j)).2.le⟩
  have hopen : IsOpen (Set.pi univ fun j => Ioo (a j) (b j)) :=
    isOpen_set_pi finite_univ fun j _ => isOpen_Ioo
  have hne : (interior (Icc a b)).Nonempty :=
    ⟨fun j => (a j + b j) / 2, interior_maximal hsub hopen fun j _ =>
      ⟨by linarith [hlt j], by linarith [hlt j]⟩⟩
  rw [(convex_Icc (𝕜 := ℝ) a b).closure_interior_eq_closure_of_nonempty_interior hne,
    isClosed_Icc.closure_eq]

/-- A continuous function on a nondegenerate closed box is bounded at every point of the box,
faces and corners included, by its `L^∞` norm for the restricted volume. -/
theorem enorm_le_eLpNorm_top_restrict_Icc {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {a b : ι → ℝ} (hlt : ∀ j, a j < b j) {f : (ι → ℝ) → E} (hf : ContinuousOn f (Icc a b))
    {x : ι → ℝ} (hx : x ∈ Icc a b) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ (volume.restrict (Icc a b)) :=
  enorm_le_eLpNorm_top_restrict hf hx (by rwa [closure_interior_Icc hlt])

/-- On a box with a collapsed (or reversed) side, the restricted volume vanishes, so every
`eLpNorm` for it is zero. -/
theorem eLpNorm_restrict_Icc_eq_zero_of_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {a b : ι → ℝ} (j : ι) (hj : b j ≤ a j) (f : (ι → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict (Icc a b)) = 0 := by
  have hvol : volume (Icc a b) = 0 := by
    rw [Real.volume_Icc_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hj))
  rw [Measure.restrict_eq_zero.mpr hvol, eLpNorm_measure_zero]

/-- An `L^∞` bound from a pointwise bound on a measurable set, for a function continuous there. -/
theorem eLpNorm_top_restrict_le_of_forall {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) {f : X → E} (hf : ContinuousOn f s)
    {C : ℝ≥0∞} (h : ∀ x ∈ s, ‖f x‖ₑ ≤ C) :
    eLpNorm f ⊤ (μ.restrict s) ≤ C := by
  rw [eLpNorm_exponent_top (hf.aestronglyMeasurable hs)]
  exact eLpNormEssSup_le_of_ae_enorm_bound (ae_restrict_of_forall_mem hs h)

private lemma insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Icc (a i) (b i))
    {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth (α := fun _ => ℝ) t y ∈ Icc a b := by
  rw [mem_Icc, Pi.le_def, Pi.le_def, i.forall_iff_succAbove, i.forall_iff_succAbove]
  exact ⟨⟨by simpa using ht.1, fun j => by simpa using hy.1 j⟩,
    ⟨by simpa using ht.2, fun j => by simpa using hy.2 j⟩⟩

private lemma hasDerivAt_insertNth {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => i.insertNth (α := fun _ => ℝ) r y) (Pi.single i 1) t := by
  rw [hasDerivAt_pi, i.forall_iff_succAbove]
  refine ⟨?_, fun j => ?_⟩
  · simpa using hasDerivAt_id' t
  · simpa [Pi.single_eq_of_ne (i.succAbove_ne j)] using hasDerivAt_const t (y j)

/-- The `i`-th partial derivative of a function that is `C¹` near a closed box is continuous
on the box. -/
theorem continuousOn_partial {n : ℕ} {a b : Fin n → ℝ} (i : Fin n) {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) := by
  have hf : ContinuousOn (fderiv ℝ u) (Icc a b) := fun x hx =>
    ((hu x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp_continuousOn hf

/-- **Slice increments at `p = ∞`.** On a closed box with positive side lengths, for `u` `C¹`
near the box, a transverse point `y` of the `i`-th face and `s, t ∈ [a i, b i]`,
`|u (i.insertNth s y) - u (i.insertNth t y)| ≤ |s - t| ‖∂ᵢu‖_{L^∞(Icc a b)}`. -/
theorem enorm_insertNth_sub_le {n : ℕ} {a b : Fin (n + 1) → ℝ} (hlt : ∀ j, a j < b j)
    (i : Fin (n + 1)) {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    {y : Fin n → ℝ} (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
    {s t : ℝ} (hs : s ∈ Icc (a i) (b i)) (ht : t ∈ Icc (a i) (b i)) :
    ‖u (i.insertNth s y) - u (i.insertNth t y)‖ₑ ≤
      ENNReal.ofReal |s - t| *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  set M := eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b))
  have hM : ∀ x ∈ Icc a b, ‖fderiv ℝ u x (Pi.single i 1)‖ₑ ≤ M := fun x hx =>
    enorm_le_eLpNorm_top_restrict_Icc hlt (continuousOn_partial i hu) hx
  rcases eq_or_ne s t with rfl | hst
  · simp
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hst))).ne']
    exact le_top
  have hC : ∀ r ∈ Icc (a i) (b i),
      ‖fderiv ℝ u (i.insertNth r y) (Pi.single i 1)‖ ≤ M.toReal := fun r hr => by
    have h := hM _ (insertNth_mem_Icc i hr hy)
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hMtop).mp h
  have hderiv : ∀ r ∈ Icc (a i) (b i), HasDerivWithinAt (fun r : ℝ => u (i.insertNth r y))
      (fderiv ℝ u (i.insertNth r y) (Pi.single i 1)) (Icc (a i) (b i)) r := fun r hr =>
    ((((hu _ (insertNth_mem_Icc i hr hy)).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt
      r (hasDerivAt_insertNth i y r)).hasDerivWithinAt
  have hmvt :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hC (convex_Icc _ _) ht hs
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖u (i.insertNth s y) - u (i.insertNth t y)‖
      ≤ ENNReal.ofReal (M.toReal * |s - t|) :=
        ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hmvt)
    _ = ENNReal.ofReal |s - t| * M := by
        rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal hMtop]

end AnalysisBase.Sobolev.BoxEndpoint
