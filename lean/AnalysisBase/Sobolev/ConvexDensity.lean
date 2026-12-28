/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexDilation
import AnalysisBase.Sobolev.OpenWeakMollify

/-!
# Density of smooth functions in `W^{1,p}` of a bounded convex open set

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let
`Ω ⊆ E` be open, bounded and convex, `1 ≤ p < ∞`. If `u ∈ W^{1,p}(Ω)` with weak derivative `g`
(`MemW1pOn μ Ω p u g`), then there are smooth functions `wₙ : E → ℝ` with compact support such
that `wₙ → u` and `D wₙ → g` in `L^p(Ω)` (operator norm for the derivative).

The proof follows Brezis, Theorem 9.2 (star-shaped case): dilate towards an interior point
(`MemW1pOn.comp_dil`), so that `u ∘ D_t` is Sobolev on a neighbourhood of the compact set
`closure Ω`; mollify there (`exists_smooth_approx_lp`); then let `t → 1⁻` using the continuity of
dilations in `L^p`.

* `tendsto_eLpNorm_comp_dil_sub_restrict`, `tendsto_eLpNorm_smul_comp_dil_sub_restrict`:
  `f ∘ D_t → f` in `L^p(Ω)` as `t → 1⁻`.
* `exists_eLpNorm_le_sum_apply`: the `L^p` norm of an `E →L[ℝ] ℝ`-valued function is bounded by a
  constant times the sum of the norms of its values on a basis.
* `exists_smooth_approx_dil`: approximation of `u ∘ D_t` on `Ω`, for a fixed `t < 1`.
* `exists_contDiff_approx_of_convex`: **the main theorem.**
* `MemW1pOn.of_forall_smooth`: a property closed under the two convergences and true for
  restrictions of `C_c^∞(E)` functions holds on all of `W^{1,p}(Ω)`.
-/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- If two functions agree on a measurable set `S`, the `L^p(S)` norm of the first is at most the
`L^p` norm of the second. -/
theorem eLpNorm_restrict_le_of_eqOn {β : Type*} [NormedAddCommGroup β] {S : Set E}
    (hS : MeasurableSet S) {p : ℝ≥0∞} {F G : E → β} (h : ∀ x ∈ S, F x = G x) :
    eLpNorm F p (μ.restrict S) ≤ eLpNorm G p μ := by
  have : eLpNorm F p (μ.restrict S) = eLpNorm G p (μ.restrict S) :=
    eLpNorm_congr_ae ((ae_restrict_iff' hS).2 (ae_of_all _ h))
  rw [this]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Continuity of dilations in `L^p(Ω)`**: for `Ω` convex and open, `x₀ ∈ Ω`,
`f ∈ L^p(Ω)`, `1 ≤ p < ∞`, `f ∘ D_t → f` in `L^p(Ω)` as `t → 1⁻`. -/
theorem tendsto_eLpNorm_comp_dil_sub_restrict (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : E → ℝ}
    (hf : MemLp f p (μ.restrict Ω)) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => f (BoxSobolev.dil x₀ t x) - f x) p (μ.restrict Ω))
      (𝓝[<] 1) (𝓝 0) := by
  have hH : MemLp (Ω.indicator f) p μ :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf
  have hlim := (BoxSobolev.tendsto_eLpNorm_comp_dil_sub hp hpt x₀ hH).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine eLpNorm_restrict_le_of_eqOn hΩ.measurableSet fun x hx => ?_
  have hD := dil_mem_of_mem hconv hΩ hx₀ ht.1.le ht.2 hx
  simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hD]

/-- **Continuity of the scaled dilation in `L^p(Ω)`**: `t · (h ∘ D_t) → h` in `L^p(Ω)` as
`t → 1⁻`. -/
theorem tendsto_eLpNorm_smul_comp_dil_sub_restrict (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : E → ℝ}
    (hf : MemLp f p (μ.restrict Ω)) :
    Tendsto (fun t : ℝ =>
      eLpNorm (fun x => t * f (BoxSobolev.dil x₀ t x) - f x) p (μ.restrict Ω))
      (𝓝[<] 1) (𝓝 0) := by
  have hH : MemLp (Ω.indicator f) p μ :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf
  have hlim := (BoxSobolev.tendsto_eLpNorm_smul_comp_dil_sub hp hpt x₀ hH).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine eLpNorm_restrict_le_of_eqOn hΩ.measurableSet fun x hx => ?_
  have hD := dil_mem_of_mem hconv hΩ hx₀ ht.1.le ht.2 hx
  simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hD]

/-- A component `g · v` of an `L^p` function with values in `E →L[ℝ] ℝ` is in `L^p`. -/
theorem memLp_apply_of_memLp {ν : Measure E} {p : ℝ≥0∞} (hg : MemLp g p ν) (v : E) :
    MemLp (fun x => g x v) p ν :=
  MemLp.of_le_mul (c := ‖v‖) hg.norm
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_norm, mul_comm]
      exact (g x).le_opNorm v)

/-- **The `L^p` norm of an `E →L[ℝ] ℝ`-valued function is controlled by its values on a basis.**
There is a finite constant `C` such that for every measure and every strongly measurable
`F : E → (E →L[ℝ] ℝ)`, `‖F‖_p ≤ C ∑ᵢ ‖F · bᵢ‖_p`, where `b` is `Module.finBasis ℝ E`. -/
theorem exists_eLpNorm_le_sum_apply {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ν : Measure E) (F : E → E →L[ℝ] ℝ), AEStronglyMeasurable F ν →
      eLpNorm F p ν ≤ C * ∑ i, eLpNorm (fun x => F x (Module.finBasis ℝ E i)) p ν := by
  set b := Module.finBasis ℝ E with hb
  set κ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i) with hκ
  set K : ℝ := ∑ i, ‖κ i‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hA : ∀ A : E →L[ℝ] ℝ, ‖A‖ ≤ K * ∑ i, ‖A (b i)‖ := by
    intro A
    have h1 : A = ∑ i, A (b i) • κ i := by
      ext x
      have hx := b.sum_repr x
      calc A x = A (∑ i, b.repr x i • b i) := by rw [hx]
        _ = ∑ i, b.repr x i * A (b i) := by rw [map_sum]; simp
        _ = (∑ i, A (b i) • κ i) x := by simp [hκ, mul_comm]
    calc ‖A‖ = ‖∑ i, A (b i) • κ i‖ := congrArg norm h1
      _ ≤ ∑ i, ‖A (b i) • κ i‖ := norm_sum_le _ _
      _ = ∑ i, ‖A (b i)‖ * ‖κ i‖ := by simp [norm_smul]
      _ ≤ ∑ i, ‖A (b i)‖ * K := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => ‖κ j‖) (fun j _ => norm_nonneg _)
              (Finset.mem_univ i)) (norm_nonneg _)
      _ = K * ∑ i, ‖A (b i)‖ := by rw [← Finset.sum_mul, mul_comm]
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun ν F hF => ?_⟩
  have hpt : ∀ x, ‖F x‖ ≤ ‖K * ∑ i, ‖F x (b i)‖‖ := fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg hK0 (Finset.sum_nonneg fun i _ => norm_nonneg _))]
    exact hA (F x)
  have hmeasi : ∀ i, AEStronglyMeasurable (fun x => ‖F x (b i)‖) ν := fun i =>
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_aestronglyMeasurable hF).norm
  calc eLpNorm F p ν ≤ eLpNorm (fun x => K * ∑ i, ‖F x (b i)‖) p ν :=
        eLpNorm_mono_ae hF (ae_of_all _ hpt)
    _ = eLpNorm (K • ∑ i, fun x => ‖F x (b i)‖) p ν := by
        congr 1; funext x; simp [Finset.sum_apply]
    _ ≤ ‖K‖ₑ * eLpNorm (∑ i, fun x => ‖F x (b i)‖) p ν := eLpNorm_const_smul_le
    _ ≤ ENNReal.ofReal K * ∑ i, eLpNorm (fun x => ‖F x (b i)‖) p ν := by
        rw [Real.enorm_of_nonneg hK0]
        exact mul_le_mul_right (eLpNorm_sum_le hp) _
    _ = ENNReal.ofReal K * ∑ i, eLpNorm (fun x => F x (b i)) p ν := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _
          ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_aestronglyMeasurable hF)

/-- **Smooth approximation of the dilate `u ∘ D_t` on `Ω`, for a fixed `t < 1`.** For `Ω` convex,
open and bounded, `u ∈ W^{1,p}(Ω)` and `ε > 0` there is a smooth function `w` with compact support
on `E` such that `w` is `ε`-close to `u ∘ D_t` in `L^p(Ω)`, and the components of `D w` along the
basis are `ε`-close to those of `t • (g ∘ D_t)`. -/
theorem exists_smooth_approx_dil (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (h : MemW1pOn μ Ω p u g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      eLpNorm (fun x => w x - u (BoxSobolev.dil x₀ t x)) p (μ.restrict Ω) < ε ∧
      ∀ i : Fin (Module.finrank ℝ E),
        eLpNorm (fun x => fderiv ℝ w x (Module.finBasis ℝ E i) -
          (t • g (BoxSobolev.dil x₀ t x)) (Module.finBasis ℝ E i)) p (μ.restrict Ω) < ε := by
  have hUt : IsOpen (BoxSobolev.dil x₀ t ⁻¹' Ω) :=
    hΩ.preimage (BoxSobolev.continuous_dil x₀ t)
  have hW := h.comp_dil hΩ x₀ ht0
  obtain ⟨χ, N, hχ, hc, hs, -, hsm, -, htu, htg⟩ := exists_smooth_approx_lp hUt hW.2.2 hΩ
    hΩb.isCompact_closure (closure_subset_preimage_dil hconv hΩ hx₀ ht0.le ht1) hp hpt hW.1
    hW.2.1
  have hev := (htu.eventually (gt_mem_nhds hε)).and
    (eventually_all.2 fun i => (htg (Module.finBasis ℝ E i)).eventually (gt_mem_nhds hε))
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  refine ⟨mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => χ y * u (BoxSobolev.dil x₀ t y), hsm n, ?_, hn1,
    hn2⟩
  have hcg : HasCompactSupport (fun y => χ y * u (BoxSobolev.dil x₀ t y)) := by
    show HasCompactSupport (χ * fun y => u (BoxSobolev.dil x₀ t y))
    exact hc.mul_right
  exact HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ)
    (BoxSobolev.mollifierBump E n).hasCompactSupport_normed hcg

/-- **Density of smooth functions in `W^{1,p}` of a bounded convex open set.**
Let `Ω ⊆ E` be open, bounded and convex, `1 ≤ p < ∞`, and `u ∈ W^{1,p}(Ω)` with weak derivative
`g`. Then there are smooth functions `wₙ : E → ℝ` with compact support such that `wₙ → u` and
`D wₙ → g` in `L^p(Ω)`, the latter in the operator norm of `E →L[ℝ] ℝ`. -/
theorem exists_contDiff_approx_of_convex (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (h : MemW1pOn μ Ω p u g) :
    ∃ w : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      Tendsto (fun n => eLpNorm (fun x => w n x - u x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (w n) x - g x) p (μ.restrict Ω))
        atTop (𝓝 0) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ _ => 0, fun _ => contDiff_const, fun _ => HasCompactSupport.zero, by simp,
      by simp⟩
  obtain ⟨tk, ht0, ht1, htk⟩ : ∃ tk : ℕ → ℝ, (∀ k, 0 < tk k) ∧ (∀ k, tk k < 1) ∧
      Tendsto tk atTop (𝓝[<] 1) := by
    refine ⟨fun k => 1 - (1 / ((k : ℝ) + 1)) / 2, fun k => ?_, fun k => ?_, ?_⟩
    · have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith
    · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
      · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        show 1 - (1 / ((k : ℝ) + 1)) / 2 < 1
        linarith
  obtain ⟨ek, hek0, hek⟩ : ∃ ek : ℕ → ℝ≥0∞, (∀ k, 0 < ek k) ∧ Tendsto ek atTop (𝓝 0) := by
    refine ⟨fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1)), fun k => ?_, ?_⟩
    · exact ENNReal.ofReal_pos.2 (by positivity)
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex := fun k : ℕ => exists_smooth_approx_dil hconv hΩ hΩb hx₀ (ht0 k) (ht1 k) hp hpt h
    (hek0 k)
  choose w hw1 hw2 hw3 hw4 using hex
  have hu_t : Tendsto (fun k => eLpNorm (fun x => u (BoxSobolev.dil x₀ (tk k) x) - u x) p
      (μ.restrict Ω)) atTop (𝓝 0) :=
    (tendsto_eLpNorm_comp_dil_sub_restrict hconv hΩ hx₀ hp hpt h.1).comp htk
  refine ⟨w, hw1, hw2, ?_, ?_⟩
  · have hsum : Tendsto (fun k => ek k + eLpNorm (fun x => u (BoxSobolev.dil x₀ (tk k) x) - u x)
        p (μ.restrict Ω)) atTop (𝓝 0) := by
      have := hek.add hu_t
      rwa [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun k => bot_le) fun k => ?_
    exact (BoxSobolev.eLpNorm_sub_le_add hp (fun x => w k x) u
      (fun x => u (BoxSobolev.dil x₀ (tk k) x))).trans (add_le_add (hw3 k).le le_rfl)
  · obtain ⟨C, hCtop, hC⟩ := exists_eLpNorm_le_sum_apply (E := E) hp
    have hhi : ∀ i, MemLp (fun x => g x (Module.finBasis ℝ E i)) p (μ.restrict Ω) := fun i =>
      memLp_apply_of_memLp h.2.1 _
    have hi : ∀ i, Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (w k) x (Module.finBasis ℝ E i) -
        g x (Module.finBasis ℝ E i)) p (μ.restrict Ω)) atTop (𝓝 0) := by
      intro i
      have h1 := (tendsto_eLpNorm_smul_comp_dil_sub_restrict hconv hΩ hx₀ hp hpt (hhi i)).comp
        htk
      have hsum := hek.add h1
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun k => bot_le) fun k => ?_
      have e : (fun x => (tk k • g (BoxSobolev.dil x₀ (tk k) x)) (Module.finBasis ℝ E i) -
          g x (Module.finBasis ℝ E i)) = fun x =>
          tk k * g (BoxSobolev.dil x₀ (tk k) x) (Module.finBasis ℝ E i) -
            g x (Module.finBasis ℝ E i) := by
        funext x; simp
      have := BoxSobolev.eLpNorm_sub_le_add (ν := μ.restrict Ω) hp
        (fun x => fderiv ℝ (w k) x (Module.finBasis ℝ E i))
        (fun x => g x (Module.finBasis ℝ E i))
        (fun x => (tk k • g (BoxSobolev.dil x₀ (tk k) x)) (Module.finBasis ℝ E i))
      refine this.trans (add_le_add (hw4 k i).le ?_)
      exact (congrArg (fun F => eLpNorm F p (μ.restrict Ω)) e).le
    have hmeas : ∀ k, AEStronglyMeasurable (fun x => fderiv ℝ (w k) x - g x) (μ.restrict Ω) :=
      fun k => (((hw1 k).continuous_fderiv (by simp)).aestronglyMeasurable).sub
        h.2.1.aestronglyMeasurable
    have hlim := ENNReal.Tendsto.const_mul (a := C)
      (tendsto_finsetSum Finset.univ fun i _ => hi i) (Or.inr hCtop)
    rw [Finset.sum_const_zero, mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => bot_le) fun k => hC _ _ (hmeas k)

/-- **Closedness principle.** On a bounded convex open set, `1 ≤ p < ∞`: if a property `P` of the
pair `(u, g)` is stable under limits in `L^p(Ω) × L^p(Ω; E*)` and holds for the restriction of
every smooth compactly supported function `φ` with `g = Dφ`, then it holds for every
`W^{1,p}(Ω)` function. (For instance any identity between two functionals that are continuous in
the `W^{1,p}(Ω)` norm.) -/
theorem MemW1pOn.of_forall_smooth (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (P : (E → ℝ) → (E → E →L[ℝ] ℝ) → Prop)
    (hclosed : ∀ (un : ℕ → E → ℝ) (gn : ℕ → E → E →L[ℝ] ℝ) (u : E → ℝ) (g : E → E →L[ℝ] ℝ),
      (∀ n, P (un n) (gn n)) →
      Tendsto (fun n => eLpNorm (fun x => un n x - u x) p (μ.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => gn n x - g x) p (μ.restrict Ω)) atTop (𝓝 0) →
      P u g)
    (hsmooth : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      P φ (fun x => fderiv ℝ φ x))
    (h : MemW1pOn μ Ω p u g) : P u g := by
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_contDiff_approx_of_convex hconv hΩ hΩb hp hpt h
  exact hclosed w (fun n x => fderiv ℝ (w n) x) u g (fun n => hsmooth _ (hw1 n) (hw2 n)) hw3 hw4

end

end AnalysisBase.Sobolev.OpenWeak
