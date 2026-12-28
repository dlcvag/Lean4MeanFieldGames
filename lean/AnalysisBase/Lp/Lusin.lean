/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Lusin's Theorem, Continuous Approximation, and Variable-Dominator Dominated Convergence

This file proves three results from L. C. Evans and R. F. Gariepy, *Measure Theory and Fine
Properties of Functions* (Revised Edition, 2015), Sections 1.2–1.3:

* `AnalysisBase.Lp.lusin_theorem` (Theorem 1.14, p. 21): Lusin's theorem for a locally finite
  Borel measure on `ℝⁿ`, a measurable function `f : ℝⁿ → ℝᵐ`, and a measurable set `A` of finite
  measure.
* `AnalysisBase.Lp.lusin_continuous_approximation` (Theorem 1.15, p. 22): approximation of a
  measurable function `f : ℝⁿ → ℝᵐ` on a finite-measure set `A` by a globally continuous function
  `g : ℝⁿ → ℝᵐ` agreeing with `f` outside a set of measure `< ε`.
* `AnalysisBase.Lp.dominated_convergence_variable_dominators` (Theorem 1.20, p. 28): variant of
  the dominated convergence theorem with variable integrable dominators `|f_k| ≤ g_k` where
  `g_k → g₀` almost everywhere and `∫ g_k → ∫ g₀`.
-/

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ## Lusin's theorem and continuous approximation (Theorems 1.14 and 1.15) -/

/-- **Lusin's theorem** (Evans–Gariepy, Theorem 1.14, p. 21):
Let `μ` be a locally finite Borel measure on `ℝⁿ`, let `f : ℝⁿ → ℝᵐ` be measurable, and let
`A ⊆ ℝⁿ` be a measurable set with `μ A ≠ ∞`. For every `ε > 0`, there exists a compact set
`K ⊆ A` such that `μ (A \ K) < ε` and `f` is continuous on `K`. -/
theorem lusin_theorem {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ε ∧ ContinuousOn f K := by
  obtain ⟨b, hb⟩ := exists_seq_basis (EuclideanSpace ℝ (Fin m))
  set ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_ne_zero : ε' ≠ 0 := hε'_pos.ne'
  have hε'_ne_top : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  set δ : ℕ → ℝ≥0∞ := fun k => ε' / 2 / 2 * (2⁻¹ : ℝ≥0∞) ^ k
  have hδ_half_ne_zero : ∀ k : ℕ, δ k / 2 ≠ 0 := by
    intro k
    simp only [δ]
    refine ENNReal.div_ne_zero.mpr ⟨?_, by norm_num⟩
    refine mul_ne_zero ?_ (pow_ne_zero k (by simp))
    exact ENNReal.div_ne_zero.mpr ⟨ENNReal.div_ne_zero.mpr ⟨hε'_ne_zero, by norm_num⟩, by norm_num⟩
  have hpre_meas : ∀ k : ℕ, MeasurableSet (f ⁻¹' b k) := fun k =>
    hf (hb.isOpen (mem_range_self k)).measurableSet
  set A₁ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => A ∩ f ⁻¹' b k
  set A₂ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => A \ f ⁻¹' b k
  have hA₁_meas : ∀ k, MeasurableSet (A₁ k) := fun k => hA.inter (hpre_meas k)
  have hA₂_meas : ∀ k, MeasurableSet (A₂ k) := fun k => hA.diff (hpre_meas k)
  have hA₁_fin : ∀ k, μ (A₁ k) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hμA (measure_mono inter_subset_left)
  have hA₂_fin : ∀ k, μ (A₂ k) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hμA (measure_mono sdiff_subset)
  choose K₁ hK₁_sub hK₁_comp hK₁_lt using fun k =>
    (hA₁_meas k).exists_isCompact_sdiff_lt (hA₁_fin k) (hδ_half_ne_zero k)
  choose K₂ hK₂_sub hK₂_comp hK₂_lt using fun k =>
    (hA₂_meas k).exists_isCompact_sdiff_lt (hA₂_fin k) (hδ_half_ne_zero k)
  set F : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => K₁ k ∪ K₂ k
  set K : Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : ℕ, F k
  have hF_comp : ∀ k, IsCompact (F k) := fun k => (hK₁_comp k).union (hK₂_comp k)
  have hF_sub : ∀ k, F k ⊆ A := fun k =>
    union_subset ((hK₁_sub k).trans inter_subset_left) ((hK₂_sub k).trans sdiff_subset)
  have hK_sub : K ⊆ A := (iInter_subset F 0).trans (hF_sub 0)
  have hK_comp : IsCompact K :=
    (hF_comp 0).of_isClosed_subset (isClosed_iInter fun k => (hF_comp k).isClosed)
      (iInter_subset F 0)
  have hAF_le : ∀ k, μ (A \ F k) ≤ δ k := by
    intro k
    have hsub : A \ F k ⊆ (A₁ k \ K₁ k) ∪ (A₂ k \ K₂ k) := by
      intro x hx
      rcases hx with ⟨hxA, hxF⟩
      simp only [F, mem_union, not_or] at hxF
      by_cases hxb : x ∈ f ⁻¹' b k
      · exact Or.inl ⟨⟨hxA, hxb⟩, hxF.1⟩
      · exact Or.inr ⟨⟨hxA, hxb⟩, hxF.2⟩
    calc μ (A \ F k)
        ≤ μ ((A₁ k \ K₁ k) ∪ (A₂ k \ K₂ k)) := measure_mono hsub
      _ ≤ μ (A₁ k \ K₁ k) + μ (A₂ k \ K₂ k) := measure_union_le _ _
      _ ≤ δ k / 2 + δ k / 2 := add_le_add (hK₁_lt k).le (hK₂_lt k).le
      _ = δ k := ENNReal.add_halves (δ k)
  have hμAK : μ (A \ K) < ε := by
    have hdiff : A \ K = ⋃ k : ℕ, (A \ F k) := sdiff_iInter A F
    calc μ (A \ K)
        = μ (⋃ k : ℕ, (A \ F k)) := by rw [hdiff]
      _ ≤ ∑' k : ℕ, μ (A \ F k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, δ k := ENNReal.tsum_le_tsum hAF_le
      _ = (ε' / 2 / 2) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by simp only [δ, ENNReal.tsum_mul_left]
      _ = (ε' / 2 / 2) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = ε' / 2 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
      _ < ε' := ENNReal.half_lt_self hε'_ne_zero hε'_ne_top
      _ ≤ ε := min_le_left ε 1
  have hcont : ContinuousOn f K := by
    rw [hb.continuousOn_iff]
    rintro t ⟨k, rfl⟩
    refine ⟨(K₂ k)ᶜ, (hK₂_comp k).isClosed.isOpen_compl, ?_⟩
    ext x
    constructor
    · rintro ⟨hx_pre, hxK⟩
      exact ⟨fun hxK₂ => (hK₂_sub k hxK₂).2 hx_pre, hxK⟩
    · rintro ⟨hx_not_K₂, hxK⟩
      have hxF : x ∈ K₁ k ∪ K₂ k := mem_iInter.mp hxK k
      rcases hxF with hxK₁ | hxK₂
      · exact ⟨(hK₁_sub k hxK₁).2, hxK⟩
      · exact (hx_not_K₂ hxK₂).elim
  exact ⟨K, hK_sub, hK_comp, hμAK, hcont⟩

/-- **Continuous approximation via Lusin's theorem** (Evans–Gariepy, Theorem 1.15, p. 22):
Let `μ` be a locally finite Borel measure on `ℝⁿ`, let `f : ℝⁿ → ℝᵐ` be measurable, and let
`A ⊆ ℝⁿ` be a measurable set with `μ A ≠ ∞`. For every `ε > 0`, there exists a continuous function
`g : ℝⁿ → ℝᵐ` such that `μ {x ∈ A | g x ≠ f x} < ε`. -/
theorem lusin_continuous_approximation {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Continuous g ∧ μ {x ∈ A | g x ≠ f x} < ε := by
  obtain ⟨K, _hKA, hK_comp, hμAK, hfK⟩ := lusin_theorem hf hA hμA hε
  have : TietzeExtension (EuclideanSpace ℝ (Fin m)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  let f_K : C(K, EuclideanSpace ℝ (Fin m)) := ⟨K.domRestrict f, hfK.domRestrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK_comp.isClosed f_K
  refine ⟨g, g.continuous, ?_⟩
  have hsub : {x ∈ A | g x ≠ f x} ⊆ A \ K := by
    rintro x ⟨hxA, hne⟩
    refine ⟨hxA, fun hxK => hne ?_⟩
    exact congr_fun (congr_arg DFunLike.coe hg) ⟨x, hxK⟩
  exact (measure_mono hsub).trans_lt hμAK

/-! ## Dominated convergence theorem with variable dominators (Theorem 1.20) -/

/-- **Dominated convergence theorem with variable dominators** (Evans–Gariepy, Theorem 1.20, p. 28):
Let `(α, μ)` be a measure space, let `f k, f₀ : α → ℝ` with each `f k` almost everywhere strongly
measurable, and let `g k, g₀ : α → ℝ` be integrable. If `f k → f₀` almost everywhere,
`|f k| ≤ g k` almost everywhere for each `k`, `g k → g₀` almost everywhere, and
`∫ g k ∂μ → ∫ g₀ ∂μ`, then `∫ |f k - f₀| ∂μ → 0`. -/
theorem dominated_convergence_variable_dominators {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hg : ∀ k, Integrable (g k) μ) (hg₀ : Integrable g₀ μ)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (f₀ x)))
    (hdom : ∀ k, ∀ᵐ x ∂μ, |f k x| ≤ g k x)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 (g₀ x)))
    (hg_int : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun k => ∫ x, |f k x - f₀ x| ∂μ) atTop (𝓝 0) := by
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf hf_lim
  have hf₀_dom : ∀ᵐ x ∂μ, |f₀ x| ≤ g₀ x := by
    filter_upwards [hf_lim, hg_lim, ae_all_iff.mpr hdom] with x hfx hgx hdomx
    exact le_of_tendsto_of_tendsto hfx.abs hgx (Eventually.of_forall hdomx)
  have hf_int : ∀ k, Integrable (f k) μ := fun k =>
    (hg k).mono' (hf k) (hdom k)
  have hf₀_int : Integrable f₀ μ :=
    hg₀.mono' hf₀_meas hf₀_dom
  -- Step 1: Show `∫ |g k x - g₀ x| ∂μ → 0` via Scheffé's trick on `G k = g k + g₀ - |g k - g₀|`.
  set G : ℕ → α → ℝ := fun k x => g k x + g₀ x - |g k x - g₀ x|
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) μ := fun k =>
    ((hg k).aestronglyMeasurable.add hg₀.aestronglyMeasurable).sub
      ((hg k).aestronglyMeasurable.sub hg₀.aestronglyMeasurable).norm
  have hG_bound : ∀ k, ∀ᵐ x ∂μ, ‖G k x‖ ≤ 2 * g₀ x := by
    intro k
    filter_upwards [hdom k, hf₀_dom] with x hfk hf₀x
    have hgk_nn : 0 ≤ g k x := (abs_nonneg _).trans hfk
    have hg₀_nn : 0 ≤ g₀ x := (abs_nonneg _).trans hf₀x
    rw [Real.norm_eq_abs]
    simp only [G]
    rcases le_total (g k x) (g₀ x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have : g k x + g₀ x - -(g k x - g₀ x) = 2 * g k x := by ring
      rw [this, abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have : g k x + g₀ x - (g k x - g₀ x) = 2 * g₀ x := by ring
      rw [this, abs_of_nonneg (by linarith)]
  have hG_lim : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (2 * g₀ x)) := by
    filter_upwards [hg_lim] with x hgx
    have h1 : Tendsto (fun k => g k x + g₀ x) atTop (𝓝 (g₀ x + g₀ x)) :=
      hgx.add tendsto_const_nhds
    have h2 : Tendsto (fun k => |g k x - g₀ x|) atTop (𝓝 |g₀ x - g₀ x|) :=
      (hgx.sub tendsto_const_nhds).abs
    simpa [G, sub_self, two_mul] using h1.sub h2
  have hG_tendsto : Tendsto (fun k => ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, 2 * g₀ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => 2 * g₀ x) hG_meas (hg₀.const_mul 2)
      hG_bound hG_lim
  have hg_L1 : Tendsto (fun k => ∫ x, |g k x - g₀ x| ∂μ) atTop (𝓝 0) := by
    have h_eq : ∀ k, ∫ x, |g k x - g₀ x| ∂μ =
        (∫ x, g k x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, G k x ∂μ := by
      intro k
      have h_sub_int : Integrable (fun x => |g k x - g₀ x|) μ := ((hg k).sub hg₀).norm
      have h_sum_int : Integrable (fun x => g k x + g₀ x) μ := (hg k).add hg₀
      have hG_eq : ∫ x, G k x ∂μ = (∫ x, g k x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, |g k x - g₀ x| ∂μ := by
        calc ∫ x, G k x ∂μ
            = (∫ x, (g k x + g₀ x) ∂μ) - ∫ x, |g k x - g₀ x| ∂μ :=
              integral_sub h_sum_int h_sub_int
          _ = (∫ x, g k x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, |g k x - g₀ x| ∂μ := by
              rw [integral_add (hg k) hg₀]
      linarith
    simp_rw [h_eq]
    have h_lim_rhs : Tendsto (fun k => (∫ x, g k x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, G k x ∂μ)
        atTop (𝓝 ((∫ x, g₀ x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, 2 * g₀ x ∂μ)) :=
      (hg_int.add tendsto_const_nhds).sub hG_tendsto
    have h_zero : (∫ x, g₀ x ∂μ) + (∫ x, g₀ x ∂μ) - ∫ x, 2 * g₀ x ∂μ = 0 := by
      rw [integral_const_mul]
      ring
    rwa [h_zero] at h_lim_rhs
  -- Step 2: Apply dominated convergence to `H k x = max (|f k x - f₀ x| - |g k x - g₀ x|) 0`.
  set H : ℕ → α → ℝ := fun k x => max (|f k x - f₀ x| - |g k x - g₀ x|) 0
  have hH_meas : ∀ k, AEStronglyMeasurable (H k) μ := fun k =>
    (((hf k).sub hf₀_meas).norm.sub
      ((hg k).aestronglyMeasurable.sub hg₀.aestronglyMeasurable).norm).sup
      aestronglyMeasurable_const
  have hH_bound : ∀ k, ∀ᵐ x ∂μ, ‖H k x‖ ≤ 2 * g₀ x := by
    intro k
    filter_upwards [hdom k, hf₀_dom] with x hfk hf₀x
    have hg₀_nn : 0 ≤ g₀ x := (abs_nonneg _).trans hf₀x
    have hH_nn : 0 ≤ H k x := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hH_nn]
    refine max_le ?_ (by linarith)
    have h_tri1 : |f k x - f₀ x| ≤ |f k x| + |f₀ x| := abs_sub _ _
    have h_tri2 : g k x - g₀ x ≤ |g k x - g₀ x| := le_abs_self _
    linarith
  have hH_lim : ∀ᵐ x ∂μ, Tendsto (fun k => H k x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hf_lim, hg_lim] with x hfx hgx
    have h1 : Tendsto (fun k => |f k x - f₀ x|) atTop (𝓝 |f₀ x - f₀ x|) :=
      (hfx.sub tendsto_const_nhds).abs
    have h2 : Tendsto (fun k => |g k x - g₀ x|) atTop (𝓝 |g₀ x - g₀ x|) :=
      (hgx.sub tendsto_const_nhds).abs
    simpa [H, sub_self] using (h1.sub h2).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hH_tendsto : Tendsto (fun k => ∫ x, H k x ∂μ) atTop (𝓝 0) := by
    simpa [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x => 2 * g₀ x) hH_meas (hg₀.const_mul 2)
        hH_bound hH_lim
  -- Step 3: Conclude `∫ |f k x - f₀ x| ∂μ → 0` by squeezing between `0` and `∫ H k + ∫ |g k - g₀|`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hH_tendsto.add hg_L1) (fun k => ?_) (fun k => ?_)
  · exact integral_nonneg fun x => abs_nonneg _
  · have hH_int : Integrable (H k) μ :=
      (hg₀.const_mul 2).mono' (hH_meas k) (hH_bound k)
    have hg_diff_int : Integrable (fun x => |g k x - g₀ x|) μ := ((hg k).sub hg₀).norm
    have hf_diff_int : Integrable (fun x => |f k x - f₀ x|) μ := ((hf_int k).sub hf₀_int).norm
    rw [← integral_add hH_int hg_diff_int]
    refine integral_mono hf_diff_int (hH_int.add hg_diff_int) fun x => ?_
    dsimp [H]
    have : |f k x - f₀ x| - |g k x - g₀ x| ≤ max (|f k x - f₀ x| - |g k x - g₀ x|) 0 :=
      le_max_left _ _
    linarith

end AnalysisBase.Lp
