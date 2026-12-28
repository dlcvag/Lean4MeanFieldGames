/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Duality
import AnalysisBase.Lp.DualityL1

/-!
# Lp duality and reflexivity on σ-finite measure spaces

Finite-measure representers agree on overlaps of the standard exhaustion. Gluing them
and passing the uniform norm bound to the limit gives the global representer, including
L1. Applying this representation twice proves reflexivity for `1 < p < ∞`.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace AnalysisBase.Lp

/-- Extend a restricted Lp function by zero, preserving its norm. -/
private def lpExtendByZero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s) :
    Lp ℝ p (μ.restrict s) →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
        (Lp.memLp f)).toLp (s.indicator f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp (f + g))),
          MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)),
          MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp g)),
          Lp.coeFn_add
          (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp _)
          (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp g)).toLp _),
          (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)] with x hfg hf hg hadd hlocal
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          exact hlocal hx
        · simp [hx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp (c • f))),
          MemLp.coeFn_toLp
          ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)),
          Lp.coeFn_smul c
          (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp _),
          (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)] with x hcf hf hsmul hlocal
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          exact hlocal hx
        · simp [hx] }
    1 (by
      intro f
      change ‖((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
        (Lp.memLp f)).toLp (s.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet])

private theorem lpExtendByZero_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (f : Lp ℝ p (μ.restrict s)) :
    lpExtendByZero hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f))

private theorem norm_lpExtendByZero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (f : Lp ℝ p (μ.restrict s)) : ‖lpExtendByZero hs f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (lpExtendByZero_coeFn hs f),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

private theorem eq_of_lpPairing_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (g₁ g₂ : Lp ℝ q μ)
    (h : ∀ f : Lp ℝ p μ, (∫ x, g₁ x * f x ∂μ) = ∫ x, g₂ x * f x ∂μ) :
    g₁ = g₂ := by
  apply Lp.ext
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμs
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
    exact memLp_one_iff_integrable.mp (((Lp.memLp g₁).restrict s).mono_exponent
      (Fact.out : 1 ≤ q))
  · intro s hs hμs
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
    exact memLp_one_iff_integrable.mp (((Lp.memLp g₂).restrict s).mono_exponent
      (Fact.out : 1 ≤ q))
  · intro s hs hμs
    have hi := h (indicatorConstLp (μ := μ) p hs hμs.ne (1 : ℝ))
    have heq (g : Lp ℝ q μ) :
        (∫ x, g x * indicatorConstLp (μ := μ) p hs hμs.ne (1 : ℝ) x ∂μ) =
        ∫ x in s, g x ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := p) (hs := hs)
        (hμs := hμs.ne) (c := (1 : ℝ))] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    simpa only [heq] using hi

private theorem exists_glued_spanningSets {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (g : ℕ → α → ℝ) (hg : ∀ n, Measurable (g n))
    (hcompat : ∀ n m, g n =ᵐ[μ.restrict (spanningSets μ n ∩ spanningSets μ m)] g m) :
    ∃ f : α → ℝ, Measurable f ∧ ∀ n, f =ᵐ[μ.restrict (spanningSets μ n)] g n := by
  let f : α → ℝ := fun x => g (spanningSetsIndex μ x) x
  have hf : Measurable f :=
    (measurable_from_prod_countable_left (f := fun y : α × ℕ => g y.2 y.1)
      (fun n => hg n)).comp
      (measurable_id.prodMk (measurableSet_spanningSetsIndex μ))
  refine ⟨f, hf, ?_⟩
  intro n
  apply (ae_restrict_iff' (measurableSet_spanningSets μ n)).2
  have hall : ∀ m, ∀ᵐ x ∂μ,
      x ∈ spanningSets μ m ∩ spanningSets μ n → g m x = g n x := by
    intro m
    exact (ae_restrict_iff'
      ((measurableSet_spanningSets μ m).inter (measurableSet_spanningSets μ n))).1
      (hcompat m n)
  filter_upwards [ae_all_iff.2 hall] with x hx hxn
  exact hx (spanningSetsIndex μ x) ⟨mem_spanningSetsIndex μ x, hxn⟩

private theorem eLpNorm_le_of_spanningSets {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {q C : ℝ≥0∞} {f : α → ℝ} (hf : Measurable f)
    (hbound : ∀ n, eLpNorm f q (μ.restrict (spanningSets μ n)) ≤ C) :
    eLpNorm f q μ ≤ C := by
  classical
  apply Lp.eLpNorm_le_of_ae_tendsto (f := fun n => (spanningSets μ n).indicator f)
    (u := atTop)
  · filter_upwards with n
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_spanningSets μ n).nullMeasurableSet]
    exact hbound n
  · intro n
    exact (hf.indicator (measurableSet_spanningSets μ n)).aestronglyMeasurable
  · exact hf.aestronglyMeasurable
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets μ x] with n hn
    exact (Set.indicator_of_mem hn f).symm

private theorem integral_mul_extendByZero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (g : α → ℝ) (f : Lp ℝ p (μ.restrict s)) :
    (∫ x, g x * lpExtendByZero hs f x ∂μ) = ∫ x in s, g x * f x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [lpExtendByZero_coeFn hs f] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private theorem norm_comp_extendByZero_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (φ : Lp ℝ p μ →L[ℝ] ℝ) : ‖φ.comp (lpExtendByZero hs)‖ ≤ ‖φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  simpa only [ContinuousLinearMap.comp_apply, norm_lpExtendByZero] using
    φ.le_opNorm (lpExtendByZero hs f)

private theorem representers_agree_on_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (φ : Lp ℝ p μ →L[ℝ] ℝ) (gs : Lp ℝ q (μ.restrict s))
    (gt : Lp ℝ q (μ.restrict t))
    (hgs : ∀ f : Lp ℝ p (μ.restrict s),
      φ (lpExtendByZero hs f) = ∫ x, gs x * f x ∂μ.restrict s)
    (hgt : ∀ f : Lp ℝ p (μ.restrict t),
      φ (lpExtendByZero ht f) = ∫ x, gt x * f x ∂μ.restrict t) :
    gs =ᵐ[μ.restrict s] gt := by
  have hgr : MemLp gt q (μ.restrict s) :=
    (Lp.memLp gt).mono_measure (Measure.restrict_mono_set μ hst)
  let gr : Lp ℝ q (μ.restrict s) := hgr.toLp gt
  have heq : gs = gr := by
    apply eq_of_lpPairing_eq (p := p)
    intro f
    have hft : MemLp (s.indicator f) p (μ.restrict t) := by
      apply (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
      rw [Measure.restrict_restrict_of_subset hst]
      exact Lp.memLp f
    let ft : Lp ℝ p (μ.restrict t) := hft.toLp (s.indicator f)
    have hext : lpExtendByZero ht ft = lpExtendByZero hs f := by
      apply Lp.ext
      filter_upwards [lpExtendByZero_coeFn ht ft, lpExtendByZero_coeFn hs f,
        (ae_restrict_iff' ht).mp hft.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, h₂]
      by_cases hx : x ∈ t
      · rw [Set.indicator_of_mem hx, h₃ hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hst h))]
    rw [← hgs f, ← hext, hgt ft]
    calc
      (∫ x, gt x * ft x ∂μ.restrict t) =
          ∫ x, s.indicator (fun x => gt x * f x) x ∂μ.restrict t := by
        apply integral_congr_ae
        filter_upwards [hft.coeFn_toLp] with x hx
        rw [show ft x = s.indicator f x from hx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      _ = ∫ x, gt x * f x ∂μ.restrict s := by
        rw [integral_indicator hs, Measure.restrict_restrict_of_subset hst]
      _ = ∫ x, gr x * f x ∂μ.restrict s := by
        apply integral_congr_ae
        exact (hgr.coeFn_toLp.mul ae_eq_rfl).symm
  rw [heq]
  exact hgr.coeFn_toLp

private theorem tendsto_spanning_truncation
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    Tendsto (fun n =>
      ((Lp.memLp f).indicator (measurableSet_spanningSets μ n).nullMeasurableSet).toLp
      ((spanningSets μ n).indicator (f : α → ℝ))) atTop (𝓝 f) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let F (n : ℕ) : α → ℝ := (spanningSets μ n).indicator (f : α → ℝ)
  have hF n : MemLp (F n) p μ :=
    (Lp.memLp f).indicator (measurableSet_spanningSets μ n).nullMeasurableSet
  suffices ht : Tendsto (fun n => eLpNorm (F n - (f : α → ℝ)) p μ) atTop (𝓝 0) by
    simpa only [Lp.toLp_coeFn] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF (f : α → ℝ) (Lp.memLp f)).mpr ht
  have hnorm n : eLpNorm (F n - (f : α → ℝ)) p μ =
      (∫⁻ x, ‖F n x - f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      ((hF n).sub (Lp.memLp f)).aestronglyMeasurable]
    rfl
  simp_rw [hnorm]
  have hi : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (Lp.memLp f)).ne
  have ht : Tendsto (fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hz : (0 : ℝ≥0∞) = ∫⁻ _ : α, (0 : ℝ≥0∞) ∂μ := by simp
    rw [hz]
    apply tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ ^ p.toReal)
    · intro n
      exact (((Lp.stronglyMeasurable f).indicator (measurableSet_spanningSets μ n)).sub
        (Lp.stronglyMeasurable f)).measurable.enorm.pow_const _
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ spanningSets μ n
      · simp [F, hx, ENNReal.zero_rpow_of_pos hpr]
      · simp [F, hx]
    · exact hi
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_spanningSets μ x] with n hn
      simp [F, hn, ENNReal.zero_rpow_of_pos hpr]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr)] using
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp ht

private theorem lpExtendByZero_restrict_eq_indicator
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) {s : Set α} (hs : MeasurableSet s) :
    lpExtendByZero hs (LpToLpRestrictCLM α ℝ ℝ μ p s f) =
      ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator (f : α → ℝ)) := by
  apply Lp.ext
  filter_upwards [lpExtendByZero_coeFn hs (LpToLpRestrictCLM α ℝ ℝ μ p s f),
    ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
    (ae_restrict_iff' hs).mp (LpToLpRestrictCLM_coeFn ℝ s f)] with x he hi hr
  rw [he, hi]
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    exact hr hx
  · simp [hx]

private theorem tendsto_lpExtendByZero_restrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (f : Lp ℝ p μ) :
    Tendsto (fun n => lpExtendByZero (measurableSet_spanningSets μ n)
      (LpToLpRestrictCLM α ℝ ℝ μ p (spanningSets μ n) f)) atTop (𝓝 f) := by
  simp_rw [lpExtendByZero_restrict_eq_indicator]
  exact tendsto_spanning_truncation hp_top f

private theorem exists_representer_on_spanningSets
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ ≤ ‖φ‖ ∧ ∀ n (f : Lp ℝ p (μ.restrict (spanningSets μ n))),
      φ (lpExtendByZero (measurableSet_spanningSets μ n) f) =
        ∫ x in spanningSets μ n, g x * f x ∂μ := by
  have hrep (n : ℕ) : ∃ g : Lp ℝ q (μ.restrict (spanningSets μ n)),
      ‖g‖ = ‖φ.comp (lpExtendByZero (measurableSet_spanningSets μ n))‖ ∧
      ∀ f : Lp ℝ p (μ.restrict (spanningSets μ n)),
        φ (lpExtendByZero (measurableSet_spanningSets μ n) f) =
          ∫ x in spanningSets μ n, g x * f x ∂μ := by
    have : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
      ⟨by simpa using measure_spanningSets_lt_top μ n⟩
    exact exists_representer_of_finiteMeasure_one_le hp_top
      (φ.comp (lpExtendByZero (measurableSet_spanningSets μ n)))
  choose g hnorm hrepr using hrep
  have hcompat (n m : ℕ) :
      g n =ᵐ[μ.restrict (spanningSets μ n ∩ spanningSets μ m)] g m := by
    rcases le_total n m with hnm | hmn
    · rw [Set.inter_eq_left.mpr (spanningSets_mono hnm)]
      exact representers_agree_on_subset (measurableSet_spanningSets μ n)
        (measurableSet_spanningSets μ m) (spanningSets_mono hnm) φ (g n) (g m)
        (hrepr n) (hrepr m)
    · rw [Set.inter_eq_right.mpr (spanningSets_mono hmn)]
      exact (representers_agree_on_subset (measurableSet_spanningSets μ m)
        (measurableSet_spanningSets μ n) (spanningSets_mono hmn) φ (g m) (g n)
        (hrepr m) (hrepr n)).symm
  obtain ⟨h, hmeas, hlocal⟩ := exists_glued_spanningSets (fun n => (g n : α → ℝ))
    (fun n => (Lp.stronglyMeasurable (g n)).measurable) hcompat
  have hbound : eLpNorm h q μ ≤ ENNReal.ofReal ‖φ‖ := by
    apply eLpNorm_le_of_spanningSets hmeas
    intro n
    rw [eLpNorm_congr_ae (hlocal n), ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hnorm n).trans_le
      (norm_comp_extendByZero_le (measurableSet_spanningSets μ n) φ))
  have hmem : MemLp h q μ := hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem.toLp h, ?_, ?_⟩
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg φ) hbound
  · intro n f
    rw [hrepr n f]
    apply integral_congr_ae
    have heq0 : (hmem.toLp h : α → ℝ) =ᵐ[μ.restrict (spanningSets μ n)] h :=
      ae_restrict_of_ae hmem.coeFn_toLp
    have heq := heq0.trans (hlocal n)
    exact (heq.mul ae_eq_rfl).symm

/-- **Riesz representation for `Lᵖ`** on a σ-finite measure space, for `1 ≤ p < ∞`: every continuous
linear functional is integration against a unique function in the conjugate space, with the same
norm. This includes `p = 1`, where the conjugate space is `L^∞`. -/
theorem exists_representer_of_sigmaFinite {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_top : p ≠ ⊤) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ = ‖φ‖ ∧ (∀ f : Lp ℝ p μ, φ f = ∫ x, g x * f x ∂μ) ∧
      ∀ g' : Lp ℝ q μ, (∀ f : Lp ℝ p μ, φ f = ∫ x, g' x * f x ∂μ) → g' = g := by
  obtain ⟨g, hnorm, hlocal⟩ := exists_representer_on_spanningSets (q := q) hp_top φ
  let ψ : Lp ℝ p μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g
  have heq : φ = ψ := by
    apply ContinuousLinearMap.ext
    intro f
    let F (n : ℕ) : Lp ℝ p μ := lpExtendByZero (measurableSet_spanningSets μ n)
      (LpToLpRestrictCLM α ℝ ℝ μ p (spanningSets μ n) f)
    have hF : Tendsto F atTop (𝓝 f) := tendsto_lpExtendByZero_restrict hp_top f
    have hval (n : ℕ) : φ (F n) = ψ (F n) := by
      change φ (lpExtendByZero (measurableSet_spanningSets μ n)
        (LpToLpRestrictCLM α ℝ ℝ μ p (spanningSets μ n) f)) =
        (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g
          (lpExtendByZero (measurableSet_spanningSets μ n)
            (LpToLpRestrictCLM α ℝ ℝ μ p (spanningSets μ n) f))
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      change φ (F n) = ∫ x, g x * F n x ∂μ
      rw [show F n = lpExtendByZero (measurableSet_spanningSets μ n)
        (LpToLpRestrictCLM α ℝ ℝ μ p (spanningSets μ n) f) from rfl,
        integral_mul_extendByZero]
      exact hlocal n _
    exact tendsto_nhds_unique ((φ.continuous.tendsto f).comp hF)
      (((ψ.continuous.tendsto f).comp hF).congr fun n => (hval n).symm)
  have hrepr (f : Lp ℝ p μ) : φ f = ∫ x, g x * f x ∂μ := by
    rw [heq]
    exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g f
  refine ⟨g, le_antisymm hnorm ?_, hrepr, ?_⟩
  · rw [heq]
    exact norm_lpPairing_le g
  · intro g' hg'
    apply eq_of_lpPairing_eq (p := p)
    intro f
    exact (hg' f).symm.trans (hrepr f)

/-- On a σ-finite measure space, `Lᵖ` is reflexive for `1 < p < ∞`. -/
theorem reflexive_lp_of_sigmaFinite {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)) := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  intro Φ
  let pairing : Lp ℝ q μ →L[ℝ] (Lp ℝ p μ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p
  obtain ⟨f, _, hf, _⟩ := exists_representer_of_sigmaFinite (q := p) hq_top (Φ.comp pairing)
  refine ⟨f, ?_⟩
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨g, _, hg, _⟩ := exists_representer_of_sigmaFinite (q := q) hp_top φ
  have hpair : pairing g = φ := by
    apply ContinuousLinearMap.ext
    intro u
    exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g u).trans (hg u).symm
  rw [NormedSpace.dual_def, hg f]
  have hf' := hf g
  change Φ (pairing g) = _ at hf'
  rw [hpair] at hf'
  rw [hf']
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

end AnalysisBase.Lp
