/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak

/-!
# The Sobolev class `W^{1,p}(U)` on an open set

* `MemW1pOn μ U p u g`: `u ∈ L^p(U)`, `g ∈ L^p(U)` (that is, `‖g‖ ∈ L^p(U)`, see
  `MemW1pOn.memLp_norm`) and `g` is the weak derivative of `u` on `U`, `1 ≤ p ≤ ∞`.
* `HasWeakDerivOn.of_tendsto_pairing`: the weak-derivative relation passes to limits that hold
  against compactly supported continuous test functions.
* `HasWeakDerivOn.of_tendsto_eLpNorm`: **closedness of the graph**: if `uₙ → u` and `gₙ → g`
  in `L^p(U)`, `1 ≤ p ≤ ∞`, and `gₙ` is the weak derivative of `uₙ`, then `g` is the weak
  derivative of `u`.
* `HasWeakDerivOn.of_weak_lp`: the same for weak convergence in `L^p(U)`, `1 ≤ p < ∞`, tested
  against `L^{p'}(U)`.
* `MemW1pOn.of_tendsto_eLpNorm`, `MemW1pOn.of_weak_lp`: the corresponding statements for the
  class `W^{1,p}(U)`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V : Set E} {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}

/-- A function in `L^p(U)`, `p ≥ 1`, is locally integrable on `U`. -/
theorem locallyIntegrableOn_of_memLp {α : Type*} [NormedAddCommGroup α] {f : E → α} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict U)) (hp : 1 ≤ p) : LocallyIntegrableOn f U μ :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hp)

/-- **The Sobolev class `W^{1,p}(U)`**: `u` and its weak derivative `g` lie in `L^p(U)`. -/
def MemW1pOn (μ : Measure E) (U : Set E) (p : ℝ≥0∞) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) : Prop :=
  MemLp u p (μ.restrict U) ∧ MemLp g p (μ.restrict U) ∧ HasWeakDerivOn μ U u g

theorem MemW1pOn.memLp_norm {p : ℝ≥0∞} (h : MemW1pOn μ U p u g) :
    MemLp (fun x => ‖g x‖) p (μ.restrict U) := h.2.1.norm

/-- Restriction of a Sobolev function to a smaller open set. -/
theorem MemW1pOn.mono {p : ℝ≥0∞} (hU : IsOpen U) (hVU : V ⊆ U) (h : MemW1pOn μ U p u g) :
    MemW1pOn μ V p u g :=
  ⟨h.1.mono_measure (Measure.restrict_mono_set _ hVU),
    h.2.1.mono_measure (Measure.restrict_mono_set _ hVU), h.2.2.mono hU hVU⟩

theorem MemW1pOn.add {p : ℝ≥0∞} (hU : IsOpen U) (h₁ : MemW1pOn μ U p u g)
    (h₂ : MemW1pOn μ U p w h) : MemW1pOn μ U p (u + w) (g + h) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.add hU h₂.2.2⟩

theorem MemW1pOn.smul {p : ℝ≥0∞} (c : ℝ) (h₁ : MemW1pOn μ U p u g) :
    MemW1pOn μ U p (c • u) (c • g) :=
  ⟨h₁.1.const_smul c, h₁.2.1.const_smul c, h₁.2.2.smul c⟩

/-! ### Closedness of the graph -/

/-- **Convergence of pairings under `L^p` convergence.** If `fᵢ → F` in `L^p(U)`, `1 ≤ p ≤ ∞`,
and `ψ` is continuous with compact support in `U`, then `∫_U fᵢ ψ → ∫_U F ψ`. -/
theorem tendsto_setIntegral_mul_of_tendsto_eLpNorm (hU : IsOpen U) {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → E → ℝ} {F : E → ℝ}
    (hf : ∀ i, LocallyIntegrableOn (f i) U μ) (hF : LocallyIntegrableOn F U μ)
    (hconv : Tendsto (fun i => eLpNorm (f i - F) p (μ.restrict U)) l (𝓝 0))
    {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Tendsto (fun i => ∫ x in U, f i x * ψ x ∂μ) l (𝓝 (∫ x in U, F x * ψ x ∂μ)) := by
  set K := tsupport ψ with hK
  have hKc : IsCompact K := hc
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hc
  have hKfin : μ K < ⊤ := hKc.measure_lt_top
  set e : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal with he
  have he0 : 0 ≤ e := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp [he]
    · have : (1 : ℝ) ≤ p.toReal := by
        have := ENNReal.toReal_mono hpt hp
        simpa using this
      have : 1 / p.toReal ≤ 1 := by
        rw [div_le_one (by linarith)]; exact this
      simp only [he, ENNReal.toReal_one, div_one]; linarith
  set c : ℝ≥0∞ := μ K ^ e with hcdef
  have hcfin : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he0 hKfin.ne
  -- the bound on the difference
  have hbound : ∀ i, ‖(∫ x in U, f i x * ψ x ∂μ) - ∫ x in U, F x * ψ x ∂μ‖ ≤
      C * (eLpNorm (f i - F) p (μ.restrict U) * c).toReal ∨
      eLpNorm (f i - F) p (μ.restrict U) = ⊤ := by
    intro i
    by_cases htop : eLpNorm (f i - F) p (μ.restrict U) = ⊤
    · exact Or.inr htop
    refine Or.inl ?_
    have i1 := integrableOn_mul_of_support hU (hf i) hψ hc hs
    have i2 := integrableOn_mul_of_support hU hF hψ hc hs
    rw [← integral_sub i1 i2]
    have hD : IntegrableOn (f i - F) K μ :=
      ((hf i).sub hF).integrableOn_compact_subset hs hKc
    have e1 : ∫ x in U, (f i x * ψ x - F x * ψ x) ∂μ =
        ∫ x in K, (f i x * ψ x - F x * ψ x) ∂μ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hs fun x hx => ?_
      have : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx.2
      simp [this]
    rw [e1]
    have e2 : ∀ x, f i x * ψ x - F x * ψ x = (f i - F) x * ψ x := fun x => by
      simp [sub_mul]
    simp_rw [e2]
    have hle : ‖∫ x in K, (f i - F) x * ψ x ∂μ‖ ≤ ∫ x in K, C * ‖(f i - F) x‖ ∂μ := by
      refine norm_integral_le_of_norm_le (hD.norm.const_mul C) (ae_of_all _ fun x => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    refine hle.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · have hm : AEStronglyMeasurable (f i - F) (μ.restrict K) := hD.1
      rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K) hp hm
      have h2 : eLpNorm (f i - F) p (μ.restrict K) ≤ eLpNorm (f i - F) p (μ.restrict U) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)
      have h3 : (μ.restrict K) Set.univ ^ e = c := by
        rw [Measure.restrict_apply_univ]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top htop hcfin) ?_
      refine h1.trans ?_
      rw [h3]
      exact mul_le_mul_left h2 _
    · exact (norm_nonneg _).trans (hC 0)
  have hlim : Tendsto (fun i => C * (eLpNorm (f i - F) p (μ.restrict U) * c).toReal) l (𝓝 0) := by
    have h1 : Tendsto (fun i => eLpNorm (f i - F) p (μ.restrict U) * c) l (𝓝 (0 * c)) :=
      ENNReal.Tendsto.mul_const hconv (Or.inr hcfin)
    rw [zero_mul] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa using h2.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ i in l, eLpNorm (f i - F) p (μ.restrict U) < ⊤ :=
    hconv.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  filter_upwards [hev] with i hi
  exact (hbound i).resolve_right hi.ne

/-- **Passing to the limit in the weak-derivative relation**, when `uₙ → u` and `(gₙ · v) → g · v`
against every continuous test function with compact support in `U`. -/
theorem HasWeakDerivOn.of_tendsto_pairing {ι : Type*} {l : Filter ι} [NeBot l]
    {un : ι → E → ℝ} {gn : ι → E → E →L[ℝ] ℝ} (hn : ∀ i, HasWeakDerivOn μ U (un i) (gn i))
    (hu : LocallyIntegrableOn u U μ) (hg : LocallyIntegrableOn g U μ)
    (hconv_u : ∀ ψ : E → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Tendsto (fun i => ∫ x in U, un i x * ψ x ∂μ) l (𝓝 (∫ x in U, u x * ψ x ∂μ)))
    (hconv_g : ∀ ψ : E → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ v : E,
      Tendsto (fun i => ∫ x in U, gn i x v * ψ x ∂μ) l (𝓝 (∫ x in U, g x v * ψ x ∂μ))) :
    HasWeakDerivOn μ U u g := by
  refine ⟨hu, hg, fun φ hφ v => ?_⟩
  have h1 := hconv_u _ (hφ.continuous_fderiv_apply v) (hφ.hasCompactSupport_fderiv_apply v)
    (hφ.tsupport_fderiv_apply_subset v)
  have h2 := (hconv_g φ hφ.continuous hφ.2.1 hφ.2.2 v).neg
  exact tendsto_nhds_unique (h1.congr fun i => (hn i).2.2 φ hφ v) h2

/-- **Closedness of the weak-gradient graph.** If `uₙ → u` and `gₙ → g` in `L^p(U)`,
`1 ≤ p ≤ ∞`, and `gₙ` is the weak derivative of `uₙ`, then `g` is the weak derivative of `u`. -/
theorem HasWeakDerivOn.of_tendsto_eLpNorm (hU : IsOpen U) {ι : Type*} {l : Filter ι} [NeBot l]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {un : ι → E → ℝ} {gn : ι → E → E →L[ℝ] ℝ}
    (hn : ∀ i, HasWeakDerivOn μ U (un i) (gn i))
    (hu : LocallyIntegrableOn u U μ) (hg : LocallyIntegrableOn g U μ)
    (hconv_u : Tendsto (fun i => eLpNorm (un i - u) p (μ.restrict U)) l (𝓝 0))
    (hconv_g : Tendsto (fun i => eLpNorm (gn i - g) p (μ.restrict U)) l (𝓝 0)) :
    HasWeakDerivOn μ U u g := by
  refine HasWeakDerivOn.of_tendsto_pairing hn hu hg
    (fun ψ hψ hc hs => tendsto_setIntegral_mul_of_tendsto_eLpNorm hU hp
      (fun i => (hn i).1) hu hconv_u hψ hc hs) (fun ψ hψ hc hs v => ?_)
  refine tendsto_setIntegral_mul_of_tendsto_eLpNorm hU hp (f := fun i x => gn i x v)
    (F := fun x => g x v) (fun i => ?_) ?_ ?_ hψ hc hs
  · exact (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp (hn i).2.1
  · exact (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hg
  · have hmeas : ∀ i, AEStronglyMeasurable (fun x => gn i x v - g x v) (μ.restrict U) := fun i =>
      (((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp (hn i).2.1).aestronglyMeasurable
        |>.sub ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
          hg).aestronglyMeasurable)
    have hup := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖v‖) hconv_g
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun i => bot_le) fun i => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas i) (ae_of_all _ fun x => ?_) p
    have := (gn i x - g x).le_opNorm v
    rw [mul_comm] at this
    exact this

/-- **Weak closedness of the graph.** If `uₙ ⇀ u` and `gₙ ⇀ g` weakly in `L^p(U)` (tested against
every `L^{p'}(U)` function, `p'` the conjugate exponent) and `gₙ` is the weak derivative of
`uₙ`, then `g` is the weak derivative of `u`. Only the pairings against test functions
with compact support are used. -/
theorem HasWeakDerivOn.of_weak_lp {ι : Type*} {l : Filter ι} [NeBot l] {p : ℝ≥0∞}
    {un : ι → E → ℝ} {gn : ι → E → E →L[ℝ] ℝ} (hn : ∀ i, HasWeakDerivOn μ U (un i) (gn i))
    (hu : LocallyIntegrableOn u U μ) (hg : LocallyIntegrableOn g U μ)
    (hconv_u : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict U) →
      Tendsto (fun i => ∫ x in U, un i x * ψ x ∂μ) l (𝓝 (∫ x in U, u x * ψ x ∂μ)))
    (hconv_g : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict U) → ∀ v : E,
      Tendsto (fun i => ∫ x in U, gn i x v * ψ x ∂μ) l (𝓝 (∫ x in U, g x v * ψ x ∂μ))) :
    HasWeakDerivOn μ U u g :=
  HasWeakDerivOn.of_tendsto_pairing hn hu hg
    (fun ψ hψ hc _ => hconv_u ψ (hψ.memLp_of_hasCompactSupport hc))
    (fun ψ hψ hc _ v => hconv_g ψ (hψ.memLp_of_hasCompactSupport hc) v)

/-- If `fᵢ → f` in `L^p` and each `fᵢ ∈ L^p`, then `f ∈ L^p`. -/
theorem memLp_of_tendsto_eLpNorm {α : Type*} [NormedAddCommGroup α] {ι : Type*} {l : Filter ι}
    [NeBot l] {ν : Measure E} {p : ℝ≥0∞} {f : E → α} {fn : ι → E → α}
    (hn : ∀ i, MemLp (fn i) p ν)
    (hconv : Tendsto (fun i => eLpNorm (fn i - f) p ν) l (𝓝 0)) : MemLp f p ν := by
  obtain ⟨i, hi⟩ := (hconv.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h : MemLp (fn i - f) p ν := hi
  simpa using (hn i).sub h

/-- **`W^{1,p}(U)` is closed**: a limit of `W^{1,p}(U)` functions, in the norm of
`L^p(U) × L^p(U; E*)`, `1 ≤ p ≤ ∞`, lies in `W^{1,p}(U)`, with the limit of the derivatives as
its weak derivative. -/
theorem MemW1pOn.of_tendsto_eLpNorm (hU : IsOpen U) {ι : Type*} {l : Filter ι} [NeBot l]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {un : ι → E → ℝ} {gn : ι → E → E →L[ℝ] ℝ}
    (hn : ∀ i, MemW1pOn μ U p (un i) (gn i))
    (hconv_u : Tendsto (fun i => eLpNorm (un i - u) p (μ.restrict U)) l (𝓝 0))
    (hconv_g : Tendsto (fun i => eLpNorm (gn i - g) p (μ.restrict U)) l (𝓝 0)) :
    MemW1pOn μ U p u g := by
  have h1 := memLp_of_tendsto_eLpNorm (fun i => (hn i).1) hconv_u
  have h2 := memLp_of_tendsto_eLpNorm (fun i => (hn i).2.1) hconv_g
  exact ⟨h1, h2, HasWeakDerivOn.of_tendsto_eLpNorm hU hp (fun i => (hn i).2.2)
    (locallyIntegrableOn_of_memLp h1 hp) (locallyIntegrableOn_of_memLp h2 hp) hconv_u hconv_g⟩

/-- **Weak closedness of `W^{1,p}(U)`**: a weak limit in `L^p(U) × L^p(U; E*)` of elements of
`W^{1,p}(U)`, `1 ≤ p`, is in `W^{1,p}(U)` provided the limit is in `L^p`. -/
theorem MemW1pOn.of_weak_lp {ι : Type*} {l : Filter ι} [NeBot l] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {un : ι → E → ℝ} {gn : ι → E → E →L[ℝ] ℝ} (hn : ∀ i, MemW1pOn μ U p (un i) (gn i))
    (hu : MemLp u p (μ.restrict U)) (hg : MemLp g p (μ.restrict U))
    (hconv_u : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict U) →
      Tendsto (fun i => ∫ x in U, un i x * ψ x ∂μ) l (𝓝 (∫ x in U, u x * ψ x ∂μ)))
    (hconv_g : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict U) → ∀ v : E,
      Tendsto (fun i => ∫ x in U, gn i x v * ψ x ∂μ) l (𝓝 (∫ x in U, g x v * ψ x ∂μ))) :
    MemW1pOn μ U p u g :=
  ⟨hu, hg, HasWeakDerivOn.of_weak_lp (fun i => (hn i).2.2) (locallyIntegrableOn_of_memLp hu hp)
    (locallyIntegrableOn_of_memLp hg hp) hconv_u hconv_g⟩

end

end AnalysisBase.Sobolev.OpenWeak
