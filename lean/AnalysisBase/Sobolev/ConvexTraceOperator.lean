/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.ConvexTrace
import AnalysisBase.Sobolev.ConvexDensity

/-!
# The boundary trace of `W^{1,1}` functions on a convex `C²` domain

Let `Ω` be a nonempty bounded convex domain with a `C²` collar, `μ` an additive Haar measure and
`σ = collarSurfaceMeasure Ω μ`.  For `u ∈ W^{1,1}(Ω)` with weak derivative `g`
(`MemW1pOn μ Ω 1 u g`), the trace is the `L¹(σ)` limit of `φₙ|_{∂Ω}` for any sequence of `C¹`
functions `φₙ → u`, `Dφₙ → g` in `L¹(Ω)`.

* `IsC1Approx μ Ω u g φ`: `φ : ℕ → E → ℝ` is a `C¹` approximating sequence of `(u, g)`.
* `IsW1Trace μ Ω u g τ`: `τ ∈ L¹(σ)` is the limit in `L¹(σ)` of every approximating sequence.
* `exists_isW1Trace`, `IsW1Trace.ae_eq`: existence and uniqueness (`σ`-a.e.).
* `trace μ Ω u g`: the trace, with the spec lemma `isW1Trace_trace`.
* `trace_add`, `trace_smul`: linearity (`σ`-a.e.).
* `eLpNorm_trace_le`: the bound `‖tr u‖_{L¹(σ)} ≤ C (‖u‖_{L¹(Ω)} + ‖g‖_{L¹(Ω)})`.
* `trace_ae_eq_of_contDiff`: the trace of the restriction of a `C¹` function is its restriction.
-/

open MeasureTheory Set Filter Topology Metric

open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E} {u w : E → ℝ} {g k : E → E →L[ℝ] ℝ}

/-- **The trace inequality in `eLpNorm` form.** -/
theorem exists_eLpNorm_trace_le (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
      eLpNorm φ 1 (collarSurfaceMeasure Ω μ) ≤
        C * (eLpNorm φ 1 (μ.restrict Ω) + eLpNorm (fun x => fderiv ℝ φ x) 1 (μ.restrict Ω)) := by
  obtain ⟨C0, hC0, hC⟩ := exists_trace_constant (μ := μ) h hconv hbdd hne
  refine ⟨ENNReal.ofReal C0, ENNReal.ofReal_ne_top, fun φ hφ => ?_⟩
  have i1 : Integrable φ (collarSurfaceMeasure Ω μ) :=
    integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd hφ.continuous
  have i2 : Integrable φ (μ.restrict Ω) := integrableOn_of_continuous hbdd hφ.continuous
  have i3 : Integrable (fun x => fderiv ℝ φ x) (μ.restrict Ω) :=
    ((hφ.continuous_fderiv one_ne_zero).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have key := hC φ hφ
  have a0 : 0 ≤ ∫ x in Ω, |φ x| ∂μ := setIntegral_nonneg h.isOpen_domain.measurableSet
    fun x _ => abs_nonneg _
  have b0 : 0 ≤ ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ := setIntegral_nonneg h.isOpen_domain.measurableSet
    fun x _ => norm_nonneg _
  rw [eLpNorm_one_eq_lintegral_enorm i1.1, eLpNorm_one_eq_lintegral_enorm i2.1,
    eLpNorm_one_eq_lintegral_enorm i3.1, ← ofReal_integral_norm_eq_lintegral_enorm i1,
    ← ofReal_integral_norm_eq_lintegral_enorm i2, ← ofReal_integral_norm_eq_lintegral_enorm i3]
  simp only [Real.norm_eq_abs]
  calc ENNReal.ofReal (∫ x, |φ x| ∂(collarSurfaceMeasure Ω μ))
      ≤ ENNReal.ofReal (C0 * (∫ x in Ω, |φ x| ∂μ + ∫ x in Ω, ‖fderiv ℝ φ x‖ ∂μ)) :=
        ENNReal.ofReal_le_ofReal key
    _ = _ := by rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_add a0 b0]

/-- Triangle inequality for `L¹` norms of differences, for functions with values in a normed
group. -/
theorem eLpNorm_one_sub_le_add {β : Type*} [NormedAddCommGroup β] {ν : Measure E}
    (a b d : E → β) :
    eLpNorm (fun x => a x - b x) 1 ν ≤
      eLpNorm (fun x => a x - d x) 1 ν + eLpNorm (fun x => d x - b x) 1 ν := by
  have h : (fun x => a x - b x) = (fun x => a x - d x) + (fun x => d x - b x) := by
    funext x; simp
  rw [h]
  exact eLpNorm_add_le le_rfl

/-- `φ : ℕ → E → ℝ` is a **`C¹` approximating sequence** of `(u, g)` in `W^{1,1}(Ω)`: each `φ n`
is `C¹` on `E`, `φ n → u` and `D (φ n) → g` in `L¹(Ω)`. -/
structure IsC1Approx (μ : Measure E) (Ω : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (φ : ℕ → E → ℝ) : Prop where
  contDiff : ∀ n, ContDiff ℝ 1 (φ n)
  tendsto_fun :
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 1 (μ.restrict Ω)) atTop (𝓝 0)
  tendsto_deriv :
    Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x - g x) 1 (μ.restrict Ω)) atTop (𝓝 0)

/-- The `W^{1,1}(Ω)` distance of a function `φ` from the pair `(u, g)`. -/
def w1Dist (μ : Measure E) (Ω : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) (φ : E → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => φ x - u x) 1 (μ.restrict Ω) +
    eLpNorm (fun x => fderiv ℝ φ x - g x) 1 (μ.restrict Ω)

theorem IsC1Approx.tendsto_w1Dist {φ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ) :
    Tendsto (fun n => w1Dist μ Ω u g (φ n)) atTop (𝓝 0) := by
  have := hφ.tendsto_fun.add hφ.tendsto_deriv
  rwa [add_zero] at this

/-- **Distance of two `C¹` functions on the boundary.** -/
theorem eLpNorm_sub_le_w1Dist (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E → ℝ) (g : E → E →L[ℝ] ℝ) (φ ψ : E → ℝ),
      ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      eLpNorm (fun x => φ x - ψ x) 1 (collarSurfaceMeasure Ω μ) ≤
        C * (w1Dist μ Ω u g φ + w1Dist μ Ω u g ψ) := by
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_trace_le (μ := μ) h hconv hbdd hne
  refine ⟨C, hC, fun u g φ ψ hφ hψ => ?_⟩
  have h1 := hCle (fun x => φ x - ψ x) (hφ.sub hψ)
  have hfd : (fun x => fderiv ℝ (fun y => φ y - ψ y) x) = fun x => fderiv ℝ φ x - fderiv ℝ ψ x := by
    funext x
    exact fderiv_sub (hφ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)
  rw [hfd] at h1
  refine h1.trans (mul_le_mul' le_rfl ?_)
  have e1 := eLpNorm_one_sub_le_add (ν := μ.restrict Ω) (fun x => φ x) (fun x => ψ x) u
  have e2 := eLpNorm_one_sub_le_add (ν := μ.restrict Ω) (fun x => fderiv ℝ φ x)
    (fun x => fderiv ℝ ψ x) g
  have e3 : eLpNorm (fun x => u x - ψ x) 1 (μ.restrict Ω) =
      eLpNorm (fun x => ψ x - u x) 1 (μ.restrict Ω) := by
    rw [← eLpNorm_neg]; congr 1; funext x; simp
  have e4 : eLpNorm (fun x => g x - fderiv ℝ ψ x) 1 (μ.restrict Ω) =
      eLpNorm (fun x => fderiv ℝ ψ x - g x) 1 (μ.restrict Ω) := by
    rw [← eLpNorm_neg]; congr 1; funext x; simp
  rw [e3] at e1
  rw [e4] at e2
  unfold w1Dist
  calc _ ≤ _ := add_le_add e1 e2
    _ = _ := by ring

/-- Symmetry of the `L¹` norm of a difference. -/
theorem eLpNorm_one_sub_comm {β : Type*} [NormedAddCommGroup β] {ν : Measure E} (a b : E → β) :
    eLpNorm (fun x => a x - b x) 1 ν = eLpNorm (fun x => b x - a x) 1 ν := by
  have : (fun x => b x - a x) = -(fun x => a x - b x) := by funext x; simp
  rw [this, eLpNorm_neg]

/-- `‖a‖ ≤ ‖a - d‖ + ‖d‖` in `L¹`. -/
theorem eLpNorm_one_le_add_sub {β : Type*} [NormedAddCommGroup β] {ν : Measure E}
    (a d : E → β) :
    eLpNorm a 1 ν ≤ eLpNorm (fun x => a x - d x) 1 ν + eLpNorm d 1 ν := by
  have : eLpNorm a 1 ν = eLpNorm ((fun x => a x - d x) + d) 1 ν := by
    congr 1; funext x; simp
  rw [this]
  exact eLpNorm_add_le le_rfl

/-- Two `L¹(ν)` limits of the same sequence agree a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_one {ν : Measure E} {a : ℕ → E → ℝ} {τ τ' : E → ℝ}
    (h1 : Tendsto (fun n => eLpNorm (fun x => a n x - τ x) 1 ν) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => a n x - τ' x) 1 ν) atTop (𝓝 0)) :
    τ =ᵐ[ν] τ' := by
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hle : eLpNorm (fun x => τ x - τ' x) 1 ν ≤ 0 := by
    refine ge_of_tendsto' hsum fun n => ?_
    refine (eLpNorm_one_sub_le_add (ν := ν) τ τ' (a n)).trans ?_
    rw [eLpNorm_one_sub_comm (a := τ) (b := a n)]
  have h0 : eLpNorm (fun x => τ x - τ' x) 1 ν = 0 := le_antisymm hle bot_le
  have := (eLpNorm_eq_zero_iff one_ne_zero).1 h0
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

/-- `τ` is **the trace** of `(u, g)` on the boundary of `Ω`: it is an `L¹(σ)` function which is the
`L¹(σ)`-limit of `φₙ` for every `C¹` approximating sequence `φ` of `(u, g)`. -/
def IsW1Trace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) (u : E → ℝ)
    (g : E → E →L[ℝ] ℝ) (τ : E → ℝ) : Prop :=
  MemLp τ 1 (collarSurfaceMeasure Ω μ) ∧
    ∀ φ : ℕ → E → ℝ, IsC1Approx μ Ω u g φ →
      Tendsto (fun n => eLpNorm (fun x => φ n x - τ x) 1 (collarSurfaceMeasure Ω μ))
        atTop (𝓝 0)

/-- A `W^{1,1}` function on a bounded convex open set has a `C¹` approximating sequence. -/
theorem exists_isC1Approx (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hu : MemW1pOn μ Ω 1 u g) : ∃ φ, IsC1Approx μ Ω u g φ := by
  obtain ⟨w, hw1, -, hw3, hw4⟩ := exists_contDiff_approx_of_convex hconv hΩ hbdd le_rfl
    ENNReal.one_ne_top hu
  exact ⟨w, ⟨fun n => (hw1 n).of_le (by exact_mod_cast le_top), hw3, hw4⟩⟩

/-- **Existence of the trace.** -/
theorem exists_isW1Trace (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) :
    ∃ τ, IsW1Trace μ Ω u g τ := by
  obtain ⟨C, hC, hCle⟩ := eLpNorm_sub_le_w1Dist (μ := μ) h hconv hbdd hne
  obtain ⟨w, hw⟩ := exists_isC1Approx hconv h.isOpen_domain hbdd hu
  set σ := collarSurfaceMeasure Ω μ with hσ
  have : IsFiniteMeasure σ := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  have hmem : ∀ n, MemLp (w n) 1 σ := fun n =>
    memLp_one_iff_integrable.2
      (integrable_collarSurfaceMeasure_of_continuous (μ := μ) h hbdd (hw.contDiff n).continuous)
  set f : ℕ → Lp ℝ 1 σ := fun n => (hmem n).toLp (w n) with hf
  have hdist : ∀ m n, edist (f m) (f n) ≤
      C * (w1Dist μ Ω u g (w m) + w1Dist μ Ω u g (w n)) := by
    intro m n
    rw [Lp.edist_def]
    calc eLpNorm (⇑(f m) - ⇑(f n)) 1 σ = eLpNorm (fun x => w m x - w n x) 1 σ :=
          eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
      _ ≤ _ := hCle u g _ _ (hw.contDiff m) (hw.contDiff n)
  have hcau : CauchySeq f := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 : Tendsto (fun mn : ℕ × ℕ =>
        C * (w1Dist μ Ω u g (w mn.1) + w1Dist μ Ω u g (w mn.2))) atTop (𝓝 0) := by
      have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
        tendsto_fst.mono_left Filter.prod_atTop_atTop_eq.ge
      have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
        tendsto_snd.mono_left Filter.prod_atTop_atTop_eq.ge
      have := (hw.tendsto_w1Dist.comp hfst).add (hw.tendsto_w1Dist.comp hsnd)
      have h2 := ENNReal.Tendsto.const_mul this (Or.inr hC)
      simpa using h2
    have h3 : Tendsto (fun mn : ℕ × ℕ => edist (f mn.1) (f mn.2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
        (fun mn => hdist _ _)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    refine this.congr fun mn => ?_
    simp [dist_edist]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hLw : Tendsto (fun n => eLpNorm (fun x => w n x - L x) 1 σ) atTop (𝓝 0) := by
    have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f L).1 hL
    refine this.congr fun n => ?_
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub (EventuallyEq.rfl))
  refine ⟨L, Lp.memLp L, fun φ hφ => ?_⟩
  have hb : Tendsto (fun n => eLpNorm (fun x => φ n x - w n x) 1 σ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C * (w1Dist μ Ω u g (φ n) + w1Dist μ Ω u g (w n))) atTop
        (𝓝 0) := by
      have := hφ.tendsto_w1Dist.add hw.tendsto_w1Dist
      have h2 := ENNReal.Tendsto.const_mul this (Or.inr hC)
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      (fun n => hCle u g _ _ (hφ.contDiff n) (hw.contDiff n))
  have hs := hb.add hLw
  rw [add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
    (fun n => eLpNorm_one_sub_le_add (ν := σ) (φ n) L (w n))

/-- **Uniqueness of the trace** (`σ`-a.e.). -/
theorem IsW1Trace.ae_eq {τ τ' : E → ℝ} (hτ : IsW1Trace μ Ω u g τ) (hτ' : IsW1Trace μ Ω u g τ')
    (hap : ∃ φ, IsC1Approx μ Ω u g φ) : τ =ᵐ[collarSurfaceMeasure Ω μ] τ' := by
  obtain ⟨φ, hφ⟩ := hap
  exact ae_eq_of_tendsto_eLpNorm_one (hτ.2 φ hφ) (hτ'.2 φ hφ)

open Classical in
/-- **The trace** of a `W^{1,1}(Ω)` function `u` with weak derivative `g` on the boundary of `Ω`,
as a function defined `σ`-a.e. (the spec is `isW1Trace_trace`). -/
def trace (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) (u : E → ℝ) (g : E → E →L[ℝ] ℝ) :
    E → ℝ :=
  if H : ∃ τ, IsW1Trace μ Ω u g τ then H.choose else 0

/-- **Spec of the trace.** -/
theorem isW1Trace_trace (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) :
    IsW1Trace μ Ω u g (trace μ Ω u g) := by
  have H := exists_isW1Trace h hconv hbdd hne hu
  unfold trace
  rw [dif_pos H]
  exact H.choose_spec

theorem trace_memLp (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) :
    MemLp (trace μ Ω u g) 1 (collarSurfaceMeasure Ω μ) :=
  (isW1Trace_trace h hconv hbdd hne hu).1

/-- The trace is the `L¹(σ)` limit of the restrictions of any `C¹` approximating sequence. -/
theorem tendsto_trace (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g)
    {φ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ) :
    Tendsto (fun n => eLpNorm (fun x => φ n x - trace μ Ω u g x) 1 (collarSurfaceMeasure Ω μ))
      atTop (𝓝 0) :=
  (isW1Trace_trace h hconv hbdd hne hu).2 φ hφ

/-- Any `τ` which is the `L¹(σ)` limit of one `C¹` approximating sequence is the trace. -/
theorem trace_ae_eq_of_tendsto (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g)
    {φ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ) {τ : E → ℝ}
    (hlim : Tendsto (fun n => eLpNorm (fun x => φ n x - τ x) 1 (collarSurfaceMeasure Ω μ))
      atTop (𝓝 0)) :
    trace μ Ω u g =ᵐ[collarSurfaceMeasure Ω μ] τ :=
  ae_eq_of_tendsto_eLpNorm_one (tendsto_trace h hconv hbdd hne hu hφ) hlim

/-- **The trace of the restriction of a `C¹` function is its restriction.** -/
theorem trace_ae_eq_of_contDiff (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hue : u =ᵐ[μ.restrict Ω] φ)
    (hge : g =ᵐ[μ.restrict Ω] fun x => fderiv ℝ φ x) :
    trace μ Ω u g =ᵐ[collarSurfaceMeasure Ω μ] φ := by
  have hap : IsC1Approx μ Ω u g (fun _ => φ) := by
    refine ⟨fun _ => hφ, ?_, ?_⟩
    · have : eLpNorm (fun x => φ x - u x) 1 (μ.restrict Ω) = 0 := by
        rw [eLpNorm_congr_ae (g := 0)]
        · simp
        · filter_upwards [hue] with x hx
          simp [hx]
      simp [this]
    · have : eLpNorm (fun x => fderiv ℝ φ x - g x) 1 (μ.restrict Ω) = 0 := by
        rw [eLpNorm_congr_ae (g := 0)]
        · simp
        · filter_upwards [hge] with x hx
          simp [hx]
      simp [this]
  refine trace_ae_eq_of_tendsto h hconv hbdd hne hu hap ?_
  simp only [sub_self]
  simp

/-- Approximating sequences add. -/
theorem IsC1Approx.add {φ ψ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ)
    (hψ : IsC1Approx μ Ω w k ψ) :
    IsC1Approx μ Ω (u + w) (g + k) (fun n x => φ n x + ψ n x) := by
  refine ⟨fun n => (hφ.contDiff n).add (hψ.contDiff n), ?_, ?_⟩
  · have hs := hφ.tendsto_fun.add hψ.tendsto_fun
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
      fun n => ?_
    have : (fun x => φ n x + ψ n x - (u + w) x) =
        (fun x => φ n x - u x) + (fun x => ψ n x - w x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [this]
    exact eLpNorm_add_le le_rfl
  · have hs := hφ.tendsto_deriv.add hψ.tendsto_deriv
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
      fun n => ?_
    have : (fun x => fderiv ℝ (fun y => φ n y + ψ n y) x - (g + k) x) =
        (fun x => fderiv ℝ (φ n) x - g x) + (fun x => fderiv ℝ (ψ n) x - k x) := by
      funext x
      rw [fderiv_fun_add ((hφ.contDiff n).differentiable one_ne_zero x)
        ((hψ.contDiff n).differentiable one_ne_zero x)]
      simp only [Pi.add_apply]; abel
    rw [this]
    exact eLpNorm_add_le le_rfl

/-- Approximating sequences scale. -/
theorem IsC1Approx.smul (c : ℝ) {φ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ) :
    IsC1Approx μ Ω (c • u) (c • g) (fun n x => c * φ n x) := by
  refine ⟨fun n => contDiff_const.mul (hφ.contDiff n), ?_, ?_⟩
  · have e : ∀ n, eLpNorm (fun x => c * φ n x - (c • u) x) 1 (μ.restrict Ω) =
        ‖c‖ₑ * eLpNorm (fun x => φ n x - u x) 1 (μ.restrict Ω) := fun n => by
      rw [← eLpNorm_const_smul]
      congr 1; funext x; simp [mul_sub]
    simp_rw [e]
    simpa using ENNReal.Tendsto.const_mul hφ.tendsto_fun (Or.inr enorm_ne_top)
  · have e : ∀ n, eLpNorm (fun x => fderiv ℝ (fun y => c * φ n y) x - (c • g) x) 1
        (μ.restrict Ω) = ‖c‖ₑ * eLpNorm (fun x => fderiv ℝ (φ n) x - g x) 1 (μ.restrict Ω) :=
      fun n => by
      rw [← eLpNorm_const_smul]
      congr 1; funext x
      rw [fderiv_const_mul ((hφ.contDiff n).differentiable one_ne_zero x)]
      simp [smul_sub]
    simp_rw [e]
    simpa using ENNReal.Tendsto.const_mul hφ.tendsto_deriv (Or.inr enorm_ne_top)

/-- **Additivity of the trace** (`σ`-a.e.). -/
theorem trace_add (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) (hw : MemW1pOn μ Ω 1 w k) :
    trace μ Ω (u + w) (g + k) =ᵐ[collarSurfaceMeasure Ω μ] trace μ Ω u g + trace μ Ω w k := by
  have hΩ := h.isOpen_domain
  obtain ⟨φ, hφ⟩ := exists_isC1Approx hconv hΩ hbdd hu
  obtain ⟨ψ, hψ⟩ := exists_isC1Approx hconv hΩ hbdd hw
  have hsum := hφ.add hψ
  have h1 := tendsto_trace h hconv hbdd hne hu hφ
  have h2 := tendsto_trace h hconv hbdd hne hw hψ
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine ae_eq_of_tendsto_eLpNorm_one (a := fun n x => φ n x + ψ n x)
    (tendsto_trace h hconv hbdd hne (hu.add hΩ hw) hsum) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun n => ?_
  have : (fun x => φ n x + ψ n x - (trace μ Ω u g + trace μ Ω w k) x) =
      (fun x => φ n x - trace μ Ω u g x) + (fun x => ψ n x - trace μ Ω w k x) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [this]
  exact eLpNorm_add_le le_rfl

/-- **Homogeneity of the trace** (`σ`-a.e.). -/
theorem trace_smul (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) (c : ℝ) :
    trace μ Ω (c • u) (c • g) =ᵐ[collarSurfaceMeasure Ω μ] c • trace μ Ω u g := by
  obtain ⟨φ, hφ⟩ := exists_isC1Approx hconv h.isOpen_domain hbdd hu
  have hs := hφ.smul c
  have h1 := tendsto_trace h hconv hbdd hne hu hφ
  refine ae_eq_of_tendsto_eLpNorm_one (a := fun n x => c * φ n x)
    (tendsto_trace h hconv hbdd hne (hu.smul c) hs) ?_
  have e : ∀ n, eLpNorm (fun x => c * φ n x - (c • trace μ Ω u g) x) 1
      (collarSurfaceMeasure Ω μ) =
      ‖c‖ₑ * eLpNorm (fun x => φ n x - trace μ Ω u g x) 1 (collarSurfaceMeasure Ω μ) :=
    fun n => by
    rw [← eLpNorm_const_smul]
    congr 1; funext x; simp [mul_sub]
  simp_rw [e]
  simpa using ENNReal.Tendsto.const_mul h1 (Or.inr enorm_ne_top)

/-- **Bound on the trace.**  `‖tr u‖_{L¹(σ)} ≤ C (‖u‖_{L¹(Ω)} + ‖g‖_{L¹(Ω)})` with `C` depending
only on `Ω` (and `μ`). -/
theorem exists_eLpNorm_trace_le_of_memW1pOn (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E → ℝ) (g : E → E →L[ℝ] ℝ), MemW1pOn μ Ω 1 u g →
      eLpNorm (trace μ Ω u g) 1 (collarSurfaceMeasure Ω μ) ≤
        C * (eLpNorm u 1 (μ.restrict Ω) + eLpNorm (fun x => g x) 1 (μ.restrict Ω)) := by
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_trace_le (μ := μ) h hconv hbdd hne
  refine ⟨C, hC, fun u g hu => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isC1Approx hconv h.isOpen_domain hbdd hu
  have h1 := tendsto_trace h hconv hbdd hne hu hφ
  have h2 : Tendsto (fun n => eLpNorm (fun x => φ n x - trace μ Ω u g x) 1
      (collarSurfaceMeasure Ω μ) +
      C * ((eLpNorm (fun x => φ n x - u x) 1 (μ.restrict Ω) + eLpNorm u 1 (μ.restrict Ω)) +
        (eLpNorm (fun x => fderiv ℝ (φ n) x - g x) 1 (μ.restrict Ω) +
          eLpNorm (fun x => g x) 1 (μ.restrict Ω)))) atTop
      (𝓝 (0 + C * ((0 + eLpNorm u 1 (μ.restrict Ω)) +
        (0 + eLpNorm (fun x => g x) 1 (μ.restrict Ω))))) := by
    refine h1.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hC))
    exact (hφ.tendsto_fun.add tendsto_const_nhds).add (hφ.tendsto_deriv.add tendsto_const_nhds)
  rw [zero_add, zero_add, zero_add] at h2
  refine ge_of_tendsto' h2 fun n => ?_
  have a1 := eLpNorm_one_le_add_sub (ν := collarSurfaceMeasure Ω μ) (trace μ Ω u g) (φ n)
  rw [eLpNorm_one_sub_comm (a := trace μ Ω u g) (b := φ n)] at a1
  refine a1.trans (add_le_add le_rfl ?_)
  refine (hCle _ (hφ.contDiff n)).trans (mul_le_mul' le_rfl ?_)
  exact add_le_add (eLpNorm_one_le_add_sub (φ n) u) (eLpNorm_one_le_add_sub _ g)

/-- A `W^{1,p}(Ω)` function on a set of finite measure, `1 ≤ p`, is in `W^{1,1}(Ω)`. -/
theorem MemW1pOn.one_of_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : μ Ω < ⊤) (hu : MemW1pOn μ Ω p u g) :
    MemW1pOn μ Ω 1 u g := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hfin⟩
  exact ⟨hu.1.mono_exponent hp, hu.2.1.mono_exponent hp, hu.2.2⟩

end

end AnalysisBase.Sobolev.OpenWeak
