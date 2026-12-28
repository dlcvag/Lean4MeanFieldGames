/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexTraceOperator
import AnalysisBase.Sobolev.OpenWeakChainRule
import AnalysisBase.Sobolev.OpenWeakMax

/-!
# Order properties of the trace

The trace of `W^{1,1}(Ω)` functions on a bounded convex `C²` domain is positive and monotone:

* `trace_nonneg`: `u ≥ 0` almost everywhere on `Ω` implies `trace u ≥ 0` `σ`-almost everywhere.
* `trace_mono`: `u ≤ w` almost everywhere on `Ω` implies `trace u ≤ trace w` `σ`-almost everywhere.

The proof avoids a strip-average formula for the trace. For `η > 0` let
`F_η(s) = (√(s² + η²) + s) / 2 ≥ 0` and `G_η(s) = (√(s² + η²) - s) / 2`, so `F_η = id + G_η`.
The trace of `F_η ∘ u` is nonnegative: it is the `L¹(σ)` limit of the restrictions of the `C¹`
nonnegative functions `F_η ∘ φₙ`, `φₙ` a `C¹` approximating sequence of `u`
(`exists_isC1Approx_comp`). By linearity `trace u = trace (F_η ∘ u) - trace (G_η ∘ u)`, and for
`u ≥ 0` the functions `G_{1/(m+1)} ∘ u` tend to `0` in `W^{1,1}(Ω)` (`tendsto_smoothNeg_w11`:
`0 ≤ G_η ≤ η / 2` on `[0, ∞)`, and `G_η'(u) ∇u → 0` almost everywhere since `∇u = 0` almost
everywhere on `{u = 0}`), hence their traces tend to `0` in `L¹(σ)` by the trace bound.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

/-- The smooth positive part `(√(s² + η²) + s) / 2`. -/
def smoothPos (η s : ℝ) : ℝ := (smoothAbs η s + s) / 2

/-- The smooth negative part `(√(s² + η²) - s) / 2`; `smoothPos η = id + smoothNeg η`. -/
def smoothNeg (η s : ℝ) : ℝ := (smoothAbs η s - s) / 2

theorem smoothPos_nonneg (η s : ℝ) : 0 ≤ smoothPos η s := by
  unfold smoothPos
  nlinarith [abs_le_smoothAbs η s, neg_abs_le s]

theorem smoothPos_eq (η s : ℝ) : smoothPos η s = s + smoothNeg η s := by
  unfold smoothPos smoothNeg; ring

theorem smoothNeg_nonneg {η s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothNeg η s := by
  unfold smoothNeg
  have := abs_le_smoothAbs η s
  rw [abs_of_nonneg hs] at this
  linarith

theorem smoothNeg_le {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) : smoothNeg η s ≤ η / 2 := by
  unfold smoothNeg
  have := smoothAbs_le hη s
  rw [abs_of_nonneg hs] at this
  linarith

theorem hasDerivAt_smoothPos {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (smoothPos η) ((s / smoothAbs η s + 1) / 2) s :=
  ((hasDerivAt_smoothAbs hη s).add (hasDerivAt_id' s)).div_const 2

theorem hasDerivAt_smoothNeg {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (smoothNeg η) ((s / smoothAbs η s - 1) / 2) s :=
  ((hasDerivAt_smoothAbs hη s).sub (hasDerivAt_id' s)).div_const 2

theorem contDiff_smoothPos {η : ℝ} (hη : 0 < η) : ContDiff ℝ 1 (smoothPos η) := by
  unfold smoothPos
  exact ((contDiff_smoothAbs hη).add contDiff_id).div_const 2

theorem contDiff_smoothNeg {η : ℝ} (hη : 0 < η) : ContDiff ℝ 1 (smoothNeg η) := by
  unfold smoothNeg
  exact ((contDiff_smoothAbs hη).sub contDiff_id).div_const 2

theorem abs_deriv_smoothPos_le {η : ℝ} (hη : 0 < η) (s : ℝ) : |deriv (smoothPos η) s| ≤ 1 := by
  rw [(hasDerivAt_smoothPos hη s).deriv]
  have := abs_div_smoothAbs_le hη s
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem abs_deriv_smoothNeg_le {η : ℝ} (hη : 0 < η) (s : ℝ) : |deriv (smoothNeg η) s| ≤ 1 := by
  rw [(hasDerivAt_smoothNeg hη s).deriv]
  have := abs_div_smoothAbs_le hη s
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem deriv_smoothPos_eq {η : ℝ} (hη : 0 < η) (s : ℝ) :
    deriv (smoothPos η) s = 1 + deriv (smoothNeg η) s := by
  rw [(hasDerivAt_smoothPos hη s).deriv, (hasDerivAt_smoothNeg hη s).deriv]
  ring

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E} {u w : E → ℝ} {g k : E → E →L[ℝ] ℝ}

/-- **Composition with a `C¹` function of derivative at most `1`** preserves `W^{1,1}(Ω)` on a set
of finite measure. -/
theorem memW1pOn_comp_one {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hM : ∀ t, |deriv F t| ≤ 1)
    (hΩ : IsOpen Ω) (hfin : μ Ω < ⊤) (hu : MemW1pOn μ Ω 1 u g) :
    MemW1pOn μ Ω 1 (fun x => F (u x)) (fun x => deriv F (u x) • g x) := by
  have hFc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hfin⟩
  have hint : Integrable u (μ.restrict Ω) := memLp_one_iff_integrable.1 hu.1
  refine ⟨?_, ?_, hu.2.2.comp_contDiff hΩ hF hM⟩
  · rw [memLp_one_iff_integrable]
    refine Integrable.mono' (g := fun x => |F 0| + ‖u x‖) ((integrable_const _).add hint.norm)
      (hF.continuous.comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have h1 := abs_sub_le_of_abs_deriv_le hF hM (u x) 0
    simp only [sub_zero, one_mul] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |F (u x)| ≤ |F 0| + |F (u x) - F 0| := by
      calc |F (u x)| = |F 0 + (F (u x) - F 0)| := by ring_nf
        _ ≤ |F 0| + |F (u x) - F 0| := abs_add_le _ _
    linarith
  · refine hu.2.1.mono ((hFc.comp_aestronglyMeasurable hint.aestronglyMeasurable).smul
      hu.2.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |deriv F (u x)| * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      _ = ‖g x‖ := one_mul _

/-- **Approximating sequences are carried through composition.** If `φₙ` is a `C¹` approximating
sequence of `(u, g)` in `W^{1,1}(Ω)` and `F` is `C¹` with `|F'| ≤ 1`, a subsequence of `F ∘ φₙ` is a
`C¹` approximating sequence of `(F ∘ u, F'(u) g)`. -/
theorem exists_isC1Approx_comp {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hM : ∀ t, |deriv F t| ≤ 1)
    (hu : MemW1pOn μ Ω 1 u g) {φ : ℕ → E → ℝ} (hφ : IsC1Approx μ Ω u g φ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ IsC1Approx μ Ω (fun x => F (u x))
      (fun x => deriv F (u x) • g x) (fun n x => F (φ (ns n) x)) := by
  set ν : Measure E := μ.restrict Ω with hν
  have hFc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hint : Integrable u ν := memLp_one_iff_integrable.1 hu.1
  have hmeasure : TendstoInMeasure ν (fun n x => φ n x) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hφ.tendsto_fun
  obtain ⟨ns, hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hφc : ∀ n, Continuous (φ n) := fun n => (hφ.contDiff n).continuous
  have hdφc : ∀ n, Continuous fun x => fderiv ℝ (φ n) x := fun n =>
    (hφ.contDiff n).continuous_fderiv (by simp)
  refine ⟨ns, hns, ⟨fun n => hF.comp (hφ.contDiff _), ?_, ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hφ.tendsto_fun.comp hns.tendsto_atTop) (fun _ => bot_le) fun n => ?_
    refine eLpNorm_mono (((hF.continuous.comp (hφc _)).aestronglyMeasurable).sub
      (hF.continuous.comp_aestronglyMeasurable hint.aestronglyMeasurable)) fun x => ?_
    have := abs_sub_le_of_abs_deriv_le hF hM (φ (ns n) x) (u x)
    simpa [Real.norm_eq_abs] using this
  · have hgint : Integrable g ν := memLp_one_iff_integrable.1 hu.2.1
    set c : ℕ → E → ℝ := fun n x => |deriv F (φ (ns n) x) - deriv F (u x)| with hc
    have hc_meas : ∀ n, AEStronglyMeasurable (c n) ν := fun n =>
      continuous_abs.comp_aestronglyMeasurable
        (((hFc.comp (hφc _)).aestronglyMeasurable).sub
          (hFc.comp_aestronglyMeasurable hint.aestronglyMeasurable))
    have hc_bd : ∀ n, ∀ᵐ x ∂ν, |c n x| ≤ 2 := fun n => ae_of_all _ fun x => by
      simp only [hc, abs_abs]
      calc |deriv F (φ (ns n) x) - deriv F (u x)|
          ≤ |deriv F (φ (ns n) x)| + |deriv F (u x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hM _) (hM _)
        _ = 2 := by norm_num
    have hc_lim : ∀ᵐ x ∂ν, Tendsto (fun n => c n x) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have h1 : Tendsto (fun n => deriv F (φ (ns n) x)) atTop (𝓝 (deriv F (u x))) :=
        (hFc.tendsto (u x)).comp hx
      have := (h1.sub_const (deriv F (u x))).abs
      simpa [hc] using this
    have hdom := tendsto_eLpNorm_one_mul_of_ae_tendsto (ν := ν) (G := fun x => ‖g x‖)
      hgint.norm hc_meas hc_bd hc_lim
    have hsum := (hφ.tendsto_deriv.comp hns.tendsto_atTop).add hdom
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) fun n => ?_
    have hD : ∀ x, fderiv ℝ (fun y => F (φ (ns n) y)) x =
        deriv F (φ (ns n) x) • fderiv ℝ (φ (ns n)) x := by
      intro x
      exact (((hF.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt x
        (((hφ.contDiff _).differentiable (by simp)) x).hasFDerivAt).fderiv
    have e : (fun x => fderiv ℝ (fun y => F (φ (ns n) y)) x - deriv F (u x) • g x) =
        (fun x => deriv F (φ (ns n) x) • (fderiv ℝ (φ (ns n)) x - g x)) +
          (fun x => (deriv F (φ (ns n) x) - deriv F (u x)) • g x) := by
      funext x
      simp only [hD, Pi.add_apply, smul_sub, sub_smul]
      abel
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono ((hFc.comp (hφc _)).aestronglyMeasurable.smul
        ((hdφc _).aestronglyMeasurable.sub hu.2.1.aestronglyMeasurable)) fun x => ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |deriv F (φ (ns n) x)| * ‖fderiv ℝ (φ (ns n)) x - g x‖
          ≤ 1 * ‖fderiv ℝ (φ (ns n)) x - g x‖ :=
            mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
        _ = ‖fderiv ℝ (φ (ns n)) x - g x‖ := one_mul _
    · refine eLpNorm_mono ((((hFc.comp (hφc _)).aestronglyMeasurable).sub
        (hFc.comp_aestronglyMeasurable hint.aestronglyMeasurable)).smul
          hu.2.1.aestronglyMeasurable) fun x => ?_
      rw [norm_smul, Real.norm_eq_abs]
      simp [hc, abs_abs]

/-- **The trace of a composition with a nonnegative function is nonnegative.** If `F ≥ 0` is `C¹`
with `|F'| ≤ 1` then `trace (F ∘ u) ≥ 0` `σ`-almost everywhere. -/
theorem trace_comp_nonneg (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hM : ∀ t, |deriv F t| ≤ 1)
    (hF0 : ∀ s, 0 ≤ F s) (hu : MemW1pOn μ Ω 1 u g) :
    ∀ᵐ x ∂(collarSurfaceMeasure Ω μ),
      0 ≤ trace μ Ω (fun x => F (u x)) (fun x => deriv F (u x) • g x) x := by
  obtain ⟨φ, hφ⟩ := exists_isC1Approx hconv h.isOpen_domain hbdd hu
  obtain ⟨ns, hns, hap⟩ := exists_isC1Approx_comp hF hM hu hφ
  have hv := memW1pOn_comp_one hF hM h.isOpen_domain hbdd.measure_lt_top hu
  have ht := tendsto_trace h hconv hbdd hne hv hap
  have hmeas : TendstoInMeasure (collarSurfaceMeasure Ω μ) (fun n x => F (φ (ns n) x)) atTop
      (trace μ Ω (fun x => F (u x)) (fun x => deriv F (u x) • g x)) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht
  obtain ⟨ms, hms, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  exact ge_of_tendsto' hx fun k => hF0 _

/-- **`G_η ∘ u → 0` in `W^{1,1}(Ω)` for `u ≥ 0`**, along `η = 1 / (m + 1)`. -/
theorem tendsto_smoothNeg_w11 (hΩ : IsOpen Ω) (hfin : μ Ω < ⊤) (hu : MemW1pOn μ Ω 1 u g)
    (hu0 : ∀ᵐ x ∂(μ.restrict Ω), 0 ≤ u x) :
    Tendsto (fun m : ℕ =>
      eLpNorm (fun x => smoothNeg (1 / ((m : ℝ) + 1)) (u x)) 1 (μ.restrict Ω) +
      eLpNorm (fun x => deriv (smoothNeg (1 / ((m : ℝ) + 1))) (u x) • g x) 1 (μ.restrict Ω))
      atTop (𝓝 0) := by
  set ν : Measure E := μ.restrict Ω with hν
  have : IsFiniteMeasure ν := ⟨by simpa [hν] using hfin⟩
  have hint : Integrable u ν := memLp_one_iff_integrable.1 hu.1
  have hgint : Integrable g ν := memLp_one_iff_integrable.1 hu.2.1
  set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hη
  have hηpos : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun m => eLpNorm (fun x => smoothNeg (η m) (u x)) 1 ν) atTop (𝓝 0) := by
    have hb : ∀ m, eLpNorm (fun x => smoothNeg (η m) (u x)) 1 ν ≤
        ν univ ^ ((1 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (η m / 2) := by
      intro m
      refine eLpNorm_le_of_ae_bound
        ((contDiff_smoothNeg (hηpos m)).continuous.comp_aestronglyMeasurable
          hint.aestronglyMeasurable) ?_
      filter_upwards [hu0] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothNeg_nonneg hx)]
      exact smoothNeg_le (hηpos m).le hx
    have hlim : Tendsto (fun m => ν univ ^ ((1 : ℝ≥0∞).toReal)⁻¹ *
        ENNReal.ofReal (η m / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ENNReal.ofReal (η m / 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hη0.div_const 2)
        simpa using this
      have := ENNReal.Tendsto.const_mul (a := ν univ ^ ((1 : ℝ≥0∞).toReal)⁻¹) h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top _ _)))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hb
  have hb : Tendsto (fun m => eLpNorm (fun x => deriv (smoothNeg (η m)) (u x) • g x) 1 ν)
      atTop (𝓝 0) := by
    have hae0 : ∀ᵐ x ∂ν, u x = 0 → g x = 0 := by
      have := hu.2.2.ae_eq_zero_of_eq_const hΩ 0
      rw [hν, ae_restrict_iff' hΩ.measurableSet]
      filter_upwards [this] with x hx hxΩ using hx hxΩ
    have hmeasF : ∀ m, AEStronglyMeasurable (fun x => deriv (smoothNeg (η m)) (u x) • g x) ν :=
      fun m => (((contDiff_smoothNeg (hηpos m)).continuous_deriv le_rfl).comp_aestronglyMeasurable
        hint.aestronglyMeasurable).smul hgint.aestronglyMeasurable
    have e : ∀ m, eLpNorm (fun x => deriv (smoothNeg (η m)) (u x) • g x) 1 ν =
        ∫⁻ x, ‖deriv (smoothNeg (η m)) (u x) • g x‖ₑ ∂ν := fun m =>
      eLpNorm_one_eq_lintegral_enorm (hmeasF m)
    simp_rw [e]
    have := tendsto_lintegral_of_dominated_convergence' (μ := ν)
      (F := fun m x => ‖deriv (smoothNeg (η m)) (u x) • g x‖ₑ) (f := fun _ => (0 : ℝ≥0∞))
      (bound := fun x => ‖g x‖ₑ) (fun m => (hmeasF m).enorm)
      (fun m => ae_of_all _ fun x => by
        beta_reduce
        rw [enorm_smul]
        have h1 : ‖deriv (smoothNeg (η m)) (u x)‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.2 (abs_deriv_smoothNeg_le (hηpos m) _)
        calc ‖deriv (smoothNeg (η m)) (u x)‖ₑ * ‖g x‖ₑ ≤ 1 * ‖g x‖ₑ := mul_le_mul' h1 le_rfl
          _ = ‖g x‖ₑ := one_mul _)
      hgint.hasFiniteIntegral.ne
      (by
        filter_upwards [hu0, hae0] with x hx0 hxg
        rcases hx0.eq_or_lt with h0 | hpos
        · have : g x = 0 := hxg h0.symm
          simp [this]
        · have h1 : Tendsto (fun m => smoothAbs (η m) (u x)) atTop (𝓝 (u x)) := by
            have h2 : Tendsto (fun m => (u x) ^ 2 + (η m) ^ 2) atTop
                (𝓝 ((u x) ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hη0.pow 2)
            have h3 := (Real.continuous_sqrt.tendsto _).comp h2
            have e0 : Real.sqrt ((u x) ^ 2 + 0 ^ 2) = u x := by
              simp [Real.sqrt_sq hx0]
            rw [e0] at h3
            exact h3
          have h4 : Tendsto (fun m => (u x / smoothAbs (η m) (u x) - 1) / 2) atTop
              (𝓝 ((u x / u x - 1) / 2)) :=
            ((tendsto_const_nhds.div h1 hpos.ne').sub_const 1).div_const 2
          rw [div_self hpos.ne', sub_self, zero_div] at h4
          have hderiv : ∀ m, deriv (smoothNeg (η m)) (u x) =
              (u x / smoothAbs (η m) (u x) - 1) / 2 := fun m =>
            (hasDerivAt_smoothNeg (hηpos m) _).deriv
          simp_rw [hderiv]
          have h5 := (continuous_enorm.tendsto (0 • g x)).comp (h4.smul_const (g x))
          simpa [Function.comp_def] using h5)
    simpa using this
  have := ha.add hb
  rwa [add_zero] at this

/-- **Positivity of the trace.** If `u ∈ W^{1,1}(Ω)` and `u ≥ 0` almost everywhere on `Ω`, then
its trace is nonnegative `σ`-almost everywhere. -/
theorem trace_nonneg (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) (hu0 : ∀ᵐ x ∂(μ.restrict Ω), 0 ≤ u x) :
    ∀ᵐ x ∂(collarSurfaceMeasure Ω μ), 0 ≤ trace μ Ω u g x := by
  have hΩ := h.isOpen_domain
  have hfin : μ Ω < ⊤ := hbdd.measure_lt_top
  set σ := collarSurfaceMeasure Ω μ with hσ
  set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hη
  have hηpos : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
  have hw : ∀ m, MemW1pOn μ Ω 1 (fun x => smoothNeg (η m) (u x))
      (fun x => deriv (smoothNeg (η m)) (u x) • g x) := fun m =>
    memW1pOn_comp_one (contDiff_smoothNeg (hηpos m)) (abs_deriv_smoothNeg_le (hηpos m)) hΩ hfin hu
  have hid : ∀ m, trace μ Ω (fun x => smoothPos (η m) (u x))
      (fun x => deriv (smoothPos (η m)) (u x) • g x) =ᵐ[σ]
      trace μ Ω u g + trace μ Ω (fun x => smoothNeg (η m) (u x))
        (fun x => deriv (smoothNeg (η m)) (u x) • g x) := by
    intro m
    have := trace_add h hconv hbdd hne hu (hw m)
    have e1 : (u + fun x => smoothNeg (η m) (u x)) = fun x => smoothPos (η m) (u x) := by
      funext x; simp only [Pi.add_apply, smoothPos_eq]
    have e2 : (g + fun x => deriv (smoothNeg (η m)) (u x) • g x) =
        fun x => deriv (smoothPos (η m)) (u x) • g x := by
      funext x
      simp only [Pi.add_apply, deriv_smoothPos_eq (hηpos m), add_smul, one_smul]
    rw [e1, e2] at this
    exact this
  have hpos : ∀ m, ∀ᵐ x ∂σ, 0 ≤ trace μ Ω (fun x => smoothPos (η m) (u x))
      (fun x => deriv (smoothPos (η m)) (u x) • g x) x := fun m =>
    trace_comp_nonneg h hconv hbdd hne (contDiff_smoothPos (hηpos m))
      (abs_deriv_smoothPos_le (hηpos m)) (smoothPos_nonneg _) hu
  obtain ⟨C, hCtop, hC⟩ := exists_eLpNorm_trace_le_of_memW1pOn (μ := μ) h hconv hbdd hne
  have hsmall : Tendsto (fun m => eLpNorm (trace μ Ω (fun x => smoothNeg (η m) (u x))
      (fun x => deriv (smoothNeg (η m)) (u x) • g x)) 1 σ) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := C) (tendsto_smoothNeg_w11 hΩ hfin hu hu0)
      (Or.inr hCtop)
    rw [mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun m => hC _ _ (hw m)
  have hmeas : TendstoInMeasure σ (fun m x => trace μ Ω (fun x => smoothNeg (η m) (u x))
      (fun x => deriv (smoothNeg (η m)) (u x) • g x) x) atTop (0 : E → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    refine hsmall.congr fun m => ?_
    simp
  obtain ⟨ms, hms, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂σ, ∀ m, 0 ≤ trace μ Ω u g x + trace μ Ω (fun x => smoothNeg (η m) (u x))
      (fun x => deriv (smoothNeg (η m)) (u x) • g x) x := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hid m, hpos m] with x h1 h2
    rw [← Pi.add_apply, ← h1]
    exact h2
  filter_upwards [hall, hae] with x h1 h2
  have := ge_of_tendsto' (tendsto_const_nhds.add h2) fun i => h1 (ms i)
  simpa using this

/-- **Monotonicity of the trace.** If `u ≤ w` almost everywhere on `Ω`, then
`trace u ≤ trace w` `σ`-almost everywhere. -/
theorem trace_mono (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hu : MemW1pOn μ Ω 1 u g) (hw : MemW1pOn μ Ω 1 w k)
    (huw : ∀ᵐ x ∂(μ.restrict Ω), u x ≤ w x) :
    ∀ᵐ x ∂(collarSurfaceMeasure Ω μ), trace μ Ω u g x ≤ trace μ Ω w k x := by
  have hd : MemW1pOn μ Ω 1 (w + (-1 : ℝ) • u) (k + (-1 : ℝ) • g) :=
    hw.add h.isOpen_domain (hu.smul (-1))
  have h0 : ∀ᵐ x ∂(μ.restrict Ω), 0 ≤ (w + (-1 : ℝ) • u) x := by
    filter_upwards [huw] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have h1 := trace_nonneg h hconv hbdd hne hd h0
  have h2 := trace_add h hconv hbdd hne hw (hu.smul (-1))
  have h3 := trace_smul h hconv hbdd hne hu (-1)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx2] at hx1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx3
  rw [hx3] at hx1
  linarith

end Trace

end

end AnalysisBase.Sobolev.OpenWeak
