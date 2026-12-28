/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DominatedSubsequence

/-!
# Two-exponent Nemytskii boundedness and continuity

This module proves boundedness and strong `L^s` continuity for two-argument Nemytskii
(superposition) operators `(P, M) ↦ (x ↦ F x (P x) (M x))` whose two arguments satisfy growth
bounds with distinct exponents `a, b > 0`. Boundedness holds for `1 ≤ s ≤ ∞`; the continuity
statements have `1 ≤ s < ∞`:

1. **Scalar unrestricted (`m : ℝ`):**
   * `AnalysisBase.Lp.memLp_nemytskii_mixed`: if `F : Ω → E → ℝ → ℝ` is Carathéodory and
     `|F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e. with `g ∈ L^s`, then `P ∈ L^{a s}` and
     `M ∈ L^{b s}` imply `x ↦ F x (P x) (M x)` belongs to `L^s`.
   * `AnalysisBase.Lp.tendsto_nemytskii_mixed`: under the same hypotheses with `s` finite,
     `1 ≤ a * s` and `1 ≤ b * s`, convergence `P n → P₀` in `L^{a s}` and `M n → M₀` in `L^{b s}`
     implies `F(·, P n, M n) → F(·, P₀, M₀)` in `L^s`, proved via
     `exists_subseq_ae_tendsto_dominated` and dominated convergence.
2. **Scalar nonnegative density (`0 ≤ m`):**
   * `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg` and
     `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg`, deduced by extending `F` via `max m 0`.
3. **Vector-valued (`F : Ω → E → ℝ → V`):**
   * `AnalysisBase.Lp.memLp_nemytskii_mixed_vec`, `AnalysisBase.Lp.tendsto_nemytskii_mixed_vec`,
     `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg_vec`, and
     `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec`.

None of the proofs require finiteness of `μ` or finite dimensionality of `E` or `V`, so the
theorems are stated on arbitrary measure spaces `(Ω, μ)` and normed groups `E`, `V`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace AnalysisBase.Lp

/-! ### Private Carathéodory and dominated-convergence helpers -/

private lemma aestronglyMeasurable_simpleFunc_nemytskii_vec
    {Ω X V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup V]
    {H : Ω → X → V} (hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)
    (s : SimpleFunc Ω X) :
    AEStronglyMeasurable (fun x => H x (s x)) μ := by
  classical
  have heq : (fun x => H x (s x)) =
      fun x => ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun y => H y v) x := by
    ext x
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro v _ hv
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hv) _
    · intro hmem
      exact (hmem (s.mem_range_self x)).elim
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum s.range fun v _ =>
    (hmeas v).indicator (s.measurableSet_fiber v)

private lemma aestronglyMeasurable_nemytskii_vec
    {Ω X V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace X] [NormedAddCommGroup V]
    {H : Ω → X → V} (hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (H x))
    {u : Ω → X} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => H x (u x)) μ := by
  let u' := hu.mk u
  have hu'_sm : StronglyMeasurable u' := hu.stronglyMeasurable_mk
  have h_approx_meas : ∀ n, AEStronglyMeasurable (fun x => H x (hu'_sm.approx n x)) μ :=
    fun n => aestronglyMeasurable_simpleFunc_nemytskii_vec hmeas (hu'_sm.approx n)
  have h_tendsto : ∀ᵐ x ∂μ,
      Tendsto (fun n => H x (hu'_sm.approx n x)) atTop (𝓝 (H x (u' x))) := by
    filter_upwards [hcont] with x hx
    exact (hx.tendsto (u' x)).comp (hu'_sm.tendsto_approx x)
  have hu'_meas : AEStronglyMeasurable (fun x => H x (u' x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop h_approx_meas h_tendsto
  refine hu'_meas.congr ?_
  filter_upwards [hu.ae_eq_mk] with x hx
  rw [hx]

private lemma memLp_norm_rpow_of_mul'
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
    {a : ℝ} {s : ℝ≥0∞} (ha : 0 < a) {P : Ω → E}
    (hP : MemLp P (ENNReal.ofReal a * s) μ) :
    MemLp (fun x => ‖P x‖ ^ a) s μ := by
  have ha_toReal : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha.le
  have ha_div : ENNReal.ofReal a * s / ENNReal.ofReal a = s := by
    rw [mul_comm (ENNReal.ofReal a) s]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  have h := hP.norm_rpow_div (ENNReal.ofReal a)
  rwa [ha_toReal, ha_div] at h

private lemma memLp_norm_rpow_of_mul
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
    {a s : ℝ} (ha : 0 < a) {P : Ω → E} (hP : MemLp P (ENNReal.ofReal (a * s)) μ) :
    MemLp (fun x => ‖P x‖ ^ a) (ENNReal.ofReal s) μ := by
  have ha_toReal : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha.le
  have ha_div : ENNReal.ofReal (a * s) / ENNReal.ofReal a = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_div_of_pos ha, mul_div_cancel_left₀ s ha.ne']
  have h := hP.norm_rpow_div (ENNReal.ofReal a)
  rwa [ha_toReal, ha_div] at h

private lemma tendsto_eLpNorm_zero_of_dominated_vec
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup V]
    {s : ℝ} (hs : 1 ≤ s) {w : ℕ → Ω → V} {G : Ω → ℝ}
    (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hG : MemLp G (ENNReal.ofReal s) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖w n x‖ ≤ ‖G x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hp_ne_zero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hp_ne_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs_pos.le
  have h_eq : ∀ n, eLpNorm (w n) (ENNReal.ofReal s) μ =
      (∫⁻ x, ‖w n x‖ₑ ^ s ∂μ) ^ (1 / s) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top (hw n), htoReal]
  simp_rw [h_eq]
  have h_lint : Tendsto (fun n => ∫⁻ x, ‖w n x‖ₑ ^ s ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : Ω, 0 ∂μ := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖G x‖ₑ ^ s)
      (fun n => (hw n).enorm.pow_const s) (fun n => ?_) ?_ ?_
    · filter_upwards [hbound n] with x hx
      exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr hx) hs_pos.le
    · rw [← htoReal]
      exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp_ne_zero hp_ne_top
        hG.eLpNorm_lt_top).ne
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun n => ‖w n x‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : V)).comp hx
      have h2 := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using h2
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto 0).comp h_lint
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hs_pos)] using h3

private lemma growth_abs_le {C A B y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    C * (A + B + y) ≤ |C| * (A + B + |y|) := by
  calc
    C * (A + B + y) ≤ |C * (A + B + y)| := le_abs_self _
    _ = |C| * |A + B + y| := abs_mul C (A + B + y)
    _ ≤ |C| * (|A + B| + |y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le (A + B) y) (abs_nonneg C)
    _ = |C| * (A + B + |y|) := by rw [abs_of_nonneg (add_nonneg hA hB)]

/-! ### 1. Vector-valued two-exponent Nemytskii operators (`m : ℝ`) -/

/-- **Vector-valued two-exponent Nemytskii boundedness.** If `F : Ω → E → ℝ → V` is a.e. strongly
measurable in `x`, continuous in `(p, m)` for a.e. `x`, and satisfies
`‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e. with `a, b > 0`, `1 ≤ s`, and `g ∈ L^s(μ)`, then
for `P ∈ L^{a s}(μ; E)` and `M ∈ L^{b s}(μ)` the composition `x ↦ F x (P x) (M x)` lies in
`L^s(μ; V)`, including `s = ∞`. -/
theorem memLp_nemytskii_mixed_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  have hP_pow : MemLp (fun x => ‖P x‖ ^ a) s μ :=
    memLp_norm_rpow_of_mul' ha hP
  have hM_pow : MemLp (fun x => |M x| ^ b) s μ := by
    simpa only [Real.norm_eq_abs] using memLp_norm_rpow_of_mul' hb hM
  have hdom : MemLp (fun x => |C| * (‖P x‖ ^ a + |M x| ^ b + |g x|)) s μ :=
    ((hP_pow.add hM_pow).add hg.abs).const_mul |C|
  have hcomp_meas : AEStronglyMeasurable (fun x => F x (P x) (M x)) μ :=
    aestronglyMeasurable_nemytskii_vec (H := fun x (pm : E × ℝ) => F x pm.1 pm.2)
      (fun pm => hmeas pm.1 pm.2) hcont
      (hP.aestronglyMeasurable.prodMk hM.aestronglyMeasurable)
  refine hdom.mono' hcomp_meas ?_
  filter_upwards [hgrowth] with x hx
  exact (hx (P x) (M x)).trans
    (growth_abs_le (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (abs_nonneg _) b))

/-- **Vector-valued two-exponent Nemytskii continuity.** Under the hypotheses of
`memLp_nemytskii_mixed_vec`, with `s` finite, together with `1 ≤ a * s` and `1 ≤ b * s`, if
`P n → P₀` in `L^{a s}(μ; E)` and `M n → M₀` in `L^{b s}(μ)`, then
`F(·, P n, M n) → F(·, P₀, M₀)` in `L^s(μ; V)`. -/
theorem tendsto_nemytskii_mixed_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  have hw_meas : ∀ n, AEStronglyMeasurable
      (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) μ := fun n =>
    (aestronglyMeasurable_nemytskii_vec (H := fun x (pm : E × ℝ) => F x pm.1 pm.2)
      (fun pm => hmeas pm.1 pm.2) hcont
      ((hP n).aestronglyMeasurable.prodMk (hM n).aestronglyMeasurable)).sub
    (aestronglyMeasurable_nemytskii_vec (H := fun x (pm : E × ℝ) => F x pm.1 pm.2)
      (fun pm => hmeas pm.1 pm.2) hcont
      (hP₀.aestronglyMeasurable.prodMk hM₀.aestronglyMeasurable))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  let eP : ℕ → Ω → ℝ := fun k x => ‖P (ns k) x - P₀ x‖
  have heP_lp : ∀ k, MemLp (eP k) (ENNReal.ofReal (a * s)) μ :=
    fun k => ((hP (ns k)).sub hP₀).norm
  have heP_lim : Tendsto (fun k =>
      eLpNorm (eP k - 0) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0) := by
    have heq : ∀ k, eLpNorm (eP k - 0) (ENNReal.ofReal (a * s)) μ =
        eLpNorm (P (ns k) - P₀) (ENNReal.ofReal (a * s)) μ := fun k => by
      rw [sub_zero]
      exact eLpNorm_norm (P (ns k) - P₀) ((hP (ns k)).sub hP₀).aestronglyMeasurable
    simp_rw [heq]
    exact hlimP.comp hns
  obtain ⟨φ₁, h₁, hφ₁, hh₁_lp, hP_ae_err, hP_dom_err⟩ :=
    exists_subseq_ae_tendsto_dominated (ENNReal.one_le_ofReal.mpr has) heP_lp MemLp.zero heP_lim
  have hM_sub_lim : Tendsto (fun k =>
      eLpNorm (M (ns (φ₁ k)) - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0) :=
    hlimM.comp (hns.comp hφ₁.tendsto_atTop)
  obtain ⟨φ₂, h₂, hφ₂, hh₂_lp, hM_ae, hM_dom⟩ :=
    exists_subseq_ae_tendsto_dominated (ENNReal.one_le_ofReal.mpr hbs)
      (fun k => hM (ns (φ₁ k))) hM₀ hM_sub_lim
  refine ⟨φ₁ ∘ φ₂, ?_⟩
  let HP : Ω → ℝ := fun x => ‖P₀ x‖ + |h₁ x|
  let HM : Ω → ℝ := fun x => |M₀ x| + |h₂ x|
  have hHP_nn : ∀ x, 0 ≤ HP x := fun x => add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hHM_nn : ∀ x, 0 ≤ HM x := fun x => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hHP_lp : MemLp HP (ENNReal.ofReal (a * s)) μ := hP₀.norm.add hh₁_lp.abs
  have hHM_lp : MemLp HM (ENNReal.ofReal (b * s)) μ := hM₀.abs.add hh₂_lp.abs
  have hHP_pow : MemLp (fun x => HP x ^ a) (ENNReal.ofReal s) μ := by
    have h := memLp_norm_rpow_of_mul ha hHP_lp
    refine (memLp_congr_ae (Filter.Eventually.of_forall fun x => ?_)).mp h
    rw [Real.norm_of_nonneg (hHP_nn x)]
  have hHM_pow : MemLp (fun x => HM x ^ b) (ENNReal.ofReal s) μ := by
    have h := memLp_norm_rpow_of_mul hb hHM_lp
    refine (memLp_congr_ae (Filter.Eventually.of_forall fun x => ?_)).mp h
    rw [Real.norm_of_nonneg (hHM_nn x)]
  let G : Ω → ℝ := fun x => 2 * (|C| * (HP x ^ a + HM x ^ b + |g x|))
  have hG_lp : MemLp G (ENNReal.ofReal s) μ :=
    (((hHP_pow.add hHM_pow).add hg.abs).const_mul |C|).const_mul 2
  have hw_bound : ∀ k, ∀ᵐ x ∂μ,
      ‖F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x) - F x (P₀ x) (M₀ x)‖ ≤ ‖G x‖ := by
    intro k
    filter_upwards [hgrowth, hP_dom_err (φ₂ k), hM_dom k] with x hx_gr hx_P hx_M
    have hP_le : ‖P (ns (φ₁ (φ₂ k))) x‖ ≤ HP x := by
      have htri : ‖P (ns (φ₁ (φ₂ k))) x‖ ≤ ‖P₀ x‖ + ‖P (ns (φ₁ (φ₂ k))) x - P₀ x‖ := by
        calc
          ‖P (ns (φ₁ (φ₂ k))) x‖ = ‖P₀ x + (P (ns (φ₁ (φ₂ k))) x - P₀ x)‖ := by abel_nf
          _ ≤ ‖P₀ x‖ + ‖P (ns (φ₁ (φ₂ k))) x - P₀ x‖ := norm_add_le _ _
      have herr : ‖P (ns (φ₁ (φ₂ k))) x - P₀ x‖ ≤ |h₁ x| :=
        (le_abs_self (eP (φ₁ (φ₂ k)) x)).trans (hx_P.trans (le_abs_self (h₁ x)))
      exact htri.trans (add_le_add le_rfl herr)
    have hM_le : |M (ns (φ₁ (φ₂ k))) x| ≤ HM x :=
      (hx_M.trans (le_abs_self (h₂ x))).trans (le_add_of_nonneg_left (abs_nonneg (M₀ x)))
    have hP₀_le : ‖P₀ x‖ ≤ HP x := le_add_of_nonneg_right (abs_nonneg (h₁ x))
    have hM₀_le : |M₀ x| ≤ HM x := le_add_of_nonneg_right (abs_nonneg (h₂ x))
    have hterm1 : ‖F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x)‖ ≤
        |C| * (HP x ^ a + HM x ^ b + |g x|) := by
      calc
        ‖F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x)‖
          ≤ C * (‖P (ns (φ₁ (φ₂ k))) x‖ ^ a + |M (ns (φ₁ (φ₂ k))) x| ^ b + g x) :=
            hx_gr _ _
        _ ≤ |C| * (‖P (ns (φ₁ (φ₂ k))) x‖ ^ a + |M (ns (φ₁ (φ₂ k))) x| ^ b + |g x|) :=
            growth_abs_le (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (abs_nonneg _) b)
        _ ≤ |C| * (HP x ^ a + HM x ^ b + |g x|) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (abs_nonneg C)
            · exact Real.rpow_le_rpow (norm_nonneg _) hP_le ha.le
            · exact Real.rpow_le_rpow (abs_nonneg _) hM_le hb.le
    have hterm2 : ‖F x (P₀ x) (M₀ x)‖ ≤ |C| * (HP x ^ a + HM x ^ b + |g x|) := by
      calc
        ‖F x (P₀ x) (M₀ x)‖ ≤ C * (‖P₀ x‖ ^ a + |M₀ x| ^ b + g x) := hx_gr _ _
        _ ≤ |C| * (‖P₀ x‖ ^ a + |M₀ x| ^ b + |g x|) :=
            growth_abs_le (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg (abs_nonneg _) b)
        _ ≤ |C| * (HP x ^ a + HM x ^ b + |g x|) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (abs_nonneg C)
            · exact Real.rpow_le_rpow (norm_nonneg _) hP₀_le ha.le
            · exact Real.rpow_le_rpow (abs_nonneg _) hM₀_le hb.le
    have hG_nn : 0 ≤ G x := by
      dsimp only [G]
      have h1 : 0 ≤ HP x ^ a := Real.rpow_nonneg (hHP_nn x) a
      have h2 : 0 ≤ HM x ^ b := Real.rpow_nonneg (hHM_nn x) b
      positivity
    rw [Real.norm_of_nonneg hG_nn]
    calc
      ‖F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x) - F x (P₀ x) (M₀ x)‖
        ≤ ‖F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x)‖ + ‖F x (P₀ x) (M₀ x)‖ :=
          norm_sub_le _ _
      _ ≤ |C| * (HP x ^ a + HM x ^ b + |g x|) + |C| * (HP x ^ a + HM x ^ b + |g x|) :=
          add_le_add hterm1 hterm2
      _ = G x := (two_mul _).symm
  have hw_ae : ∀ᵐ x ∂μ, Tendsto (fun k =>
      F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x) - F x (P₀ x) (M₀ x)) atTop (𝓝 0) := by
    filter_upwards [hcont, hP_ae_err, hM_ae] with x hx_cont hx_P hx_M
    have hP_lim : Tendsto (fun k => P (ns (φ₁ (φ₂ k))) x) atTop (𝓝 (P₀ x)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (hx_P.comp hφ₂.tendsto_atTop)
    have hPM_lim : Tendsto (fun k => (P (ns (φ₁ (φ₂ k))) x, M (ns (φ₁ (φ₂ k))) x))
        atTop (𝓝 (P₀ x, M₀ x)) :=
      hP_lim.prodMk_nhds hx_M
    have hF_lim : Tendsto (fun k => F x (P (ns (φ₁ (φ₂ k))) x) (M (ns (φ₁ (φ₂ k))) x))
        atTop (𝓝 (F x (P₀ x) (M₀ x))) :=
      (hx_cont.tendsto (P₀ x, M₀ x)).comp hPM_lim
    simpa using hF_lim.sub (tendsto_const_nhds (x := F x (P₀ x) (M₀ x)))
  exact tendsto_eLpNorm_zero_of_dominated_vec hs (fun k => hw_meas (ns (φ₁ (φ₂ k))))
    hG_lp hw_bound hw_ae

/-! ### 2. Vector-valued two-exponent Nemytskii operators for `m ≥ 0` -/

/-- **Vector-valued two-exponent Nemytskii boundedness on `{m ≥ 0}`.** Same as
`memLp_nemytskii_mixed_vec` when section measurability, continuity, and the growth bound hold only
for `0 ≤ m` and `M` is nonnegative a.e.; this includes `s = ∞`. -/
theorem memLp_nemytskii_mixed_nonneg_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ)
    (hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  let F_ext : Ω → E → ℝ → V := fun x p m => F x p (max m 0)
  have hmeas_ext : ∀ p m, AEStronglyMeasurable (fun x => F_ext x p m) μ :=
    fun p m => hmeas p (max m 0) (le_max_right m 0)
  have hcont_ext : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F_ext x pm.1 pm.2) := by
    filter_upwards [hcont] with x hx
    have hret_cont : Continuous (fun pm : E × ℝ => (pm.1, max pm.2 0)) :=
      continuous_fst.prodMk (continuous_snd.max continuous_const)
    exact hx.comp_continuous hret_cont fun pm => le_max_right pm.2 0
  have hgrowth_ext : ∀ᵐ x ∂μ, ∀ p m,
      ‖F_ext x p m‖ ≤ |C| * (‖p‖ ^ a + |m| ^ b + |g x|) := by
    filter_upwards [hgrowth] with x hx p m
    have hm0 : 0 ≤ max m 0 := le_max_right m 0
    have hm_le : max m 0 ≤ |m| := max_le (le_abs_self m) (abs_nonneg m)
    calc
      ‖F_ext x p m‖ ≤ C * (‖p‖ ^ a + (max m 0) ^ b + g x) := hx p (max m 0) hm0
      _ ≤ |C| * (‖p‖ ^ a + (max m 0) ^ b + |g x|) :=
          growth_abs_le (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg hm0 b)
      _ ≤ |C| * (‖p‖ ^ a + |m| ^ b + |g x|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) le_rfl) (abs_nonneg C)
          exact Real.rpow_le_rpow hm0 hm_le hb.le
  have h_ext : MemLp (fun x => F_ext x (P x) (M x)) s μ :=
    memLp_nemytskii_mixed_vec hmeas_ext hcont_ext ha hb hs hg.abs hgrowth_ext hP hM
  refine (memLp_congr_ae ?_).mp h_ext
  filter_upwards [hM_nn] with x hx
  simp only [F_ext, max_eq_left hx]

/-- **Vector-valued two-exponent Nemytskii continuity on `{m ≥ 0}`.** Same as
`tendsto_nemytskii_mixed_vec`, with `s` finite, when section measurability, continuity, and the
growth bound hold only for `0 ≤ m` and `M n`, `M₀` are nonnegative a.e. -/
theorem tendsto_nemytskii_mixed_nonneg_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hM_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ M n x)
    (hM₀_nn : ∀ᵐ x ∂μ, 0 ≤ M₀ x)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  let F_ext : Ω → E → ℝ → V := fun x p m => F x p (max m 0)
  have hmeas_ext : ∀ p m, AEStronglyMeasurable (fun x => F_ext x p m) μ :=
    fun p m => hmeas p (max m 0) (le_max_right m 0)
  have hcont_ext : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F_ext x pm.1 pm.2) := by
    filter_upwards [hcont] with x hx
    have hret_cont : Continuous (fun pm : E × ℝ => (pm.1, max pm.2 0)) :=
      continuous_fst.prodMk (continuous_snd.max continuous_const)
    exact hx.comp_continuous hret_cont fun pm => le_max_right pm.2 0
  have hgrowth_ext : ∀ᵐ x ∂μ, ∀ p m,
      ‖F_ext x p m‖ ≤ |C| * (‖p‖ ^ a + |m| ^ b + |g x|) := by
    filter_upwards [hgrowth] with x hx p m
    have hm0 : 0 ≤ max m 0 := le_max_right m 0
    have hm_le : max m 0 ≤ |m| := max_le (le_abs_self m) (abs_nonneg m)
    calc
      ‖F_ext x p m‖ ≤ C * (‖p‖ ^ a + (max m 0) ^ b + g x) := hx p (max m 0) hm0
      _ ≤ |C| * (‖p‖ ^ a + (max m 0) ^ b + |g x|) :=
          growth_abs_le (Real.rpow_nonneg (norm_nonneg _) a) (Real.rpow_nonneg hm0 b)
      _ ≤ |C| * (‖p‖ ^ a + |m| ^ b + |g x|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) le_rfl) (abs_nonneg C)
          exact Real.rpow_le_rpow hm0 hm_le hb.le
  have h_ext := tendsto_nemytskii_mixed_vec hmeas_ext hcont_ext ha hb hs has hbs hg.abs
    hgrowth_ext hP hP₀ hlimP hM hM₀ hlimM
  have heq : ∀ n, eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x))
      (ENNReal.ofReal s) μ =
      eLpNorm (fun x => F_ext x (P n x) (M n x) - F_ext x (P₀ x) (M₀ x))
      (ENNReal.ofReal s) μ := by
    intro n
    refine eLpNorm_congr_ae ?_
    filter_upwards [hM_nn n, hM₀_nn] with x h1 h2
    simp only [F_ext, max_eq_left h1, max_eq_left h2]
  simp_rw [heq]
  exact h_ext

/-! ### 3. Scalar two-exponent Nemytskii operators (`F : Ω → E → ℝ → ℝ`) -/

/-- **Two-exponent Nemytskii boundedness (scalar).** If `F : Ω → E → ℝ → ℝ` is a.e. strongly
measurable in `x`, continuous in `(p, m)` for a.e. `x`, and satisfies
`|F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e. with `a, b > 0`, `1 ≤ s`, and `g ∈ L^s(μ)`, then
for `P ∈ L^{a s}(μ; E)` and `M ∈ L^{b s}(μ)` the composition `x ↦ F x (P x) (M x)` lies in
`L^s(μ)`, including `s = ∞`. -/
theorem memLp_nemytskii_mixed
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, |F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  refine memLp_nemytskii_mixed_vec (C := C) hmeas hcont ha hb hs hg ?_ hP hM
  simpa only [Real.norm_eq_abs] using hgrowth

/-- **Two-exponent Nemytskii continuity (scalar).** Under the hypotheses of `memLp_nemytskii_mixed`
with `s` finite, together with `1 ≤ a * s` and `1 ≤ b * s`, if `P n → P₀` in `L^{a s}(μ; E)`
and `M n → M₀` in `L^{b s}(μ)`, then `F(·, P n, M n) → F(·, P₀, M₀)` in `L^s(μ)`. -/
theorem tendsto_nemytskii_mixed
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, |F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  refine tendsto_nemytskii_mixed_vec (C := C) hmeas hcont ha hb hs has hbs hg ?_
    hP hP₀ hlimP hM hM₀ hlimM
  simpa only [Real.norm_eq_abs] using hgrowth

/-- **Two-exponent Nemytskii boundedness on `{m ≥ 0}` (scalar).** Same as `memLp_nemytskii_mixed`
when section measurability, continuity, and the growth bound hold only for `0 ≤ m` and `M` is
nonnegative a.e.; this includes `s = ∞`. -/
theorem memLp_nemytskii_mixed_nonneg
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ)
    (hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  refine memLp_nemytskii_mixed_nonneg_vec (C := C) hmeas hcont ha hb hs hg ?_ hP hM hM_nn
  simpa only [Real.norm_eq_abs] using hgrowth

/-- **Two-exponent Nemytskii continuity on `{m ≥ 0}` (scalar).** Same as `tendsto_nemytskii_mixed`
with `s` finite, when section measurability, continuity, and the growth bound hold only for `0 ≤ m`
and `M n`, `M₀` are nonnegative a.e. -/
theorem tendsto_nemytskii_mixed_nonneg
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hM_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ M n x)
    (hM₀_nn : ∀ᵐ x ∂μ, 0 ≤ M₀ x)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  refine tendsto_nemytskii_mixed_nonneg_vec (C := C) hmeas hcont ha hb hs has hbs hg ?_
    hP hP₀ hlimP hM hM₀ hM_nn hM₀_nn hlimM
  simpa only [Real.norm_eq_abs] using hgrowth

end AnalysisBase.Lp
