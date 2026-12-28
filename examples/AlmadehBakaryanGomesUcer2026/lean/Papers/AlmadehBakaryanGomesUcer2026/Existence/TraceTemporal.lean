/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.RectangleTrace
import AnalysisBase.BoundedVariation.RectangleTraceSlices
import AnalysisBase.Sobolev.RectangleZeroSlices
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Estimates
import Papers.AlmadehBakaryanGomesUcer2026.Existence.ReferenceEnergy
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Compactness

/-!
# The temporal traces of the limit vanish

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.21
(`lem:temporal_trace`, lines 1318-1382), second half (lines 1333-1382): the BV traces of the limit
`ψ` of the regularized solutions at `t = 0` and `t = T` vanish almost everywhere on `(0,1)`.

The proof follows the paper, for the terminal side and then for the initial side, with these
steps.
* `traceTemp_young_strip`, `traceTemp_strip_Wt_bound` (`eq:holder_time`, lines 1340-1352): the
  `L¹` norm of `ψ^ε_t + φ⁰_t` on a time strip, from the energy bound and
  `∫₀¹ (ψ^ε_x + φ⁰_x + ε) dx = 1 + ε` (`traceTemp_mass`). The paper applies Hölder's inequality;
  here the pointwise Young inequality `est_young_pointwise`, scaled by a parameter `s > 0`,
  is integrated instead. The two give the same exponent: the bound is
  `(1/κ) s^{1-κ} C + O(s δ)`, and optimizing in `s` returns `C^{1/κ} δ^{(κ-1)/κ}` of the paper.
  Only smallness as `δ → 0` is used afterwards.
* `traceTemp_strip_ftc`, `traceTemp_strip_Wv_bound` (lines 1360-1368, the identity for `ψ^ε`
  integrated in `t`): the slice fundamental theorem of calculus in `t` (the traces of `ψ^ε`
  vanish) bounds the strip integral of `ψ^ε` by `δ` times that of `ψ^ε_t`.
* `traceTemp_limit_bound` (`Fub_seq`, lines 1369-1372): passing to the limit in `L¹`.
* `traceTemp_core`: the strip averages of the limit converge in `L¹` to the trace
  (`rectangle_bv_traces_tendsto_strip_averages`), which gives `∫₀ˣ trace = 0` for all `x`
  (`traceTemp_ae_zero`), and hence the trace vanishes almost everywhere (lines 1378-1382).

Deviation from the paper, to be decided by the owner: the paper's `eq:holder_time_lim` (lower
semicontinuity of the variation on the strip) and `Fub_lim` (Gauss-Green for the limit on the
strip) are not used. The library theorem `rectangle_bv_traces_tendsto_strip_averages` identifies
the trace of the limit with the limit of its strip averages directly, and `Fub_seq` passes to the
limit in `L¹` without lower semicontinuity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Real-variable helpers -/

theorem traceTemp_prod_eq (a b c d : ℝ) :
    volume.restrict (Ioo a b ×ˢ Ioo c d) =
      (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- Fubini on a rectangle, time variable outside. -/
theorem traceTemp_iter_t {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d)) :
    (∫ z in Ioo a b ×ˢ Ioo c d, f z) = ∫ t in Ioo a b, ∫ x in Ioo c d, f (t, x) := by
  have hf' : Integrable f ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← traceTemp_prod_eq]; exact hf
  rw [traceTemp_prod_eq]
  exact integral_prod f hf'

/-- Fubini on a rectangle, space variable outside, with the integrability of the inner
integral. -/
theorem traceTemp_iter_x {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d)) :
    (∫ z in Ioo a b ×ˢ Ioo c d, f z) = (∫ x in Ioo c d, ∫ t in Ioo a b, f (t, x)) ∧
      IntegrableOn (fun x => ∫ t in Ioo a b, f (t, x)) (Ioo c d) := by
  have hf' : Integrable f ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← traceTemp_prod_eq]; exact hf
  refine ⟨?_, hf'.integral_prod_right⟩
  rw [traceTemp_prod_eq]
  exact integral_prod_symm f hf'

theorem traceTemp_const_integral {α β : ℝ} (h : α ≤ β) (c : ℝ) :
    (∫ _ in Ioo α β, c) = (β - α) * c := by
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 h)]

theorem traceTemp_vol_ne_top (a b c d : ℝ) : volume (Ioo a b ×ˢ Ioo c d) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem traceTemp_integrableOn_const (a b c d C : ℝ) :
    IntegrableOn (fun _ : ℝ × ℝ => C) (Ioo a b ×ˢ Ioo c d) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ Ioo c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (traceTemp_vol_ne_top a b c d).lt_top⟩
  exact integrable_const C

theorem traceTemp_const_integral_strip {α β : ℝ} (h : α ≤ β) (c : ℝ) :
    (∫ _ in Ioo α β ×ˢ Ioo (0 : ℝ) 1, c) = (β - α) * c := by
  rw [traceTemp_iter_t (traceTemp_integrableOn_const α β 0 1 c)]
  have h1 : ∀ _t : ℝ, (∫ _ in Ioo (0 : ℝ) 1, c) = c := fun _ => by
    rw [traceTemp_const_integral zero_le_one]; ring
  exact (integral_congr_ae (Eventually.of_forall h1)).trans (traceTemp_const_integral h c)

theorem traceTemp_ii {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) : IntervalIntegrable g volume p q :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).2 (hg.mono_set (Ioo_subset_Ioo hp hq))

/-- A primitive integral over a subinterval is bounded by the integral of the absolute value
over a larger one. -/
theorem traceTemp_abs_interval {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T)) {p q α β : ℝ}
    (hpq : p ≤ q) (hsub : Ioo p q ⊆ Ioo α β) (hαβ : Ioo α β ⊆ Ioo 0 T) :
    |∫ s in p..q, f s| ≤ ∫ s in Ioo α β, |f s| := by
  have hint : IntegrableOn (fun s => |f s|) (Ioo α β) := (hf.mono_set hαβ).abs
  rw [intervalIntegral.integral_of_le hpq]
  calc |∫ s in Ioc p q, f s| ≤ ∫ s in Ioc p q, |f s| := abs_integral_le_integral_abs
    _ = ∫ s in Ioo p q, |f s| := integral_Ioc_eq_integral_Ioo
    _ ≤ ∫ s in Ioo α β, |f s| :=
      setIntegral_mono_set hint (Eventually.of_forall fun s => abs_nonneg _) hsub.eventuallyLE

/-- If `g` is integrable on `(0,1)` and has two primitives `v = ∫₀ˣ g = -∫ₓ¹ g` almost
everywhere, then `∫₀¹ g = 0`. -/
theorem traceTemp_slice_zero {g v : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1))
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      v x = ∫ y in (0 : ℝ)..x, g y ∧ v x = -∫ y in x..1, g y) :
    ∫ y in Ioo (0 : ℝ) 1, g y = 0 := by
  haveI : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    simp
  obtain ⟨x, ⟨h1, h2⟩, hx⟩ := (h.and (ae_restrict_mem measurableSet_Ioo)).exists
  have i1 : IntervalIntegrable g volume 0 x := traceTemp_ii hg le_rfl hx.1.le hx.2.le
  have i2 : IntervalIntegrable g volume x 1 := traceTemp_ii hg hx.1.le hx.2.le le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e : ∫ y in Ioo (0 : ℝ) 1, g y = ∫ y in (0 : ℝ)..1, g y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  linarith

/-! ## 2. The slice estimates -/

/-- **Slice fundamental theorem of calculus on a time strip** (lines 1360-1368). If, for almost
every `x`, `|u(t,x)|` is bounded by the integral of `|w(·,x)|` over the strip for almost every
`t` in it, then `∫_strip |u| ≤ (β - α) ∫_strip |w|`. -/
theorem traceTemp_strip_ftc {u w : ℝ × ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hu : IntegrableOn u (Ioo α β ×ˢ Ioo 0 1)) (hw : IntegrableOn w (Ioo α β ×ˢ Ioo 0 1))
    (hpt : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo α β),
      |u (t, x)| ≤ ∫ s in Ioo α β, |w (s, x)|) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, |u z| ≤ (β - α) * ∫ z in Ioo α β ×ˢ Ioo 0 1, |w z| := by
  obtain ⟨hU, -⟩ := traceTemp_iter_x hu.abs
  obtain ⟨hW, hWi⟩ := traceTemp_iter_x hw.abs
  rw [hU, hW, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hWi.const_mul _) ?_
  · exact integral_nonneg fun t => abs_nonneg _
  · filter_upwards [hpt] with x hx
    exact (integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
      (integrable_const _) hx).trans_eq (traceTemp_const_integral hαβ.le _)

/-- **Fubini on a time strip.** If almost every slice `t = const` has integral `c`, the strip
has integral `(β - α) c`. -/
theorem traceTemp_strip_slice {f : ℝ × ℝ → ℝ} {α β c : ℝ} (hαβ : α ≤ β)
    (hf : IntegrableOn f (Ioo α β ×ˢ Ioo 0 1))
    (hc : ∀ᵐ t ∂volume.restrict (Ioo α β), ∫ x in Ioo (0 : ℝ) 1, f (t, x) = c) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, f z = (β - α) * c := by
  rw [traceTemp_iter_t hf]
  exact (integral_congr_ae hc).trans (traceTemp_const_integral hαβ c)

section TraceTemporal

variable {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- The bound `|ψ(t,x)| ≤ ∫_{T-δ}^T |ψ_t(s,x)| ds` near the terminal time, from the slice
fundamental theorem of calculus for `ψ ∈ W^{1,q}_0` (the trace at `t = T` vanishes). -/
theorem traceTemp_ae_bound_terminal (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {α : ℝ}
    (hα : 0 ≤ α) (hαT : α < T) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo α T),
      |Wv hT q w (t, x)| ≤ ∫ s in Ioo α T, |Wt hT q w (s, x)| := by
  have hs := RectW1p0.ae_slice_integral_fst (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) w
  filter_upwards [hs] with x hx
  obtain ⟨hint, hae⟩ := hx
  have hint' : IntegrableOn (fun s => Wt hT q w (s, x)) (Ioo 0 T) := hint
  have hsub : Ioo α T ⊆ Ioo 0 T := Ioo_subset_Ioo hα le_rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have h2 : Wv hT q w (t, x) = -∫ s in t..T, Wt hT q w (s, x) := ht.2
  rw [h2, abs_neg]
  exact traceTemp_abs_interval hint' ht'.2.le (Ioo_subset_Ioo ht'.1.le le_rfl) hsub

/-- The bound `|ψ(t,x)| ≤ ∫_0^δ |ψ_t(s,x)| ds` near the initial time. -/
theorem traceTemp_ae_bound_initial (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {β : ℝ}
    (hβT : β ≤ T) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo 0 β),
      |Wv hT q w (t, x)| ≤ ∫ s in Ioo 0 β, |Wt hT q w (s, x)| := by
  have hs := RectW1p0.ae_slice_integral_fst (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) w
  filter_upwards [hs] with x hx
  obtain ⟨hint, hae⟩ := hx
  have hint' : IntegrableOn (fun s => Wt hT q w (s, x)) (Ioo 0 T) := hint
  have hsub : Ioo 0 β ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hβT
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  have h1 : Wv hT q w (t, x) = ∫ s in (0 : ℝ)..t, Wt hT q w (s, x) := ht.1
  rw [h1]
  exact traceTemp_abs_interval hint' ht'.1.le (Ioo_subset_Ioo le_rfl ht'.2.le) hsub

/-- **The mass of the density on a time strip** (line 1347): for `ψ ∈ W^{1,q}_0`,
`∫_α^β ∫₀¹ (ψ_x + φ⁰_x + ε) dx dt = (β - α)(1 + ε)`. -/
theorem traceTemp_mass (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    (w : W hT (ENNReal.ofReal q)) (ε : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ T) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, (Wx hT q w z + partialX T (phi0 T m₀ mT) z + ε) =
      (β - α) * (1 + ε) := by
  have hR : IntegrableOn (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z + ε)
      (Ioo 0 T ×ˢ Ioo 0 1) := (est_integral_density hT hdata w ε).1
  have hint := hR.mono_set (prod_mono (Ioo_subset_Ioo hα hβ) (subset_refl (Ioo (0 : ℝ) 1)))
  refine traceTemp_strip_slice hαβ hint ?_
  have hs := RectW1p0.ae_slice_integral_snd (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) w
  have hsub : Ioo α β ⊆ Ioo 0 T := Ioo_subset_Ioo hα hβ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hs,
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  obtain ⟨hWi, hprim⟩ := ht
  have hWi' : IntegrableOn (fun y => Wx hT q w (t, y)) (Ioo 0 1) := hWi
  have hprim' : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Wv hT q w (t, x) = ∫ y in (0 : ℝ)..x, Wx hT q w (t, y) ∧
      Wv hT q w (t, x) = -∫ y in x..1, Wx hT q w (t, y) := hprim
  have h0 : ∫ y in Ioo (0 : ℝ) 1, Wx hT q w (t, y) = 0 := traceTemp_slice_zero hWi' hprim'
  have htT : t ∈ Icc (0 : ℝ) T := ⟨hα.trans ht'.1.le, ht'.2.le.trans hβ⟩
  have hφc : ContinuousOn (fun y => partialX T (phi0 T m₀ mT) (t, y)) (Icc (0 : ℝ) 1) :=
    (continuousOn_partialX_phi0 hT hdata).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨htT, hy⟩)
  have hφi : IntegrableOn (fun y => partialX T (phi0 T m₀ mT) (t, y)) (Ioo 0 1) :=
    hφc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : ∫ y in Ioo (0 : ℝ) 1, partialX T (phi0 T m₀ mT) (t, y) = 1 :=
    (est_slice_phi0_x hT hdata htT).1
  have hc : ∫ _ in Ioo (0 : ℝ) 1, ε = ε := by
    rw [traceTemp_const_integral zero_le_one]; ring
  show ∫ y in Ioo (0 : ℝ) 1,
    (Wx hT q w (t, y) + partialX T (phi0 T m₀ mT) (t, y) + ε) = 1 + ε
  have hsum : IntegrableOn (fun y => Wx hT q w (t, y) + partialX T (phi0 T m₀ mT) (t, y))
      (Ioo 0 1) := hWi'.add hφi
  rw [integral_add hsum (integrable_const ε), integral_add hWi' hφi, h0, h1, hc]
  ring

/-- Algebra of the scaled Young inequality: `|J| ≤ (1/κ) s^{1-κ} E + ((κ-1)/κ) s M` for
`E = |J|^κ / M^{κ-1}`, `M > 0`, `s > 0`. -/
theorem traceTemp_young_alg {κ s J E M : ℝ} (hκ : 1 < κ) (hs : 0 < s) (hM : 0 < M)
    (hE : E = |J| ^ κ / M ^ (κ - 1)) :
    |J| ≤ (1 / κ * (s ^ (κ - 1))⁻¹) * E + ((κ - 1) / κ * s) * M := by
  have hsM : 0 < s * M := mul_pos hs hM
  have hy := est_young_pointwise hκ hsM J
  rw [Real.mul_rpow hs.le hM.le] at hy
  subst hE
  refine hy.trans_eq ?_
  ring

/-- **The Hölder estimate in time** (`eq:holder_time`, lines 1340-1352), in its Young form: for
`w ∈ M₀⁺` with finite energy `≤ C`, on every time strip `(α, β) × (0,1)` and every scale `s > 0`,
`∫_strip |w_t| ≤ (1/κ) s^{1-κ} C + (2 s + sup |φ⁰_t|) (β - α)`. -/
theorem traceTemp_young_strip (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ} (hκ : 1 < κ)
    (w : W hT (ENNReal.ofReal q)) (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    {e C s : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hs : 0 < s)
    (hEint : Integrable (fun z => |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1)) (rectMeasure 0 T 0 1))
    (hEle : ∫ z, |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1) ∂(rectMeasure 0 T 0 1) ≤ C)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ T) {Mt : ℝ}
    (hMt : ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Mt) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wt hT q w z| ≤
      (1 / κ) * (s ^ (κ - 1))⁻¹ * C + (2 * s + Mt) * (β - α) := by
  have hκ0 : 0 < κ := by linarith
  have hsubR : Ioo α β ×ˢ Ioo (0 : ℝ) 1 ⊆ Ioo 0 T ×ˢ Ioo 0 1 :=
    prod_mono (Ioo_subset_Ioo hα hβ) subset_rfl
  have hSmeas : MeasurableSet (Ioo α β ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hc : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  have hRC : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 ⊆ closedRect T :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  obtain ⟨-, ht, -⟩ := compact_integrableOn hT w
  have hφt : IntegrableOn (partialT T (phi0 T m₀ mT)) (Ioo 0 T ×ˢ Ioo 0 1) :=
    ((continuousOn_partialT_phi0 hT hdata).integrableOn_compact hc).mono_set hRC
  have hE : IntegrableOn (fun z => |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1)) (Ioo 0 T ×ˢ Ioo 0 1) := hEint
  have hEnn : ∀ z : SpaceTime, 0 ≤ |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1) :=
    fun z => div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hEstrip : ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1) ≤ C :=
    (setIntegral_mono_set hE (Eventually.of_forall hEnn) hsubR.eventuallyLE).trans hEle
  have hMR : IntegrableOn (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z + e)
      (Ioo 0 T ×ˢ Ioo 0 1) := (est_integral_density hT hdata w e).1
  have hMint : IntegrableOn (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z + e)
      (Ioo α β ×ˢ Ioo 0 1) := hMR.mono_set hsubR
  have hEint' := hE.mono_set hsubR
  have hae : ∀ᵐ z ∂(volume.restrict (Ioo α β ×ˢ Ioo (0 : ℝ) 1)),
      |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ≤
        (1 / κ * (s ^ (κ - 1))⁻¹) * (|Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
          |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1)) +
        ((κ - 1) / κ * s) * (Wx hT q w z + partialX T (phi0 T m₀ mT) z + e) := by
    have hadm : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)),
        0 ≤ Wx hT q w z + partialX T (phi0 T m₀ mT) z := hw
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubR hadm] with z hz
    have hM : 0 < Wx hT q w z + partialX T (phi0 T m₀ mT) z + e := by linarith
    exact traceTemp_young_alg hκ hs hM (by rw [abs_of_pos hM])
  have h1 : ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ≤
      ∫ z in Ioo α β ×ˢ Ioo 0 1,
        ((1 / κ * (s ^ (κ - 1))⁻¹) * (|Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ κ /
          |Wx hT q w z + partialX T (phi0 T m₀ mT) z + e| ^ (κ - 1)) +
        ((κ - 1) / κ * s) * (Wx hT q w z + partialX T (phi0 T m₀ mT) z + e)) :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      ((hEint'.const_mul (1 / κ * (s ^ (κ - 1))⁻¹)).add
        (hMint.const_mul ((κ - 1) / κ * s))) hae
  rw [integral_add (hEint'.const_mul (1 / κ * (s ^ (κ - 1))⁻¹))
    (hMint.const_mul ((κ - 1) / κ * s)), integral_const_mul,
    integral_const_mul, traceTemp_mass hT hdata w e hα hαβ.le hβ] at h1
  have hae2 : ∀ᵐ z ∂(volume.restrict (Ioo α β ×ˢ Ioo (0 : ℝ) 1)),
      |Wt hT q w z| ≤ |Wt hT q w z + partialT T (phi0 T m₀ mT) z| + Mt := by
    filter_upwards [ae_restrict_mem hSmeas] with z hz
    have h := hMt z (hRC (hsubR hz))
    calc |Wt hT q w z| = |(Wt hT q w z + partialT T (phi0 T m₀ mT) z) -
          partialT T (phi0 T m₀ mT) z| := by rw [add_sub_cancel_right]
      _ ≤ |Wt hT q w z + partialT T (phi0 T m₀ mT) z| +
          |partialT T (phi0 T m₀ mT) z| := abs_sub _ _
      _ ≤ _ := by linarith
  have hJint : IntegrableOn (fun z => |Wt hT q w z + partialT T (phi0 T m₀ mT) z|)
      (Ioo α β ×ˢ Ioo 0 1) := ((ht.add hφt).mono_set hsubR).abs
  have h2 : ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wt hT q w z| ≤
      ∫ z in Ioo α β ×ˢ Ioo 0 1, (|Wt hT q w z + partialT T (phi0 T m₀ mT) z| + Mt) :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (hJint.add (traceTemp_integrableOn_const α β 0 1 Mt)) hae2
  rw [integral_add hJint (traceTemp_integrableOn_const α β 0 1 Mt),
    traceTemp_const_integral_strip hαβ.le] at h2
  have hc₁ : 0 ≤ 1 / κ * (s ^ (κ - 1))⁻¹ := by positivity
  have hc₂ : (κ - 1) / κ * s ≤ s := by
    have : (κ - 1) / κ ≤ 1 := by rw [div_le_one hκ0]; linarith
    calc (κ - 1) / κ * s ≤ 1 * s := mul_le_mul_of_nonneg_right this hs.le
      _ = s := one_mul s
  have hc₂0 : 0 ≤ (κ - 1) / κ * s := mul_nonneg (div_nonneg (by linarith) hκ0.le) hs.le
  have h3 : (β - α) * (1 + e) ≤ (β - α) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hαβ.le)
  have h4 : (κ - 1) / κ * s * ((β - α) * (1 + e)) ≤ s * ((β - α) * 2) :=
    mul_le_mul hc₂ h3 (mul_nonneg (sub_nonneg.2 hαβ.le) (by linarith)) hs.le
  have h5 := mul_le_mul_of_nonneg_left hEstrip hc₁
  nlinarith [h1, h2, h4, h5]

/-! ## 3. The estimates for the regularized sequence and for the limit -/

/-- `eq:holder_time` for the sequence of Corollary 3.20: for every `k` and every scale `s > 0`,
the strip integral of `|ψ^{ε_k}_t|` is at most `(1/κ) s^{1-κ} C + (2 s + sup |φ⁰_t|) δ`. -/
theorem traceTemp_strip_Wt_bound (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ}
    (hκ : 1 < κ) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) (k : ℕ) {s : ℝ} (hs : 0 < s) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ T) {Mt : ℝ}
    (hMt : ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Mt) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wt hT q (ψ (L.phi k)) z| ≤
      (1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * (β - α) :=
  traceTemp_young_strip hT hdata hκ (ψ (L.phi k)) (L.mem_admissible k) (L.eps_pos k)
    (L.eps_le_one k) hs (L.energy_integrable k) (L.energy_le k) hα hαβ hβ hMt

/-- The strip integral of `|ψ^{ε_k}|` (the identity of lines 1360-1368 integrated in `t`, with
`ψ^ε(T,·) = 0`): at most `δ` times the strip integral of `|ψ^{ε_k}_t|`. -/
theorem traceTemp_strip_Wv_bound (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ}
    (hκ : 1 < κ) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) (k : ℕ) {s : ℝ} (hs : 0 < s) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ T) {Mt : ℝ}
    (hMt : ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Mt)
    (hend : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo α β),
      |Wv hT q (ψ (L.phi k)) (t, x)| ≤ ∫ s in Ioo α β, |Wt hT q (ψ (L.phi k)) (s, x)|) :
    ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wv hT q (ψ (L.phi k)) z| ≤
      (β - α) * ((1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * (β - α)) := by
  have hsub : Ioo α β ×ˢ Ioo (0 : ℝ) 1 ⊆ Ioo 0 T ×ˢ Ioo 0 1 :=
    prod_mono (Ioo_subset_Ioo hα hβ) subset_rfl
  obtain ⟨hv, ht, -⟩ := compact_integrableOn hT (ψ (L.phi k))
  exact (traceTemp_strip_ftc hαβ (hv.mono_set hsub) (ht.mono_set hsub) hend).trans
    (mul_le_mul_of_nonneg_left (traceTemp_strip_Wt_bound hT hdata hκ L k hs hα hαβ hβ hMt)
      (sub_nonneg.2 hαβ.le))

/-- **`Fub_seq`** (line 1372), after passing `k → ∞` in `L¹`: the strip integral of the limit
over `(α, β) × (0, x₀)` is `O(δ s^{1-κ} + δ²)`, for every scale `s > 0`. The bound holds for
every pair of strips for which the slice bound `hend` holds for all of `W`. -/
theorem traceTemp_limit_bound (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ}
    (hκ : 1 < κ) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {s : ℝ} (hs : 0 < s) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ T) {Mt : ℝ}
    (hMt : ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Mt)
    (hend : ∀ w : W hT (ENNReal.ofReal q), ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᵐ t ∂volume.restrict (Ioo α β), |Wv hT q w (t, x)| ≤ ∫ s in Ioo α β, |Wt hT q w (s, x)|)
    {x0 : ℝ} (hx1 : x0 ≤ 1) :
    |∫ z in Ioo α β ×ˢ Ioo 0 x0, L.lim z| ≤
      (β - α) * ((1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * (β - α)) := by
  set Bd : ℝ := (β - α) * ((1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * (β - α)) with hBd
  have hsubR : Ioo α β ×ˢ Ioo (0 : ℝ) x0 ⊆ Ioo 0 T ×ˢ Ioo 0 1 :=
    prod_mono (Ioo_subset_Ioo hα hβ) (Ioo_subset_Ioo le_rfl hx1)
  have hsubS : Ioo α β ×ˢ Ioo (0 : ℝ) x0 ⊆ Ioo α β ×ˢ Ioo 0 1 :=
    prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hx1)
  have hl : IntegrableOn L.lim (Ioo α β ×ˢ Ioo 0 x0) := L.integrableOn_lim.mono_set hsubR
  have hk : ∀ k, |∫ z in Ioo α β ×ˢ Ioo 0 x0, L.lim z| ≤
      Bd + ∫ z in Ioo 0 T ×ˢ Ioo 0 1, |Wv hT q (ψ (L.phi k)) z - L.lim z| := by
    intro k
    have hv : IntegrableOn (Wv hT q (ψ (L.phi k))) (Ioo 0 T ×ˢ Ioo 0 1) :=
      (compact_integrableOn hT _).1
    have hv0 : IntegrableOn (Wv hT q (ψ (L.phi k))) (Ioo α β ×ˢ Ioo 0 x0) := hv.mono_set hsubR
    have hvS : IntegrableOn (Wv hT q (ψ (L.phi k))) (Ioo α β ×ˢ Ioo 0 1) :=
      hv.mono_set (prod_mono (Ioo_subset_Ioo hα hβ) subset_rfl)
    have hd : IntegrableOn (fun z => |Wv hT q (ψ (L.phi k)) z - L.lim z|)
        (Ioo 0 T ×ˢ Ioo 0 1) := (hv.sub L.integrableOn_lim).abs
    have h1 : |∫ z in Ioo α β ×ˢ Ioo 0 x0, Wv hT q (ψ (L.phi k)) z| ≤ Bd :=
      calc _ ≤ ∫ z in Ioo α β ×ˢ Ioo 0 x0, |Wv hT q (ψ (L.phi k)) z| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in Ioo α β ×ˢ Ioo 0 1, |Wv hT q (ψ (L.phi k)) z| :=
            setIntegral_mono_set hvS.abs (Eventually.of_forall fun z => abs_nonneg _)
              hsubS.eventuallyLE
        _ ≤ Bd := traceTemp_strip_Wv_bound hT hdata hκ L k hs hα hαβ hβ hMt (hend _)
    have h2 : |∫ z in Ioo α β ×ˢ Ioo 0 x0, (Wv hT q (ψ (L.phi k)) z - L.lim z)| ≤
        ∫ z in Ioo 0 T ×ˢ Ioo 0 1, |Wv hT q (ψ (L.phi k)) z - L.lim z| :=
      calc _ ≤ ∫ z in Ioo α β ×ˢ Ioo 0 x0, |Wv hT q (ψ (L.phi k)) z - L.lim z| :=
            abs_integral_le_integral_abs
        _ ≤ _ := setIntegral_mono_set hd (Eventually.of_forall fun z => abs_nonneg _)
            hsubR.eventuallyLE
    have e := integral_sub hv0 hl
    have h3 := abs_sub_abs_le_abs_sub (∫ z in Ioo α β ×ˢ Ioo 0 x0, L.lim z)
      (∫ z in Ioo α β ×ˢ Ioo 0 x0, Wv hT q (ψ (L.phi k)) z)
    have h4 : |(∫ z in Ioo α β ×ˢ Ioo 0 x0, L.lim z) -
        ∫ z in Ioo α β ×ˢ Ioo 0 x0, Wv hT q (ψ (L.phi k)) z| =
        |∫ z in Ioo α β ×ˢ Ioo 0 x0, (Wv hT q (ψ (L.phi k)) z - L.lim z)| := by
      rw [e, abs_sub_comm]
    linarith
  have hlim : Tendsto (fun k => Bd + ∫ z in Ioo 0 T ×ˢ Ioo 0 1,
      |Wv hT q (ψ (L.phi k)) z - L.lim z|) atTop (𝓝 (Bd + 0)) :=
    tendsto_const_nhds.add L.tendsto_L1
  have h := ge_of_tendsto hlim (Eventually.of_forall hk)
  rwa [add_zero] at h

/-! ## 4. From the primitives to the trace -/

/-- If `∫₀ˣ φ = 0` for all `x ∈ (0,1)`, then `φ = 0` almost everywhere (Lebesgue
differentiation; lines 1380-1382). -/
theorem traceTemp_ae_zero_of_primitive {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 1))
    (h : ∀ x0 ∈ Ioo (0 : ℝ) 1, ∫ x in Ioo 0 x0, φ x = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ x = 0 := by
  have hI : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hφ
  have hae := hI.ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
  have hxu : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxm
  have hd := hx hxu 0 left_mem_uIcc
  have hev : (fun y => ∫ t in (0 : ℝ)..y, φ t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hxm.1 hxm.2] with y hy
    show ∫ t in (0 : ℝ)..y, φ t = 0
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact h y hy
  have hd0 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, φ t) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  exact hd.unique hd0

/-- The abstract limit argument (lines 1373-1380): if strip averages `G h` converge in `L¹(0,1)`
to `φ`, and `|∫₀^{x₀} G h| ≤ K s + N h` for all small `h`, all `s > 0` and some `N = N(s)`, with
`K s → 0` as `s → ∞`, then `φ = 0` almost everywhere. -/
theorem traceTemp_ae_zero {φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo 0 1))
    (hG : ∀ᶠ h in 𝓝[>] (0 : ℝ), IntegrableOn (G h) (Ioo 0 1))
    (hconv : Tendsto (fun h => ∫ x in Ioo (0 : ℝ) 1, |G h x - φ x|) (𝓝[>] 0) (𝓝 0))
    (hK : Tendsto K atTop (𝓝 0))
    (hbound : ∀ x0 ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, 0 < s → ∃ N : ℝ,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), |∫ x in Ioo 0 x0, G h x| ≤ K s + N * h) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ x = 0 := by
  refine traceTemp_ae_zero_of_primitive hφ fun x0 hx0 => ?_
  have hsub : Ioo (0 : ℝ) x0 ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hx0.2.le
  have key : ∀ s : ℝ, 0 < s → |∫ x in Ioo 0 x0, φ x| ≤ K s := by
    intro s hs
    obtain ⟨N, hN⟩ := hbound x0 hx0 s hs
    have hN0 : Tendsto (fun h : ℝ => N * h) (𝓝[>] 0) (𝓝 (N * 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun h : ℝ => N * h) (𝓝 (0 : ℝ)) (𝓝 (N * 0)) from
          tendsto_const_nhds.mul tendsto_id)
    have hlim : Tendsto (fun h : ℝ => (∫ x in Ioo (0 : ℝ) 1, |G h x - φ x|) + K s + N * h)
        (𝓝[>] 0) (𝓝 (0 + K s + N * 0)) := (hconv.add_const (K s)).add hN0
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), |∫ x in Ioo 0 x0, φ x| ≤
        (∫ x in Ioo (0 : ℝ) 1, |G h x - φ x|) + K s + N * h := by
      filter_upwards [hG, hN] with h hGh hNh
      have hGi : IntegrableOn (G h) (Ioo 0 x0) := hGh.mono_set hsub
      have hφi : IntegrableOn φ (Ioo 0 x0) := hφ.mono_set hsub
      have e : ∫ x in Ioo 0 x0, (G h x - φ x) =
          (∫ x in Ioo 0 x0, G h x) - ∫ x in Ioo 0 x0, φ x := integral_sub hGi hφi
      have h1 : |∫ x in Ioo 0 x0, (G h x - φ x)| ≤ ∫ x in Ioo (0 : ℝ) 1, |G h x - φ x| :=
        calc _ ≤ ∫ x in Ioo 0 x0, |G h x - φ x| := abs_integral_le_integral_abs
          _ ≤ _ := setIntegral_mono_set (hGh.sub hφ).abs
            (Eventually.of_forall fun x => abs_nonneg _) hsub.eventuallyLE
      have h2 := abs_sub_abs_le_abs_sub (∫ x in Ioo 0 x0, φ x) (∫ x in Ioo 0 x0, G h x)
      have h3 : |(∫ x in Ioo 0 x0, φ x) - ∫ x in Ioo 0 x0, G h x| =
          |∫ x in Ioo 0 x0, (G h x - φ x)| := by rw [e, abs_sub_comm]
      linarith
    have h := ge_of_tendsto hlim hev
    simpa using h
  have h0 : |∫ x in Ioo 0 x0, φ x| ≤ 0 :=
    ge_of_tendsto hK (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact key s hs)
  exact abs_nonpos_iff.1 h0

/-- `‖g‖₁ = ∫ |g|` for an integrable `g`, as a real number. -/
theorem traceTemp_eLpNorm_toReal {g : ℝ → ℝ} {s : Set ℝ} (hg : IntegrableOn g s) :
    (eLpNorm g 1 (volume.restrict s)).toReal = ∫ x in s, |g x| := by
  rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hg,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs]

/-! ## 5. The temporal traces of the limit -/

/-- **The core of Proposition 3.21, second half** (lines 1333-1382), for a family of time strips
`(α h, β h)` of width `h`: if the strip averages of the limit converge in `L¹(0,1)` to `φ`, and
the slice bound holds on the strips, then `φ = 0` almost everywhere. -/
theorem traceTemp_core (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ} (hκ : 1 < κ)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) (α β : ℝ → ℝ)
    (hstrip : ∀ h : ℝ, 0 < h → h < T → 0 ≤ α h ∧ α h < β h ∧ β h ≤ T ∧ β h - α h = h)
    (hend : ∀ h : ℝ, 0 < h → h < T → ∀ w : W hT (ENNReal.ofReal q),
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo (α h) (β h)),
        |Wv hT q w (t, x)| ≤ ∫ s in Ioo (α h) (β h), |Wt hT q w (s, x)|)
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 1))
    (hconv : Tendsto (fun h : ℝ => eLpNorm
      (fun x => (1 / h) * (∫ t in Ioo (α h) (β h), L.lim (t, x)) - φ x) 1
      (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ x = 0 := by
  obtain ⟨Mt, -, hMt⟩ := refEnergy_abs_partialT_le (m₀ := m₀) (mT := mT) hT hdata
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < T := by
    filter_upwards [Ioo_mem_nhdsGT hT] with h hh using hh
  have hsInt : ∀ h : ℝ, 0 < h → h < T → ∀ x1 : ℝ, x1 ≤ 1 →
      IntegrableOn L.lim (Ioo (α h) (β h) ×ˢ Ioo 0 x1) := by
    intro h h0 hT' x1 hx1
    obtain ⟨hα, -, hβ, -⟩ := hstrip h h0 hT'
    exact L.integrableOn_lim.mono_set
      (prod_mono (Ioo_subset_Ioo hα hβ) (Ioo_subset_Ioo le_rfl hx1))
  refine traceTemp_ae_zero (G := fun h x => (1 / h) * ∫ t in Ioo (α h) (β h), L.lim (t, x))
    (K := fun s => (1 / κ) * (s ^ (κ - 1))⁻¹ * L.C) hφ ?_ ?_ ?_ ?_
  · filter_upwards [hev] with h hh
    exact ((traceTemp_iter_x (hsInt h hh.1 hh.2 1 le_rfl)).2).const_mul (1 / h)
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with h hh
    have hint : IntegrableOn (fun x => (1 / h) * (∫ t in Ioo (α h) (β h), L.lim (t, x)) - φ x)
        (Ioo 0 1) :=
      (((traceTemp_iter_x (hsInt h hh.1 hh.2 1 le_rfl)).2).const_mul (1 / h)).sub hφ
    exact traceTemp_eLpNorm_toReal hint
  · have h : Tendsto (fun s : ℝ => ((1 / κ) * L.C) * (s ^ (κ - 1))⁻¹) atTop
        (𝓝 (((1 / κ) * L.C) * 0)) :=
      ((tendsto_rpow_atTop (sub_pos.2 hκ)).inv_tendsto_atTop).const_mul ((1 / κ) * L.C)
    rw [mul_zero] at h
    exact h.congr fun s => by ring
  · intro x0 hx0 s hs
    refine ⟨2 * s + Mt, ?_⟩
    filter_upwards [hev] with h hh
    obtain ⟨hα, hαβ, hβ, hdiff⟩ := hstrip h hh.1 hh.2
    have hlb := traceTemp_limit_bound hT hdata hκ L hs hα hαβ hβ hMt (hend h hh.1 hh.2)
      hx0.2.le
    rw [hdiff] at hlb
    have hne : h ≠ 0 := hh.1.ne'
    have hrw : ∫ x in Ioo 0 x0, (1 / h) * ∫ t in Ioo (α h) (β h), L.lim (t, x) =
        (1 / h) * ∫ z in Ioo (α h) (β h) ×ˢ Ioo 0 x0, L.lim z := by
      rw [integral_const_mul, (traceTemp_iter_x (hsInt h hh.1 hh.2 x0 hx0.2.le)).1]
    show |∫ x in Ioo 0 x0, (1 / h) * ∫ t in Ioo (α h) (β h), L.lim (t, x)| ≤
      (1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * h
    rw [hrw, abs_mul, abs_of_pos (one_div_pos.2 hh.1)]
    calc 1 / h * |∫ z in Ioo (α h) (β h) ×ˢ Ioo 0 x0, L.lim z|
        ≤ 1 / h * (h * ((1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * h)) :=
          mul_le_mul_of_nonneg_left hlb (one_div_pos.2 hh.1).le
      _ = (1 / κ) * (s ^ (κ - 1))⁻¹ * L.C + (2 * s + Mt) * h := by
          rw [← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- **Proposition 3.21, second half** (`lem:temporal_trace`, lines 1333-1382), for any trace data
satisfying the Gauss-Green identities of Theorem 3.5 for the limit `L.lim`: the traces at `t = 0`
and `t = T` vanish almost everywhere on `(0,1)`. -/
theorem traceTemp_traces_zero_of_green (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ}
    (hκ : 1 < κ) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (hφ0 : IntegrableOn φ0 (Ioo (0 : ℝ) 1)) (hφT : IntegrableOn φT (Ioo (0 : ℝ) 1))
    (hφL : IntegrableOn φL (Ioo (0 : ℝ) T)) (hφR : IntegrableOn φR (Ioo (0 : ℝ) T))
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂L.νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νt.toJordanDecomposition.negPart) +
          ∫ x in (0 : ℝ)..1, (φT x * ζ (T, x) - φ0 x * ζ (0, x)) ∧
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂L.νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νx.toJordanDecomposition.negPart) +
          ∫ t in (0 : ℝ)..T, (φR t * ζ (t, 1) - φL t * ζ (t, 0))) :
    (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ0 x = 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φT x = 0) := by
  obtain ⟨ha, hb, -, -⟩ := rectangle_bv_traces_tendsto_strip_averages hT
    (zero_lt_one : (0 : ℝ) < 1) L.integrableOn_lim L.carried_t L.carried_x hφ0 hφT hφL hφR
    hgreen
  refine ⟨?_, ?_⟩
  · -- the initial side: strips `(0, h)`
    have ha' : Tendsto (fun h : ℝ => eLpNorm
        (fun x => (1 / h) * (∫ t in Ioo (0 : ℝ) h, L.lim (t, x)) - φ0 x) 1
        (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] 0) (𝓝 0) := by
      refine ha.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have e : (fun x => (1 / h) * (∫ t in (0 : ℝ)..0 + h, L.lim (t, x)) - φ0 x) =
          fun x => (1 / h) * (∫ t in Ioo (0 : ℝ) h, L.lim (t, x)) - φ0 x := by
        funext x
        rw [zero_add, intervalIntegral.integral_of_le hh'.le, integral_Ioc_eq_integral_Ioo]
      exact congrArg (fun f => eLpNorm f 1 (volume.restrict (Ioo (0 : ℝ) 1))) e
    have hstrip : ∀ h : ℝ, 0 < h → h < T → 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < h ∧ h ≤ T ∧ h - 0 = h :=
      fun h h0 hT' => ⟨le_rfl, h0, hT'.le, sub_zero h⟩
    have hend : ∀ h : ℝ, 0 < h → h < T → ∀ w : W hT (ENNReal.ofReal q),
        ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) h),
          |Wv hT q w (t, x)| ≤ ∫ s in Ioo (0 : ℝ) h, |Wt hT q w (s, x)| :=
      fun h _ hT' w => traceTemp_ae_bound_initial hT w hT'.le
    exact traceTemp_core hT hdata hκ L (fun _ => 0) (fun h => h) hstrip hend hφ0 ha'
  · -- the terminal side: strips `(T - h, T)`
    have hb' : Tendsto (fun h : ℝ => eLpNorm
        (fun x => (1 / h) * (∫ t in Ioo (T - h) T, L.lim (t, x)) - φT x) 1
        (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] 0) (𝓝 0) := by
      refine hb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have e : (fun x => (1 / h) * (∫ t in T - h..T, L.lim (t, x)) - φT x) =
          fun x => (1 / h) * (∫ t in Ioo (T - h) T, L.lim (t, x)) - φT x := by
        funext x
        rw [intervalIntegral.integral_of_le (sub_le_self T hh'.le), integral_Ioc_eq_integral_Ioo]
      exact congrArg (fun f => eLpNorm f 1 (volume.restrict (Ioo (0 : ℝ) 1))) e
    have hstrip : ∀ h : ℝ, 0 < h → h < T →
        0 ≤ T - h ∧ T - h < T ∧ T ≤ T ∧ T - (T - h) = h :=
      fun h h0 hT' => ⟨by linarith, by linarith, le_rfl, by ring⟩
    have hend : ∀ h : ℝ, 0 < h → h < T → ∀ w : W hT (ENNReal.ofReal q),
        ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ t ∂volume.restrict (Ioo (T - h) T),
          |Wv hT q w (t, x)| ≤ ∫ s in Ioo (T - h) T, |Wt hT q w (s, x)| :=
      fun h h0 hT' w => traceTemp_ae_bound_terminal hT w (by linarith) (by linarith)
    exact traceTemp_core hT hdata hκ L (fun h => T - h) (fun _ => T) hstrip hend hφT hb'

/-- The interval integral of a difference of `L¹` functions times continuous ones. -/
theorem traceTemp_integral_sub_mul {p r a b : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hp : IntegrableOn p (Ioo c d)) (hr : IntegrableOn r (Ioo c d)) (ha : Continuous a)
    (hb : Continuous b) :
    ∫ x in c..d, (p x * a x - r x * b x) =
      (∫ x in c..d, p x * a x) - ∫ x in c..d, r x * b x := by
  refine intervalIntegral.integral_sub ?_ ?_
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).2
      (hp.mul_continuousOn_of_subset ha.continuousOn measurableSet_Ioo isCompact_Icc
        Ioo_subset_Icc_self)
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).2
      (hr.mul_continuousOn_of_subset hb.continuousOn measurableSet_Ioo isCompact_Icc
        Ioo_subset_Icc_self)

/-- **Proposition 3.21, second half** (`lem:temporal_trace`, lines 1333-1382), in the form of the
paper's `IsBVRect`: if `φ0, φT, φL, φR` are the traces of the limit `L.lim` on the four sides of
`Ω = (0,T) × (0,1)`, then `φ0 = 0` and `φT = 0` almost everywhere on `(0,1)`. -/
theorem traceTemp_traces_zero (hT : 0 < T) (hdata : HypothesisData m₀ mT) {κ : ℝ}
    (hκ : 1 < κ) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (h : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) :
    (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φ0 x = 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), φT x = 0) := by
  refine traceTemp_traces_zero_of_green hT hdata hκ L h.integrable_initial h.integrable_terminal
    h.integrable_left h.integrable_right fun ζ hζ => ⟨?_, ?_⟩
  · have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂L.νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νt.toJordanDecomposition.negPart) +
          (∫ x in (0 : ℝ)..1, φT x * ζ (T, x)) - ∫ x in (0 : ℝ)..1, φ0 x * ζ (0, x) :=
      h.green_t ζ hζ
    rw [traceTemp_integral_sub_mul (a := fun x => ζ (T, x)) (b := fun x => ζ (0, x))
      zero_le_one h.integrable_terminal h.integrable_initial
      (hζ.continuous.comp (continuous_const.prodMk continuous_id))
      (hζ.continuous.comp (continuous_const.prodMk continuous_id))]
    linarith
  · have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂L.νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νx.toJordanDecomposition.negPart) +
          (∫ t in (0 : ℝ)..T, φR t * ζ (t, 1)) - ∫ t in (0 : ℝ)..T, φL t * ζ (t, 0) :=
      h.green_x ζ hζ
    rw [traceTemp_integral_sub_mul (a := fun t => ζ (t, 1)) (b := fun t => ζ (t, 0))
      hT.le h.integrable_right h.integrable_left
      (hζ.continuous.comp (continuous_id.prodMk continuous_const))
      (hζ.continuous.comp (continuous_id.prodMk continuous_const))]
    linarith

end TraceTemporal

end RankingMFPChallenge.Existence
end
