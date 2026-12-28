/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexRellich

/-!
# Sobolev embeddings on a bounded convex `C²` domain

Consequences of the Gagliardo–Nirenberg–Sobolev inequality `sobolev_inequality_convex` and of
Hölder's inequality on the bounded set `Ω` (`μ Ω < ∞`). Throughout, `n = dim E`.

* `eLpNorm_le_sobolev_convex`: for `1 ≤ p < n`, `p'⁻¹ = p⁻¹ - n⁻¹` and `1 ≤ q ≤ p'`,
  `‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})`.
* `eLpNorm_le_sobolev_convex_of_ge`: for `n ≥ 2`, `p ≥ n` and every `1 ≤ q < ∞`, the same
  inequality, through a subcritical exponent `r < n` and `‖·‖_{L^r(Ω)} ≤ C ‖·‖_{L^p(Ω)}`.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

/-- **Subcritical exponents.** For `n ≥ 2` and `q ≥ 1` there are `1 ≤ r < n` and `r'` with
`r'⁻¹ = r⁻¹ - n⁻¹` and `q ≤ r'`. -/
theorem exists_subcritical_exponents {n : ℕ} (hn : 2 ≤ n) (q : ℝ≥0) (hq : 1 ≤ q) :
    ∃ r r' : ℝ≥0, 1 ≤ r ∧ (r : ℝ) < n ∧ (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (n : ℝ)⁻¹ ∧ q ≤ r' := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  set r0 : ℝ := max 1 (q * n / (n + q)) with hr0
  have hr1 : 1 ≤ r0 := le_max_left _ _
  have hr00 : 0 < r0 := by linarith
  have hrn : r0 < n := by
    refine max_lt (by linarith) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hrq : q * n / (n + q) ≤ r0 := le_max_right _ _
  have hpos : 0 < r0⁻¹ - (n : ℝ)⁻¹ := by
    rw [sub_pos]
    exact inv_strictAnti₀ hr00 hrn
  have hle : r0⁻¹ - (n : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by
    have h1 : r0⁻¹ ≤ ((q : ℝ) * (n : ℝ) / ((n : ℝ) + (q : ℝ)))⁻¹ :=
      inv_anti₀ (by positivity) hrq
    have h2 : ((q : ℝ) * (n : ℝ) / ((n : ℝ) + (q : ℝ)))⁻¹ = (q : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
      field_simp
    linarith
  refine ⟨r0.toNNReal, (r0⁻¹ - (n : ℝ)⁻¹)⁻¹.toNNReal, ?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr00.le]
    simpa using hr1
  · rw [Real.coe_toNNReal _ hr00.le]
    exact hrn
  · rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), Real.coe_toNNReal _ hr00.le, inv_inv]
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (inv_nonneg.2 hpos.le)]
    rw [le_inv_comm₀ hq0 hpos]
    exact hle

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **The Sobolev embedding `W^{1,p}(Ω) ⊆ L^q(Ω)`, `q ≤ p'`.** Let `Ω` be a bounded convex `C²`
domain, `1 ≤ p`, `p'⁻¹ = p⁻¹ - n⁻¹` and `1 ≤ q ≤ p'`. There is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})` for all `(u, g) ∈ W^{1,p}(Ω)`. -/
theorem eLpNorm_le_sobolev_convex (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≤ p') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u : E → ℝ} {g : E → E →L[ℝ] ℝ}, MemW1pOn μ Ω p u g →
      eLpNorm u q (μ.restrict Ω) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω)) := by
  obtain ⟨C₀, hC₀, hS⟩ := sobolev_inequality_convex (μ := μ) h hconv hb hp hp'
  have hm : (μ.restrict Ω) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top
  have hqt : q ≠ ⊤ := (hq.trans_lt ENNReal.coe_lt_top).ne
  have hexp : 0 ≤ 1 / q.toReal - 1 / (p' : ℝ≥0∞).toReal := by
    have h1 : q.toReal ≤ (p' : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top hq
    have h2 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
    exact sub_nonneg.2 (one_div_le_one_div_of_le h2 h1)
  refine ⟨(μ.restrict Ω) univ ^ (1 / q.toReal - 1 / (p' : ℝ≥0∞).toReal) * C₀,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hexp hm.ne) hC₀, fun {u g} hW => ?_⟩
  calc eLpNorm u q (μ.restrict Ω)
      ≤ eLpNorm u p' (μ.restrict Ω) * (μ.restrict Ω) univ ^
          (1 / q.toReal - 1 / (p' : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hW.1.aestronglyMeasurable
    _ ≤ C₀ * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω)) *
          (μ.restrict Ω) univ ^ (1 / q.toReal - 1 / (p' : ℝ≥0∞).toReal) :=
        mul_le_mul' (hS hW) le_rfl
    _ = _ := by ring

/-- **The Sobolev embedding for `p ≥ n`.** Let `Ω` be a bounded convex `C²` domain in a space of
dimension `n ≥ 2`, `n ≤ p ≤ ∞` and `1 ≤ q < ∞`. There is `C < ∞` with
`‖u‖_{L^q(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})` for all `(u, g) ∈ W^{1,p}(Ω)`.
(For `n = 1` the subcritical exponents `1 ≤ r < n` do not exist.) -/
theorem eLpNorm_le_sobolev_convex_of_ge (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hn : 2 ≤ Module.finrank ℝ E) {p : ℝ≥0∞}
    (hp : (Module.finrank ℝ E : ℝ≥0∞) ≤ p) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u : E → ℝ} {g : E → E →L[ℝ] ℝ}, MemW1pOn μ Ω p u g →
      eLpNorm u q (μ.restrict Ω) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω)) := by
  obtain ⟨r, r', hr1, hrn, hr', hqr⟩ := exists_subcritical_exponents hn q hq
  obtain ⟨C₀, hC₀, hS⟩ := eLpNorm_le_sobolev_convex (μ := μ) h hconv hb hr1 hr'
    (q := (q : ℝ≥0∞)) (by exact_mod_cast hq) (by exact_mod_cast hqr)
  have hm : (μ.restrict Ω) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top
  have hfin : IsFiniteMeasure (μ.restrict Ω) := ⟨hm⟩
  have hrp : (r : ℝ≥0∞) ≤ p := by
    refine le_trans ?_ hp
    have : (r : ℝ) < Module.finrank ℝ E := hrn
    exact_mod_cast this.le
  have hr0 : 0 < (r : ℝ≥0∞) := by
    exact_mod_cast zero_lt_one.trans_le hr1
  have hr0' : 0 < (r : ℝ≥0∞).toReal := by simpa using zero_lt_one.trans_le hr1
  have hexp : 0 ≤ 1 / (r : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [ENNReal.toReal_top, div_zero, sub_zero]
      positivity
    · exact sub_nonneg.2 (one_div_le_one_div_of_le hr0' (ENNReal.toReal_mono hpt hrp))
  set m : ℝ≥0∞ := (μ.restrict Ω) univ ^ (1 / (r : ℝ≥0∞).toReal - 1 / p.toReal) with hmdef
  have hmt : m < ⊤ := ENNReal.rpow_lt_top_of_nonneg hexp hm.ne
  refine ⟨m * C₀, ENNReal.mul_lt_top hmt hC₀, fun {u g} hW => ?_⟩
  have hW' : MemW1pOn μ Ω r u g :=
    ⟨hW.1.mono_exponent hrp, hW.2.1.mono_exponent hrp, hW.2.2⟩
  have hu := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp hW.1.aestronglyMeasurable
  have hg := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp hW.2.1.aestronglyMeasurable
  calc eLpNorm u q (μ.restrict Ω)
      ≤ C₀ * (eLpNorm u r (μ.restrict Ω) + eLpNorm g r (μ.restrict Ω)) := hS hW'
    _ ≤ C₀ * (eLpNorm u p (μ.restrict Ω) * m + eLpNorm g p (μ.restrict Ω) * m) :=
        mul_le_mul' le_rfl (add_le_add hu hg)
    _ = _ := by ring

end Embeddings

end

end AnalysisBase.Sobolev.OpenWeak
