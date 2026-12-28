/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.WholeSpaceTranslation
import AnalysisBase.Lp.KolmogorovRieszInnerProduct

/-!
# Rellich's compactness theorem on a bounded convex `C²` domain

A bounded sequence in `W^{1,p}(Ω)`, `1 ≤ p < ∞`, on a bounded convex domain with `C²` collar has
a subsequence converging in `L^p(Ω)`.

The proof extends each term through the extension operator of `ConvexExtension` to a function in
`W^{1,p}(E)` supported in a fixed ball and bounded in `W^{1,p}(E)`. The translation estimate
`eLpNorm_translate_sub_le` gives equicontinuity under translation, and the Kolmogorov–Riesz
theorem on `E` (`exists_subseq_tendsto_eLpNorm_of_translation`) gives a convergent subsequence.

* `rellich_convex`: **Rellich's theorem** on `Ω`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains AnalysisBase.Lp

noncomputable section

set_option linter.unusedSectionVars false

section Rellich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **The `L^p` modulus of translation from a Lipschitz-type bound.** If
`‖Δ_v f‖ ≤ ‖v‖ₑ * M` with `M < ∞`, then for every `ε > 0` there is `η > 0` with
`‖Δ_v f‖ < ε` for `‖v‖ < η`. -/
theorem exists_modulus_of_le {M : ℝ≥0∞} (hM : M ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : E, ‖v‖ < η → ‖v‖ₑ * M < ENNReal.ofReal ε := by
  refine ⟨ε / (M.toReal + 1), by positivity, fun v hv => ?_⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
  have h1 : ‖v‖ * (M.toReal + 1) < ε := by
    rwa [lt_div_iff₀ (by positivity)] at hv
  nlinarith [ENNReal.toReal_nonneg (a := M), norm_nonneg v]

/-- **Rellich's compactness theorem on a bounded convex `C²` domain.** Let `Ω` be a bounded convex
domain with a `C²` collar `h : C2Collar Ω δ U`, and `1 ≤ p < ∞`. If `(uₙ, gₙ) ∈ W^{1,p}(Ω)` with
`‖uₙ‖_{L^p(Ω)} + ‖gₙ‖_{L^p(Ω)} ≤ K < ∞`, then a subsequence of `(uₙ)` converges in `L^p(Ω)` to
some `v ∈ L^p(Ω)`. -/
theorem rellich_convex (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : ℕ → E → ℝ} {g : ℕ → E → E →L[ℝ] ℝ}
    (hW : ∀ n, MemW1pOn μ Ω p (u n) (g n)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbd : ∀ n, eLpNorm (u n) p (μ.restrict Ω) + eLpNorm (g n) p (μ.restrict Ω) ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ MemLp v p (μ.restrict Ω) ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) p (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := h.exists_hessian_bound
  obtain ⟨χ, hχ, hχc, hχs, hχ1, hext⟩ :=
    exists_sobolevExtension (μ := μ) h hconv hb h.delta_pos le_rfl hM
  obtain ⟨Cx, hCx, hX⟩ := hext (p := p) hp hpt
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : E)
  have hX' := fun n => hX (hW n)
  set f : ℕ → E → ℝ := fun n => extOp Ω χ (u n) with hf
  set G : ℕ → E → E →L[ℝ] ℝ := fun n => extOpG Ω χ (u n) (g n) with hG
  have hfW : ∀ n, MemW1pOn μ univ p (f n) (G n) := fun n => (hX' n).1
  have hfm : ∀ n, MemLp (f n) p μ := fun n => by
    simpa [Measure.restrict_univ] using (hfW n).1
  have hGm : ∀ n, MemLp (G n) p μ := fun n => by
    simpa [Measure.restrict_univ] using (hfW n).2.1
  have hsupp : ∀ n x, R < ‖x‖ → f n x = 0 := fun n x hx => by
    refine ((hX' n).2.2.2.1 x fun hxs => ?_).1
    have := hR hxs
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hbound : ∀ n, eLpNorm (f n) p μ + eLpNorm (G n) p μ ≤ Cx * K := fun n =>
    (hX' n).2.2.2.2.trans (mul_le_mul' le_rfl (hbd n))
  have hCK : Cx * K ≠ ⊤ := (ENNReal.mul_lt_top hCx hK.lt_top).ne
  have htr : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ v : E, ‖v‖ < η → ∀ n,
      eLpNorm (fun x => f n (x + v) - f n x) p μ < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := exists_modulus_of_le (E := E) hCK hε
    refine ⟨η, hη, fun v hv n => ?_⟩
    refine lt_of_le_of_lt ((eLpNorm_translate_sub_le hp hpt (hfW n) v).trans ?_) (hη' v hv)
    exact mul_le_mul' le_rfl (le_add_self.trans (hbound n))
  obtain ⟨φ, w, hφ, hw, hlim⟩ := exists_subseq_tendsto_eLpNorm_of_translation μ hp hpt hfm hsupp
    hCK (fun n => le_self_add.trans (hbound n)) htr
  refine ⟨φ, w, hφ, hw.mono_measure Measure.restrict_le_self, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => bot_le)
    fun k => ?_
  have hae : u (φ k) - w =ᵐ[μ.restrict Ω] f (φ k) - w := by
    filter_upwards [ae_restrict_mem h.isOpen_domain.measurableSet] with x hx
    simp [hf, (hX' (φ k)).2.1 x hx]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Rellich

end

end AnalysisBase.Sobolev.OpenWeak
