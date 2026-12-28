/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Convergence in probability at each time, and path by path

Let `F n` and `f` be jointly measurable functions of a time `s` and an outcome `ω`, with finite
measures `μ` on the times and `P` on the outcomes. If `F n s → f s` in `P`-probability for
`μ`-almost every `s`, then `F n → f` in `P ⊗ μ`-measure. Along a subsequence, for `P`-almost every
`ω`, `F n s ω → f s ω` for `μ`-almost every `s`.

This is the step of the proof of the Itô formula (Øksendal, *Stochastic Differential Equations*,
proof of Theorem 4.1.2) that passes from the convergence in probability of the approximating
processes at each time to the convergence of their time integrals path by path, by dominated
convergence.

## Main results

* `AnalysisBase.Stochastic.tendstoInMeasure_prod_of_ae_tendstoInMeasure`: convergence in
  `P ⊗ μ`-measure.
* `AnalysisBase.Stochastic.exists_subseq_ae_ae_tendsto_of_ae_tendstoInMeasure`: convergence path by
  path along a subsequence.
-/

open MeasureTheory Filter Topology

open scoped ENNReal

namespace AnalysisBase.Stochastic

variable {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}
  {μ : Measure α} {P : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure P]
  {F : ℕ → α → Ω → ℝ} {f : α → Ω → ℝ}

/-- **Convergence in probability at almost every time is convergence on the product**: if `F n`
and `f` are jointly measurable and `F n s → f s` in `P`-probability for `μ`-almost every `s`, with
`μ` and `P` finite, then `(ω, s) ↦ F n s ω` tends to `(ω, s) ↦ f s ω` in `P ⊗ μ`-measure. The
measure of the set where they are `ε` apart is the `μ`-integral of the `P`-measures of its slices,
and these tend to `0` under the bound `P Ω`. -/
theorem tendstoInMeasure_prod_of_ae_tendstoInMeasure
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (hf : Measurable (Function.uncurry f))
    (h : ∀ᵐ s ∂μ, TendstoInMeasure P (fun n ↦ F n s) atTop (f s)) :
    TendstoInMeasure (P.prod μ) (fun n p ↦ F n p.2 p.1) atTop (fun p ↦ f p.2 p.1) := by
  intro ε hε
  have hmeas : ∀ n, MeasurableSet {p : Ω × α | ε ≤ edist (F n p.2 p.1) (f p.2 p.1)} := by
    intro n
    have h1 : Measurable fun p : Ω × α ↦ F n p.2 p.1 :=
      (hF n).comp (measurable_snd.prodMk measurable_fst)
    have h2 : Measurable fun p : Ω × α ↦ f p.2 p.1 :=
      hf.comp (measurable_snd.prodMk measurable_fst)
    exact measurableSet_le measurable_const (h1.edist h2)
  have heq : ∀ n, (P.prod μ) {p : Ω × α | ε ≤ edist (F n p.2 p.1) (f p.2 p.1)} =
      ∫⁻ s, P {ω | ε ≤ edist (F n s ω) (f s ω)} ∂μ := by
    intro n
    rw [Measure.prod_apply_symm (hmeas n)]
    rfl
  have hlim : Tendsto (fun n ↦ ∫⁻ s, P {ω | ε ≤ edist (F n s ω) (f s ω)} ∂μ) atTop
      (𝓝 (∫⁻ _ : α, 0 ∂μ)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ P Set.univ)
      (fun n ↦ measurable_measure_prodMk_right (hmeas n))
      (fun n ↦ Eventually.of_forall fun s ↦ measure_mono (Set.subset_univ _))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (by filter_upwards [h] with s hs; exact hs ε hε)
  rw [lintegral_zero] at hlim
  exact (tendsto_congr heq).2 hlim

/-- **Convergence path by path along a subsequence**: if `F n` and `f` are jointly measurable and
`F n s → f s` in `P`-probability for `μ`-almost every `s`, with `μ` and `P` finite, then along a
subsequence `n_i`, for `P`-almost every `ω`, `F (n_i) s ω → f s ω` for `μ`-almost every `s`. -/
theorem exists_subseq_ae_ae_tendsto_of_ae_tendstoInMeasure
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (hf : Measurable (Function.uncurry f))
    (h : ∀ᵐ s ∂μ, TendstoInMeasure P (fun n ↦ F n s) atTop (f s)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂μ, Tendsto (fun i ↦ F (ns i) s ω) atTop (𝓝 (f s ω)) := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_prod_of_ae_tendstoInMeasure hF hf h).exists_seq_tendsto_ae
  exact ⟨ns, hns, Measure.ae_ae_of_ae_prod hae⟩

end AnalysisBase.Stochastic
