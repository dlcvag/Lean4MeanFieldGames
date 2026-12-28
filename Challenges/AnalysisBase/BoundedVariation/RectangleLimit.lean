/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: limits of pairings with derivatives of zero-trace approximations of a BV function

Targets from `AnalysisBase.BoundedVariation.RectangleLimit`: Lemma 3.8 (`lem:limit_bv`) of
Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`), on an open rectangle `(a, b) × (c, d)`. Each statement is
the proved one, with `sorry` for its proof.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- **BV pairing limit lemma on a rectangle, first (`t`) coordinate** (Lemma 3.8, `lem:limit_bv`,
`main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan, Gomes and Üçer,
*Ranking Mean-Field Planning Games*).

Let `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) and `K = Icc a b ×ˢ Icc c d`. Suppose `f ∈ L¹(Ω)`
admits a signed derivative measure `μ_t` supported on `Ω` and integrable traces
`f_a, f_b ∈ L¹(Ioo c d)` satisfying the Gauss–Green formula against all `ζ ∈ C¹(ℝ × ℝ)`. Suppose
`f_k ∈ L¹(Ω)` have `L¹(Ω)` weak `t`-derivatives `g_k` satisfying the integration-by-parts
identity without boundary term `∫_Ω ζ g_k = -∫_Ω f_k ∂_t ζ` for all `ζ ∈ C¹(ℝ × ℝ)` (zero trace
on the sides `t = a` and `t = b` only; nothing is assumed in `x`), with `f_k → f` in `L¹(Ω)` and
`∫_Ω |g_k| ≤ M` uniformly in `k`. If `φ_k, φ` are continuous on `K` and `φ_k → φ` uniformly on `K`,
then all pairings are integrable and
`∫_Ω φ_k g_k → ∫ φ dμ_t - ∫_c^d (f_b(x) φ(b, x) - f_a(x) φ(a, x)) dx`. -/
theorem tendsto_integral_mul_deriv_t_of_zero_trace {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    {f_a f_b : ℝ → ℝ}
    (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)))
    {f_k g_k : ℕ → ℝ × ℝ → ℝ}
    (hf_k : ∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hg_k : ∀ k, IntegrableOn (g_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hzero_k : ∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g_k k z) =
        -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (1, 0))
    (hf_tendsto : Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |g_k k z| ≤ M)
    {φ_k : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ_k_cont : ∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b ×ˢ Icc c d))
    (hφ_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) :
    (∀ k, IntegrableOn (fun z => φ_k k z * g_k k z) (Ioo a b ×ˢ Ioo c d) volume) ∧
      Integrable φ μ_t.toJordanDecomposition.posPart ∧
      Integrable φ μ_t.toJordanDecomposition.negPart ∧
      IntervalIntegrable (fun x => f_b x * φ (b, x) - f_a x * φ (a, x)) volume c d ∧
      Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * g_k k z) atTop
        (𝓝 (((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart) -
          ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x)))) := by
  sorry

/-- **BV pairing limit lemma on a rectangle, second (`x`) coordinate** (Lemma 3.8, `lem:limit_bv`,
`main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan, Gomes and Üçer,
*Ranking Mean-Field Planning Games*).

Symmetric counterpart to `tendsto_integral_mul_deriv_t_of_zero_trace` in the second coordinate `x`:
`∫_Ω φ_k h_k → ∫ φ dμ_x - ∫_a^b (f_d(t) φ(t, d) - f_c(t) φ(t, c)) dt`. -/
theorem tendsto_integral_mul_deriv_x_of_zero_trace {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    {f_c f_d : ℝ → ℝ}
    (hfc : IntegrableOn f_c (Ioo a b) volume)
    (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)))
    {f_k h_k : ℕ → ℝ × ℝ → ℝ}
    (hf_k : ∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hh_k : ∀ k, IntegrableOn (h_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hzero_k : ∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * h_k k z) =
        -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (0, 1))
    (hf_tendsto : Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |h_k k z| ≤ M)
    {φ_k : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ_k_cont : ∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b ×ˢ Icc c d))
    (hφ_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) :
    (∀ k, IntegrableOn (fun z => φ_k k z * h_k k z) (Ioo a b ×ˢ Ioo c d) volume) ∧
      Integrable φ μ_x.toJordanDecomposition.posPart ∧
      Integrable φ μ_x.toJordanDecomposition.negPart ∧
      IntervalIntegrable (fun t => f_d t * φ (t, d) - f_c t * φ (t, c)) volume a b ∧
      Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * h_k k z) atTop
        (𝓝 (((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart) -
          ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c)))) := by
  sorry

/-- **BV pairing limit lemma on a rectangle (combined `MemBV` statement)** (Lemma 3.8,
`lem:limit_bv`, `main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*).

Given `f` in `MemBV` on `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) with derivative signed measures
`μ_t, μ_x` vanishing outside `Ω`, there exist integrable boundary traces `f_a, f_b ∈ L¹(Ioo c d)`
and `f_c, f_d ∈ L¹(Ioo a b)` (from `exists_rectangle_bv_traces`) such that for every sequence of
zero-trace `L¹` approximations `(f_k, g_k, h_k)` with `f_k → f` in `L¹(Ω)` and uniformly
`L¹`-bounded derivatives, and every sequence of continuous functions `φ_k → φ` uniformly on
`Icc a b ×ˢ Icc c d`, both coordinate pairings converge to the corresponding `BV` derivative
pairing minus the boundary trace integral. -/
theorem exists_traces_and_tendsto_integral_mul_deriv_of_memBV {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)))
    {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) :
    ∃ f_a f_b f_c f_d : ℝ → ℝ,
      IntegrableOn f_a (Ioo c d) volume ∧
      IntegrableOn f_b (Ioo c d) volume ∧
      IntegrableOn f_c (Ioo a b) volume ∧
      IntegrableOn f_d (Ioo a b) volume ∧
      ∀ (f_k g_k h_k : ℕ → ℝ × ℝ → ℝ) (M : ℝ)
        (φ_k : ℕ → ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
        (∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, IntegrableOn (g_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, IntegrableOn (h_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
          (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g_k k z) =
            -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (1, 0)) →
        (∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
          (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * h_k k z) =
            -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (0, 1)) →
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0) →
        (∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |g_k k z| ≤ M) →
        (∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |h_k k z| ≤ M) →
        (∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d)) →
        ContinuousOn φ (Icc a b ×ˢ Icc c d) →
        (∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) →
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * g_k k z) atTop
          (𝓝 (((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart) -
            ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x)))) ∧
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * h_k k z) atTop
          (𝓝 (((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart) -
            ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c)))) := by
  sorry

end AnalysisBase.BoundedVariation
